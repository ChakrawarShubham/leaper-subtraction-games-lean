"""Symbolic certificate for the three-move game T(a,b) in the regime 3a < b < 4a  (m = 2).

For each of the five ratio ranges (cut points 13/4, 10/3, 7/2, 11/3) the file data/three_symbolic_m2.json holds a
symbolic table: breakpoints  i*alpha + j*beta  (alpha = b - 3a, beta = 4a - b) on each axis and one value per cell.
This script PROVES, with the SMT solver Z3 (linear integer arithmetic, all queries must be UNSAT), that for ALL
integers alpha, beta >= 1 in the range the table function D satisfies every hypothesis of the Lean theorem
`ThreeMove.certifiedD` with  a = alpha+beta, b = 4alpha+3beta, p = 4a+b, r = 4b+a,
X = 3p+r+a+b, Y = 2p+2r+2b, Y1 = 8b:

  hwin  the mex rule at every (x, y) in [0,X) x [0,Y)
  h1    D(x+p, y+r) = D(x, y)   for x < a+b, x <= y <= Y1
  h2    D(x+p, y+r) = D(x, y)   for a+b <= x < 2p+r+a+b, x <= y < x+(b-a)
  h3    D(x+q, y+q) = D(x, y)   for p <= x < 2p+b, x <= y < x+(r-p),  q = p+r
(hX, hY, hsat of `certifiedD` are elementary and checked here as well.)

Method: a cell is a product of two intervals between consecutive breakpoints.  For a cell and a shift, the cells that
the shifted point can fall into are found by feasibility queries; for each combination of target cells that would
violate the required property, the joint constraint system must be infeasible for all parameters.

Usage: python scripts/check_symbolic_m2.py [range ...] [--closed] [--corrupt]     (default: all five ranges, open)
"""
import sys, json, itertools, time
from multiprocessing import Pool
import z3

RANGES = [(3, 1, 13, 4), (13, 4, 10, 3), (10, 3, 7, 2), (7, 2, 11, 3), (11, 3, 4, 1)]
DATA = json.load(open('data/three_symbolic_m2.json'))
CORRUPT = '--corrupt' in sys.argv
CLOSED = '--closed' in sys.argv      # include the end points of each ratio range (and alpha = 0 / beta = 0)
NONE, OUT = -1, -2          # shifted coordinate below 0 / at or beyond the window

_ctx = {}

def ctx(k):
    """Z3 objects for range k (built once per process)."""
    if k in _ctx: return _ctx[k]
    al, be, x, y = z3.Ints('al be x y')
    a = al + be; b = 4 * al + 3 * be
    p = 4 * a + b; r = 4 * b + a; q = p + r
    X = 3 * p + r + a + b; Y = 2 * p + 2 * r + 2 * b; Y1 = 8 * b
    ln, ld, hn, hd = RANGES[k]
    cone = [al >= 1, be >= 1, ln * a < ld * b, hd * b < hn * a]
    if CLOSED: cone = [al >= 0, be >= 0, a >= 1, ln * a <= ld * b, hd * b <= hn * a]
    d = DATA[str(k)]
    bx = [i * al + j * be for i, j in d['xforms']] + [X]
    by = [i * al + j * be for i, j in d['yforms']] + [Y]
    T = [row[:] for row in d['table']]
    if CORRUPT: T[len(T) // 2][len(T[0]) // 2] ^= 1
    s = z3.Solver(); s.add(*cone)
    c = dict(al=al, be=be, x=x, y=y, a=a, b=b, p=p, r=r, q=q, X=X, Y=Y, Y1=Y1, cone=cone, bx=bx, by=by, T=T, s=s,
             nx=len(bx) - 1, ny=len(by) - 1)
    _ctx[k] = c
    return c

def feasible(c, cons):
    s = c['s']; s.push(); s.add(*cons); res = s.check(); s.pop()
    assert res != z3.unknown
    return res == z3.sat

def inside(B, i, v):
    """constraint: v lies in interval i of the breakpoint list B"""
    return [B[i] <= v, v < B[i + 1]]

def target(B, t, v):
    if t == NONE: return [v < 0]
    if t == OUT: return [v >= B[-1]]
    return inside(B, t, v)

def cands(k, axis, i):
    """for interval i on the axis: for each shift, the list of intervals (or NONE/OUT) the shifted coordinate can reach"""
    c = ctx(k); B = c['bx'] if axis == 0 else c['by']; v = c['x'] if axis == 0 else c['y']
    n = len(B) - 1
    shifts = {'-a': -c['a'], '-b': -c['b'], '-s': -(c['a'] + c['b']), '+p': c['p'], '+r': c['r'], '+q': c['q']}
    out = {}
    base = inside(B, i, v)
    if not feasible(c, base): return (k, axis, i, None)          # interval empty for every parameter value
    for name, d in shifts.items():
        lst = []
        rng = range(0, i + 1) if name[0] == '-' else range(i, n)
        for t in rng:
            if feasible(c, base + inside(B, t, v + d)): lst.append(t)
        if name[0] == '-' and feasible(c, base + [v + d < 0]): lst.append(NONE)
        if name[0] == '+' and feasible(c, base + [v + d >= B[-1]]): lst.append(OUT)
        out[name] = lst
    return (k, axis, i, out)

def mex(vals):
    g = 0
    while g in vals: g += 1
    return g

CX = {}; CY = {}

def init(cx, cy):
    global CX, CY
    CX, CY = cx, cy

def check_row(arg):
    """all checks for the cells (i, j), j = 0..ny-1, of range k; returns a list of failure descriptions"""
    k, i = arg
    c = ctx(k); T = c['T']; x, y = c['x'], c['y']; bx, by = c['bx'], c['by']
    a, b, p, r, q, Y1 = c['a'], c['b'], c['p'], c['r'], c['q'], c['Y1']
    fails = []; nq = 0
    cx = CX[(k, i)]
    if cx is None: return fails, 0
    for j in range(c['ny']):
        cy = CY[(k, j)]
        if cy is None: continue
        cell = inside(bx, i, x) + inside(by, j, y)
        if not feasible(c, cell): continue
        v = T[i][j]
        # --- mex rule ---
        for ia, jb, ib, ja, is_, js in itertools.product(cx['-a'], cy['-b'], cx['-b'], cy['-a'], cx['-s'], cy['-s']):
            opts = []
            if ia != NONE and jb != NONE: opts.append(T[ia][jb])
            if ib != NONE and ja != NONE: opts.append(T[ib][ja])
            if is_ != NONE and js != NONE: opts.append(T[is_][js])
            if mex(opts) == v: continue
            nq += 1
            cons = (cell + target(bx, ia, x - a) + target(by, jb, y - b) + target(bx, ib, x - b) + target(by, ja, y - a)
                    + target(bx, is_, x - (a + b)) + target(by, js, y - (a + b)))
            if feasible(c, cons):
                m = c['s']; fails.append(f'range {k} cell ({i},{j}) value {v}: mex rule can fail (targets {ia},{jb},{ib},{ja},{is_},{js})')
        # --- h1, h2: translation by (p, r) ---
        regions = [('h1', [x < a + b, x <= y, y <= Y1], '+p', '+r', p, r),
                   ('h2', [a + b <= x, x < 2 * p + r + a + b, x <= y, y < x + (b - a)], '+p', '+r', p, r),
                   ('h3', [p <= x, x < 2 * p + b, x <= y, y < x + (r - p)], '+q', '+q', q, q)]
        for name, reg, sx, sy, dx, dy in regions:
            if not feasible(c, cell + reg): continue
            for ti, tj in itertools.product(cx[sx], cy[sy]):
                if ti >= 0 and tj >= 0 and T[ti][tj] == v: continue
                nq += 1
                if feasible(c, cell + reg + target(bx, ti, x + dx) + target(by, tj, y + dy)):
                    fails.append(f'range {k} cell ({i},{j}) value {v}: {name} can fail (target {ti},{tj})')
    return fails, nq

def pre(k):
    """elementary hypotheses and well-formedness of the symbolic table, for all parameters in the range"""
    c = ctx(k); bad = []
    a, b, p, r, X, Y, Y1 = c['a'], c['b'], c['p'], c['r'], c['X'], c['Y'], c['Y1']
    for B, nm in ((c['bx'], 'x'), (c['by'], 'y')):
        for t in range(len(B) - 1):
            if feasible(c, [B[t] > B[t + 1]]): bad.append(f'range {k}: {nm}-breakpoints {t},{t+1} not ordered')
        if feasible(c, [B[0] != 0]): bad.append(f'range {k}: first {nm}-breakpoint not 0')
    hyp = z3.And(a + b <= p, p + 2 * (b - a) <= r, 3 * p + r + (a + b) <= X,
                 Y1 + r + 1 <= Y, 2 * p + 2 * r + (a + b) + (b - a) <= Y, a + b <= Y1)
    if feasible(c, [z3.Not(hyp)]): bad.append(f'range {k}: size hypotheses hp/hr/hX/hY fail')
    # hsat: for x < a+b:  b*(x/a) <= Y1 = 8b  and  b*((x+p)/a) <= Y1 + r.
    # It suffices that x/a <= 4 and (x+p)/a <= 12, i.e. x < 5a and x + p < 13a (then 12b <= Y1 + r = 12b + a).
    x = c['x']
    if feasible(c, [x >= 0, x < a + b, x >= 5 * a]): bad.append(f'range {k}: hsat part 1')
    if feasible(c, [x >= 0, x < a + b, x + p >= 13 * a]): bad.append(f'range {k}: hsat part 2')
    if feasible(c, [Y1 != 8 * b]): bad.append(f'range {k}: Y1')
    return bad

def run_range(k, pool):
    t0 = time.time()
    c = ctx(k); nx, ny = c['nx'], c['ny']
    bad = pre(k)
    res = pool.starmap(cands, [(k, 0, i) for i in range(nx)] + [(k, 1, j) for j in range(ny)], chunksize=1)
    cx = {(kk, i): o for kk, ax, i, o in res if ax == 0}; cy = {(kk, i): o for kk, ax, i, o in res if ax == 1}
    mx = max(len(l) for o in list(cx.values()) + list(cy.values()) if o for l in o.values())
    return bad, cx, cy, mx, time.time() - t0

if __name__ == '__main__':
    ks = [int(v) for v in sys.argv[1:] if v.isdigit()] or [0, 1, 2, 3, 4]
    allbad = []
    for k in ks:
        with Pool(100) as pool:
            bad, cx, cy, mx, t1 = run_range(k, pool)
        t0 = time.time()
        with Pool(100, initializer=init, initargs=(cx, cy)) as pool:
            out = pool.map(check_row, [(k, i) for i in range(ctx(k)['nx'])], chunksize=1)
        fails = bad + [f for fl, _ in out for f in fl]
        nq = sum(n for _, n in out)
        print(f'range {k} {RANGES[k]}: {ctx(k)["nx"]} x {ctx(k)["ny"]} cells; max targets per shift {mx}; '
              f'{nq} infeasibility queries; failures {len(fails)}; {t1:.0f}s + {time.time()-t0:.0f}s', flush=True)
        for f in fails[:8]: print('   ', f)
        allbad += fails
    print('RESULT', '(closed ranges):' if CLOSED else '(open ranges):', 'ALL HYPOTHESES VERIFIED for every alpha, beta in the listed ranges' if not allbad else f'{len(allbad)} FAILURES')
