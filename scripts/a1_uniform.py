"""The games T(1,b) for ALL b of one parity: a candidate value function in base-b digits, checked by Z3.

Game: moves (1,b), (b,1), (b+1,b+1).  Write x = kx*b + jx, y = ky*b + jy with 0 <= jx, jy < b.
  b even (b = 2m):    (p, r) = (2b, b^2+1),      q = p + r = (b+1)^2,      band width W = (b-1)^2
  b odd  (b = 2m-1):  (p, r) = (2b+1, b^2+b+1),  q = (b+1)(b+2),           W = b(b-1)
Candidate F on the window [0,X) x [0,Y) of the reduction theorem (Lean: ThreeMove.certifiedQ with D = 0, X0 = p):
  * walls (x < p) and band (x >= p, 0 <= y-x < W): two decision trees whose tests are linear inequalities or parities in
    the digits of x and y in base b, of x in base b+1, of y-x in base b-1, and in b  (data/a1_{parity}_tree_*.json);
  * above the band: F(x, y) = F(x-p, y-r)   (at most two steps inside the window);
  * below the diagonal: F(x, y) = F(y, x).
Because the moves and the translations change the digits by constants and at most one borrow or carry, the statements
  "F satisfies the mex rule at every point of the window"  and  "F satisfies H1, H2, H3"
are formulas of linear integer arithmetic in (b, kx, jx, ky, jy).  Z3 searches for a counterexample with b >= BMIN of
the given parity; "unsat" means none exists.  With the Lean theorem this gives statements (A) and (B) for those games.

  python scripts/a1_uniform.py even|odd fit              fit the trees on small b, score them on larger b, write the JSON
  python scripts/a1_uniform.py even|odd numeric B1,B2,.. compare F with the true table on the whole window
  python scripts/a1_uniform.py even|odd conv|mex_walls|mex_rest|h1|h2|h3|corrupt
"""
import sys, json, math, time, itertools
import numpy as np
sys.path.insert(0, 'experiments')

NAMES = ['kxp', 'jxp', 'kd', 'jd', 'kx', 'jx', 'ky', 'jy']
def build(B, b, m, only=None):
    """feature dictionary; works on numpy arrays and on Z3 terms alike.  `only`: set of names to build (None = all)"""
    F = {}
    def put(name, f):
        if only is None or name in only: F[name] = f()
    for n in NAMES:
        put(n, lambda: B[n]); put(n + '%2', lambda: B[n] % 2); put(n + '-m', lambda: B[n] - m)
        put(n + '-b', lambda: B[n] - b); put(n + '-2b', lambda: B[n] - 2 * b)
    for i, j in itertools.combinations(range(8), 2):
        u, w = B[NAMES[i]], B[NAMES[j]]
        for sg, t in ((-1, f'{NAMES[i]}-{NAMES[j]}'), (1, f'{NAMES[i]}+{NAMES[j]}')):
            put(t, lambda: u + sg * w); put(t + '-m', lambda: u + sg * w - m); put(t + '-b', lambda: u + sg * w - b)
            put(t + '+m', lambda: u + sg * w + m); put(t + '+b', lambda: u + sg * w + b); put(t + '-2b', lambda: u + sg * w - 2 * b)
        put(f'({NAMES[i]}+{NAMES[j]})%2', lambda: (u + w) % 2)
    for i, j, l in itertools.combinations(range(8), 3):
        u, w, z = B[NAMES[i]], B[NAMES[j]], B[NAMES[l]]
        for su, sw in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            t = f'{NAMES[l]}{"+" if su>0 else "-"}{NAMES[i]}{"+" if sw>0 else "-"}{NAMES[j]}'
            put(t, lambda: z + su * u + sw * w); put(t + '-b', lambda: z + su * u + sw * w - b); put(t + '+b', lambda: z + su * u + sw * w + b)
    return F

class Par:
    def __init__(self, name):
        self.name = name; self.even = name == 'even'; self.bmin = 8 if self.even else 9
    # ---- plain integers
    def m(self, b): return b // 2 if self.even else (b + 1) // 2
    def pr(self, b): return (2 * b, b * b + 1) if self.even else (2 * b + 1, b * b + b + 1)
    def W(self, b): p, r = self.pr(b); return r - p
    def window(self, b):
        p, r = self.pr(b); q = p + r
        Y1 = max(1 + b, max(b * (x + p) - r for x in range(1 + b)), b * b)
        X = 2 * p + q + 1 + b
        Y = max(Y1 + r + 1, p + q + (1 + b) + (b - 1) + r, 2 * p + b + (r - p) + q)
        return X, Y
    # ---- the same quantities as digit data:  a number K*b + c is the pair (K, c), K may depend on b
    def Xd(self, b): return (b + 7, 2) if self.even else (b + 8, 5)          # X = b^2+7b+2 | b^2+8b+5
    def Yd(self, b): return (3 * b, 1) if self.even else (3 * b + 1, 1)      # Y = 3b^2+1   | 3b^2+b+1
    def wx(self, b): return (2, 0) if self.even else (2, 1)                  # p
    def wy(self, b): return (b, 1) if self.even else (b + 1, 1)              # r
    def qd(self, b): return (b + 2, 1) if self.even else (b + 3, 2)          # q
    def H2x(self, b): return (b + 5, 2) if self.even else (b + 6, 4)         # p + q + 1 + b
    def H3x(self, b): return (5, 0) if self.even else (5, 2)                 # 2p + b
    def kdmax(self, b): return b - 1 if self.even else b                     # band: kd < kdmax  (W = kdmax*(b-1))

def digits(b, xs, ys):
    d = ys - xs
    return {'kxp': xs // (b + 1), 'jxp': xs % (b + 1), 'kd': d // (b - 1), 'jd': d % (b - 1), 'kx': xs // b, 'jx': xs % b, 'ky': ys // b, 'jy': ys % b}

def tree_names(t, acc=None):
    acc = set() if acc is None else acc
    if isinstance(t, list): acc.add(t[0]); tree_names(t[2], acc); tree_names(t[3], acc)
    return acc
def load(par, which): return json.load(open(f'data/a1_{par.name}_tree_{which}.json'))['tree']

def tree_np(t, F, n):
    """evaluate a JSON tree on numpy feature arrays"""
    out = np.empty(n, dtype=np.int64)
    def rec(t, idx):
        if not isinstance(t, list): out[idx] = t; return
        z = F[t[0]][idx] <= t[1]; rec(t[2], idx[z]); rec(t[3], idx[~z])
    rec(t, np.arange(n)); return out

def F_np(par, b, xs, ys, trees):
    xs = xs.copy(); ys = ys.copy(); sw = ys < xs; xs[sw], ys[sw] = ys[sw], xs[sw]
    p, r = par.pr(b); W = r - p
    for _ in range(2):
        ab = (xs >= p) & (ys - xs >= W); xs[ab] -= p; ys[ab] -= r
    out = np.empty(len(xs), dtype=np.int64); w = xs < p
    for which, z in (('walls', w), ('band', ~w)):
        if z.any():
            Fd = build(digits(b, xs[z], ys[z]), b, par.m(b), tree_names(trees[which])); out[z] = tree_np(trees[which], Fd, int(z.sum()))
    return out

# ------------------------------------------------------------------ fitting (uses scikit-learn; the result is only a candidate)
def fit(par):
    from sklearn.tree import DecisionTreeClassifier
    from three_fast import sg_fast
    train = [b for b in range(par.bmin, 28) if b % 2 == (0 if par.even else 1)]
    test = [30, 36, 44] if par.even else [31, 37, 45]
    def data(b, which, cap=None):
        X, Y = par.window(b); G = sg_fast([(1, b), (b, 1), (b + 1, b + 1)], X, Y)
        xs, ys = np.meshgrid(np.arange(X), np.arange(Y), indexing='ij'); k = ys >= xs; xs, ys = xs[k], ys[k]
        p, r = par.pr(b); z = (xs < p) if which == 'walls' else ((xs >= p) & (ys - xs < r - p)); xs, ys = xs[z], ys[z]
        if cap and len(xs) > cap:
            idx = np.random.default_rng(b).choice(len(xs), cap, replace=False); xs, ys = xs[idx], ys[idx]
        Fd = build(digits(b, xs, ys), b, par.m(b)); cols = list(Fd)
        return np.stack([Fd[c] for c in cols], 1).astype(np.int16), G[xs, ys], cols
    for which in ('walls', 'band'):
        D = [data(b, which, 450000) for b in train]; A = np.concatenate([t[0] for t in D]); v = np.concatenate([t[1] for t in D]); cols = D[0][2]
        T = DecisionTreeClassifier(random_state=0).fit(A, v); t = T.tree_
        def rec(i):
            if t.children_left[i] == -1: return int(T.classes_[t.value[i][0].argmax()])
            return [cols[t.feature[i]], math.floor(t.threshold[i]), rec(t.children_left[i]), rec(t.children_right[i])]
        json.dump(dict(game=f'T(1,b), b {par.name}', region=which, fitted_on=train,
                       node='[feature, c, subtree if feature <= c, subtree otherwise]; a leaf is the value', tree=rec(0)),
                  open(f'data/a1_{par.name}_tree_{which}.json', 'w'))
        msg = f'{par.name} {which}: fitted on b = {train} ({len(v)} squares): {T.get_n_leaves()} leaves, depth {T.get_depth()}'
        for b in test:
            At, vt, _ = data(b, which); msg += f' | b={b}: {int((T.predict(At) != vt).sum())} wrong of {len(vt)}'
        print(msg, flush=True)

def numeric(par, bs):
    from three_fast import sg_fast
    trees = {w: load(par, w) for w in ('walls', 'band')}
    for b in bs:
        X, Y = par.window(b); Xd, Yd = par.Xd(b), par.Yd(b)
        assert X == Xd[0] * b + Xd[1] and Y == Yd[0] * b + Yd[1], ('window formula', b, X, Y)
        G = sg_fast([(1, b), (b, 1), (b + 1, b + 1)], X, Y); bad = tot = 0
        for x0 in range(0, X, 200):
            xs, ys = np.meshgrid(np.arange(x0, min(X, x0 + 200)), np.arange(Y), indexing='ij'); xs, ys = xs.ravel(), ys.ravel()
            bad += int((F_np(par, b, xs, ys, trees) != G[xs, ys]).sum()); tot += len(xs)
        print(f'{par.name} b={b}: window {X} x {Y} = {tot} squares; candidate differs from the true table on {bad}', flush=True)

# ------------------------------------------------------------------ Z3
def z3_part(par, what):
    from z3 import Int, Ints, IntVal, BoolVal, Solver, If, Or, And, Not, Implies, sat, is_true
    trees = {w: load(par, w) for w in ('walls', 'band')}; need = {w: tree_names(trees[w]) for w in trees}
    def tz(t, F):
        if not isinstance(t, list): return IntVal(t)
        return If(F[t[0]] <= t[1], tz(t[2], F), tz(t[3], F))
    def lt(k, j, Kc): K, c = Kc; return Or(k < K, And(k == K, j < c))                  # k*b + j < K*b + c
    def add(k, j, Kc, b): K, c = Kc; return If(j + c >= b, k + K + 1, k + K), If(j + c >= b, j + c - b, j + c)
    def sub(k, j, Kc, b): K, c = Kc; return If(j - c < 0, k - K - 1, k - K), If(j - c < 0, j - c + b, j - c)
    class Ctx:
        def __init__(self):
            self.s = Solver(); self.n = 0; self.aux = []
            self.m = Int('m'); self.b = Int('b'); self.s.add(self.b == (2 * self.m if par.even else 2 * self.m - 1), self.b >= par.bmin)
        def fresh(self, name): self.n += 1; return Int(f'{name}_{self.n}')
        def upper(self, P): kx, jx, ky, jy = P; return Or(ky > kx, And(ky == kx, jy >= jx))
        def Fup(self, P, guard, depth=0):
            kx, jx, ky, jy = P; b = self.b
            kxp, jxp, kd, jd = self.fresh('kxp'), self.fresh('jxp'), self.fresh('kd'), self.fresh('jd')
            conv_x = Or([And(kxp == kx - c, jxp == jx - kx + c * (b + 1)) for c in range(0, 4)])
            e = (ky - kx) + (jy - jx)
            conv_d = Or([And(kd == ky - kx + c, jd == e - c * (b - 1)) for c in range(-1, 8)])
            self.s.add(Implies(guard, And(conv_x, 0 <= jxp, jxp <= b, conv_d, 0 <= jd, jd <= b - 2)))
            B = dict(kxp=kxp, jxp=jxp, kd=kd, jd=jd, kx=kx, jx=jx, ky=ky, jy=jy); self.aux.append(B)
            tw = tz(trees['walls'], build(B, b, self.m, need['walls'])); tb = tz(trees['band'], build(B, b, self.m, need['band']))
            wall = lt(kx, jx, par.wx(b))
            if depth == 2: return If(wall, tw, tb)
            qx = sub(kx, jx, par.wx(b), b); qy = sub(ky, jy, par.wy(b), b)
            return If(wall, tw, If(kd < par.kdmax(b), tb, self.Fup((qx[0], qx[1], qy[0], qy[1]), And(guard, Not(wall), kd >= par.kdmax(b)), depth + 1)))
        def F(self, P, exists):
            up = self.upper(P); kx, jx, ky, jy = P
            return If(up, self.Fup(P, And(exists, up)), self.Fup((ky, jy, kx, jx), And(exists, Not(up))))
    def point(C):
        kx, jx, ky, jy = Ints('kx jx ky jy'); b = C.b; P = (kx, jx, ky, jy)
        C.s.add(kx >= 0, ky >= 0, 0 <= jx, jx < b, 0 <= jy, jy < b, C.upper(P)); return P
    def report(C, r, label, t0, extra=None):
        print(f'{par.name}: {label}, all b >= {par.bmin}: {r} ({time.time()-t0:.1f}s)', flush=True)
        if r == sat and extra: extra(C.s.model())
        return r

    if what == 'conv':
        for label, body in (('x-conversion', 'x'), ('d-conversion', 'd')):
            C = Ctx(); kx, jx, ky, jy = point(C); b = C.b; C.s.add(kx <= b + 9, ky <= 3 * b + 2)
            if body == 'x': C.s.add(Not(Or([And(0 <= jx - kx + c * (b + 1), jx - kx + c * (b + 1) <= b) for c in range(0, 4)])))
            else:
                e = (ky - kx) + (jy - jx); C.s.add(Not(Or([And(0 <= e - c * (b - 1), e - c * (b - 1) <= b - 2) for c in range(-1, 8)])))
            t0 = time.time(); report(C, C.s.check(), f'{label} has no solution for some point (unsat = it always has one)', t0)
        return
    if what in ('mex_walls', 'mex_rest'):
        C = Ctx(); P = point(C); kx, jx, ky, jy = P; b = C.b
        C.s.add(lt(kx, jx, par.Xd(b)), lt(ky, jy, par.Yd(b)))
        val = C.Fup(P, BoolVal(True)); wall = lt(kx, jx, par.wx(b)); C.s.add(wall if what == 'mex_walls' else Not(wall))
        k1, j1 = sub(kx, jx, (0, 1), b); l1, i1 = sub(ky, jy, (0, 1), b)
        opts = [(And(Or(kx >= 1, jx >= 1), ky >= 1), (k1, j1, ky - 1, jy)),
                (And(kx >= 1, Or(ky >= 1, jy >= 1)), (kx - 1, jx, l1, i1)),
                (And(Or(kx >= 2, And(kx == 1, jx >= 1)), Or(ky >= 2, And(ky == 1, jy >= 1))), (k1 - 1, j1, l1 - 1, i1))]
        vs = [C.F(Q, e) for e, Q in opts]
        has = lambda k: Or([And(e, v == k) for (e, _), v in zip(opts, vs)])
        mex = If(Not(has(0)), 0, If(Not(has(1)), 1, If(Not(has(2)), 2, 3)))
        C.s.add(val != mex); t0 = time.time(); r = C.s.check()
        def ex(M):
            g = lambda v: M.eval(v, model_completion=True).as_long(); bb = g(b)
            print('  counterexample: b =', bb, 'x =', g(kx) * bb + g(jx), 'y =', g(ky) * bb + g(jy), 'F =', g(val), 'mex =', g(mex))
        return report(C, r, f'mex rule violated somewhere in the window, {"walls" if what=="mex_walls" else "band and above"} (unsat = never)', t0, ex)
    if what in ('h1', 'h2', 'h3'):
        C = Ctx(); P = point(C); kx, jx, ky, jy = P; b = C.b
        v0 = C.Fup(P, BoolVal(True)); kd = C.aux[0]['kd']
        if what == 'h1':
            C.s.add(lt(kx, jx, (1, 1)), ky <= 2 * b - 1); sx, sy = par.wx(b), par.wy(b)                      # x < 1+b, y <= 2b^2-1
        elif what == 'h2':
            C.s.add(Not(lt(kx, jx, (1, 1))), lt(kx, jx, par.H2x(b)))
            C.s.add(Or(And(ky == kx, jy - jx <= b - 2), And(ky == kx + 1, jy <= jx - 2))); sx, sy = par.wx(b), par.wy(b)   # 0 <= y-x <= b-2
        else:
            C.s.add(Not(lt(kx, jx, par.wx(b))), lt(kx, jx, par.H3x(b)), kd < par.kdmax(b)); sx = sy = par.qd(b)
        qx = add(kx, jx, sx, b); qy = add(ky, jy, sy, b)
        v1 = C.Fup((qx[0], qx[1], qy[0], qy[1]), BoolVal(True))
        C.s.add(v0 != v1); t0 = time.time(); r = C.s.check()
        def ex(M):
            g = lambda v: M.eval(v, model_completion=True).as_long(); bb = g(b)
            print('  counterexample: b =', bb, 'x =', g(kx) * bb + g(jx), 'y =', g(ky) * bb + g(jy), g(v0), g(v1))
        return report(C, r, f'{what.upper()} violated (unsat = never)', t0, ex)
    if what == 'corrupt':
        import copy
        orig = copy.deepcopy(trees['band']); leaves = []
        def walk(t, path):
            for k in (2, 3):
                if isinstance(t[k], list): walk(t[k], path + [k])
                else: leaves.append(path + [k])
        walk(trees['band'], [])
        for path in (leaves[3], leaves[len(leaves) // 2], leaves[-4]):
            t = trees['band']
            for k in path[:-1]: t = t[k]
            old = t[path[-1]]; t[path[-1]] = (old + 1) % 4
            json.dump(dict(tree=trees['band']), open(f'data/a1_{par.name}_tree_band.json.tmp', 'w'))
            import os; os.replace(f'data/a1_{par.name}_tree_band.json', f'data/a1_{par.name}_tree_band.json.keep'); os.replace(f'data/a1_{par.name}_tree_band.json.tmp', f'data/a1_{par.name}_tree_band.json')
            try:
                print(f'  one band leaf changed from {old} to {(old+1)%4}: ', end='', flush=True); z3_part(par, 'mex_rest')
            finally:
                os.replace(f'data/a1_{par.name}_tree_band.json.keep', f'data/a1_{par.name}_tree_band.json')
            t[path[-1]] = old
        return

if __name__ == '__main__':
    par = Par(sys.argv[1]); what = sys.argv[2]
    if what == 'fit': fit(par)
    elif what == 'numeric': numeric(par, [int(t) for t in sys.argv[3].split(',')])
    else: z3_part(par, what)
