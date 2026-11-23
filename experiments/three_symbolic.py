"""Step 1 of the symbolic certificate for 3a < b < 4a: extract, for each of the five ratio ranges, the breakpoints of the
window table as linear forms i*alpha + j*beta (alpha = b-3a, beta = 4a-b) and the cell-value table, from several games;
then predict the full table of fresh games in the same range from the symbolic description and compare."""
import sys, json, math
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

RANGES = [(3, 1, 13, 4), (13, 4, 10, 3), (10, 3, 7, 2), (7, 2, 11, 3), (11, 3, 4, 1)]   # (lo_num, lo_den, hi_num, hi_den)
def rng(a, b):
    for k, (ln, ld, hn, hd) in enumerate(RANGES):
        if ln * a < ld * b and hd * b < hn * a: return k
    return None

def table(ab):
    a, b = ab; p = 4 * a + b; r = 4 * b + a
    X = 3 * p + r + a + b; Y = 2 * p + 2 * r + (a + b) + (b - a)
    G = sg_fast([(a, b), (b, a), (a + b, a + b)], X, Y).astype(np.int8)
    bx = [0] + [x for x in range(1, X) if np.any(G[x] != G[x - 1])]
    by = [0] + [y for y in range(1, Y) if np.any(G[:, y] != G[:, y - 1])]
    return a, b, bx, by, G[np.ix_(bx, by)].tolist(), G

def fit(samples, axis):
    """common forms (i,j) with i*alpha + j*beta = k-th breakpoint for all samples"""
    n = len(samples[0][axis]); forms = []
    for k in range(n):
        cands = None
        for s in samples:
            al, be = s[1] - 3 * s[0], 4 * s[0] - s[1]
            c = {(i, j) for i in range(0, 120) for j in range(0, 120) if i * al + j * be == s[axis][k]}
            cands = c if cands is None else cands & c
        if len(cands) != 1: return None, k, len(cands)
        forms.append(next(iter(cands)))
    return forms, None, None

if __name__ == '__main__':
    train = [(a, b) for a in range(7, 20) for b in range(3 * a + 1, 4 * a) if math.gcd(a, b) == 1]
    test = [(a, b) for a in range(24, 30) for b in range(3 * a + 1, 4 * a) if math.gcd(a, b) == 1][::3]
    with Pool(150) as P: R = P.map(table, train + test)
    tr, te = R[:len(train)], R[len(train):]
    sym = {}
    for k in range(5):
        S = [s for s in tr if rng(s[0], s[1]) == k]
        if not S: print('range', k, 'no samples'); continue
        nx = {len(s[2]) for s in S}; tabs = {json.dumps(s[4]) for s in S}
        fx, kx, cx = fit(S, 2); fy, ky, cy = fit(S, 3)
        print(f'range {k} ({RANGES[k]}): {len(S)} training games; breakpoint counts {nx}; distinct tables {len(tabs)}; '
              f'x-forms {"ok" if fx else f"FAIL at {kx} ({cx} candidates)"}; y-forms {"ok" if fy else f"FAIL at {ky} ({cy} candidates)"}')
        if fx and fy and len(tabs) == 1: sym[k] = (fx, fy, S[0][4])
    ok = bad = 0
    for a, b, bx, by, T, G in te:
        k = rng(a, b)
        if k not in sym: continue
        fx, fy, T0 = sym[k]; al, be = b - 3 * a, 4 * a - b
        px = [i * al + j * be for i, j in fx]; py = [i * al + j * be for i, j in fy]
        X, Y = G.shape
        ix = np.searchsorted(px, np.arange(X), side='right') - 1; iy = np.searchsorted(py, np.arange(Y), side='right') - 1
        pred = np.array(T0, dtype=np.int8)[np.ix_(ix, iy)]
        if px == sorted(px) and py == sorted(py) and np.array_equal(pred, G): ok += 1
        else: bad += 1; print('   MISMATCH', a, b, 'range', k)
    print(f'prediction of fresh games (24 <= a <= 29) from the symbolic tables: {ok} exact, {bad} wrong')
    json.dump({str(k): {'xforms': v[0], 'yforms': v[1], 'table': v[2]} for k, v in sym.items()}, open('data/three_symbolic_m2.json', 'w'))
