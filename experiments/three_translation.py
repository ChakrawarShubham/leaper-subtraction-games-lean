"""Test: in T(a,b)={(a,b),(b,a),(a+b,a+b)}, for y>=x, G(P + (m+1)u + m v) = G(P), u=(a,b), v=(b,a),
in the 'linear' regimes (2m-1)a <= b <= 2ma (m=1 also a<=b). Also report what happens in quadratic regimes
(try all small (i,j): G(P+iu+jv)=G(P) on y>=x)."""
import sys, json
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def regime(a, b):
    m = 1
    while True:
        if b <= 2 * m * a and (m == 1 or (2 * m - 1) * a <= b): return m, 'lin'
        if 2 * m * a < b < (2 * m + 1) * a: return m, 'quad'
        m += 1

def fails(G, w):
    N = G.shape[0]
    if w[0] >= N or w[1] >= N: return None
    X, Y = np.meshgrid(np.arange(N - w[0]), np.arange(N - w[1]), indexing='ij')
    D = (G[w[0]:, w[1]:] != G[:N - w[0], :N - w[1]]) & (Y >= X)
    return int(D.sum())

def analyze(ab):
    a, b = ab; p = a + b
    m, kind = regime(a, b)
    N = 1600
    G = sg_fast([(a, b), (b, a), (p, p)], N, N)
    out = dict(a=a, b=b, m=m, kind=kind)
    w = ((m + 1) * a + m * b, (m + 1) * b + m * a)
    out['pred_fail'] = fails(G, w)
    if kind == 'quad' or out['pred_fail']:
        good = []
        for i in range(0, 40):
            for j in range(0, 40):
                if i + j == 0: continue
                w2 = (i * a + j * b, i * b + j * a)
                if w2[0] < N // 2 and w2[1] < N // 2 and fails(G, w2) == 0: good.append((i, j))
        # keep minimal ones
        out['good'] = [g for g in good if not any((h != g and h[0] <= g[0] and h[1] <= g[1]) for h in good)][:6]
    return out

if __name__ == '__main__':
    amax = int(sys.argv[1])
    pairs = [(a, b) for a in range(1, amax + 1) for b in range(a, 7 * a + 1)]
    with Pool(150) as pool: res = pool.map(analyze, pairs, chunksize=1)
    json.dump(res, open('data/three_translation.json', 'w'))
    lin = [r for r in res if r['kind'] == 'lin']
    print(f"linear regimes: {sum(r['pred_fail'] == 0 for r in lin)}/{len(lin)} pairs with zero failures of G(P+(m+1)u+mv)=G(P) on y>=x (1600x1600)")
    for r in lin:
        if r['pred_fail'] != 0: print('   FAIL', r)
    print('quadratic regimes: minimal (i,j) with exact translation i*u+j*v on y>=x')
    for r in res:
        if r['kind'] == 'quad': print('  ', (r['a'], r['b']), 'm', r['m'], 'pred(m+1,m) fails:', r['pred_fail'], 'good:', r.get('good'))
