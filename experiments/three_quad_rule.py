"""Test the conjectured translation in the quadratic regimes 2ma < b < (2m+1)a:
   w = 2(b - m a) u + a v = (p, r),  q = p + r.
   (A_D)  G(P + w) = G(P) for y - x >= D          -> report the smallest D that works on the table
   (B)    G(P + (q,q)) = G(P) for x >= X0, 0 <= y - x < W + D, W = r - p -> report smallest X0 (None if it fails)
"""
import sys, math, json
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def regime(a, b):
    m = 1
    while True:
        if b <= 2 * m * a: return None
        if b < (2 * m + 1) * a: return m
        m += 1

def run(ab):
    a, b = ab; m = regime(a, b); c = b - a
    al = 2 * (b - m * a); p = al * a + a * b; r = al * b + a * a; q = p + r; W = r - p
    N = 3 * q + 2 * p + 50
    G = sg_fast([(a, b), (b, a), (a + b, a + b)], N).astype(np.int8)
    ne = G[:N - p, :N - r] != G[p:, r:]
    xs, ys = np.nonzero(ne); up = ys >= xs
    D = int((ys[up] - xs[up]).max()) + 1 if up.any() else 0
    # (B) in the band 0 <= y-x < W + D
    ne = G[:N - q, :N - q] != G[q:, q:]
    xs, ys = np.nonzero(ne); band = (ys >= xs) & (ys < xs + W + D)
    X0 = int(xs[band].max()) + 1 if band.any() else 0
    # is the band period needed from further out than what the table can show?
    okB = X0 < N - q - 2 * q
    return dict(a=a, b=b, m=m, p=p, r=r, q=q, W=W, D=D, X0=X0, okB=bool(okB), N=N, eps=(2 * m + 1) * a - b, g=math.gcd(a, b))

if __name__ == '__main__':
    amax = int(sys.argv[1])
    pairs = [(a, b) for a in range(2, amax + 1) for b in range(2 * a + 1, 7 * a) if regime(a, b) in (1, 2, 3)]
    pairs = [ab for ab in pairs if run.__code__ and (2 * (ab[1] - regime(*ab) * ab[0]) + ab[0]) * (ab[0] + ab[1]) <= 1400]
    with Pool(64) as pool: res = pool.map(run, pairs, chunksize=1)
    json.dump(res, open('data/three_quad_rule.json', 'w'))
    print('pairs', len(res), ' (A_D) small D:', sum(r['D'] <= r['a'] * r['eps'] for r in res), ' (B) ok:', sum(r['okB'] for r in res))
    print(' a  b m    p    r    q    W   D a*eps   X0  X0-p')
    for r in res:
        print(f"{r['a']:2d} {r['b']:2d} {r['m']} {r['p']:4d} {r['r']:4d} {r['q']:4d} {r['W']:4d} {r['D']:3d} {r['a']*r['eps']:4d} {r['X0']:5d} {r['X0']-r['p']:5d} {'' if r['okB'] else 'B?'} {'g>1' if r['g']>1 else ''}")
