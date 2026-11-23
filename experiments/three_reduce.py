"""T(a,b), a<=b<=2a.  Claims:
 (R)  G(P) = L(P) whenever neither w1=2u+v nor w2=u+2v fits in P      (L = longest u/v run)
 (T1) G(P+w1) = G(P) whenever y-x >= -2c ;  (T2) mirror.
 (RED) hence G(P) = L(reduce(P)) with the greedy reduction; verified pointwise."""
import sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast
from three_formula import longest

def check(ab):
    a, b = ab; p, c = a + b, b - a; N = 600
    G = sg_fast([(a, b), (b, a), (p, p)], N, N).astype(np.int32)
    L = longest([(a, b), (b, a)], N)
    w1, w2 = (2 * a + b, a + 2 * b), (a + 2 * b, 2 * a + b)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    R = ~((X >= w1[0]) & (Y >= w1[1])) & ~((X >= w2[0]) & (Y >= w2[1]))
    badR = int((G != L)[R].sum()); maxLR = int(L[R].max())
    D = (G[w1[0]:, w1[1]:] != G[:N - w1[0], :N - w1[1]]) & ((Y - X)[:N - w1[0], :N - w1[1]] >= -2 * c)
    badT = int(D.sum())
    # greedy reduction, pointwise on a sample
    rng = np.random.default_rng(a * 100 + b); badRed = 0
    for _ in range(20000):
        x, y = int(rng.integers(0, N)), int(rng.integers(0, N)); x0, y0 = x, y
        while True:
            if x >= w1[0] and y >= w1[1] and y - x >= -c: x -= w1[0]; y -= w1[1]
            elif x >= w2[0] and y >= w2[1] and y - x <= c: x -= w2[0]; y -= w2[1]
            else: break
        badRed += int(G[x0, y0] != L[x, y])
    return a, b, badR, badT, badRed, maxLR

if __name__ == '__main__':
    pairs = [(a, b) for a in range(1, 21) for b in range(a, 2 * a + 1)]
    with Pool(150) as pool: res = pool.map(check, pairs)
    print(f'{len(res)} pairs (a<=20, a<=b<=2a), 600x600 each')
    print('(R)  G==L where neither w1 nor w2 fits: exact in', sum(r[2] == 0 for r in res), 'pairs; max L there:', max(r[5] for r in res))
    print('(T1) translation for y-x>=-2c: exact in', sum(r[3] == 0 for r in res), 'pairs')
    print('(RED) greedy reduction then L, 20000 random positions/pair: exact in', sum(r[4] == 0 for r in res), 'pairs')
    print('failures:', [r for r in res if r[2] or r[3] or r[4]][:8])
