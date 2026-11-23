"""Linear regimes m >= 2 of T(a,b): (2m-1)a <= b <= 2ma.  c=b-a, w1=2m*u+v=(2ma+b, 2mb+a), q=(2m+1)(a+b), W=(2m-1)c.
Tests on an N x N table (exhaustive over the table):
 (A) G(P+w1) = G(P) for every P with y >= x.
 (B) G(P+(q,q)) = G(P) for every P with 0 <= y-x < W and x >= 2ma+b   (band, diagonal period).
 (B0) same without the restriction on x (to see whether the restriction is needed).
 (D) for every Q with -c <= y-x < 0: G(Q+w1) = G(Q), or {G(Q), G(Q+w1)} = {1,3}."""
import sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def run(arg):
    a, b, m = arg; N = 1500; c = b - a; W = (2 * m - 1) * c; q = (2 * m + 1) * (a + b)
    G = sg_fast([(a, b), (b, a), (a + b, a + b)], N, N).astype(np.int32)
    w = (2 * m * a + b, 2 * m * b + a)
    X, Y = np.meshgrid(np.arange(N - w[0]), np.arange(N - w[1]), indexing='ij'); d = Y - X
    g0 = G[:N - w[0], :N - w[1]]; g1 = G[w[0]:, w[1]:]
    A = int(((g0 != g1) & (d >= 0)).sum()); nA = int((d >= 0).sum())
    low = (d < 0) & (d >= -c)
    okD = (g0 == g1) | ((g0 + g1 == 4) & (g0 % 2 == 1))
    D = int((~okD & low).sum()); nD = int(low.sum()); nswap = int(((g0 != g1) & low).sum())
    X2, Y2 = np.meshgrid(np.arange(N - q), np.arange(N - q), indexing='ij'); d2 = Y2 - X2
    band = (d2 >= 0) & (d2 < W)
    diff = G[:N - q, :N - q] != G[q:, q:]
    B0 = int((diff & band).sum()); B = int((diff & band & (X2 >= w[0])).sum()); nB = int((band & (X2 >= w[0])).sum())
    return a, b, m, A, nA, B, nB, B0, D, nD, nswap

if __name__ == '__main__':
    pairs = [(a, b, m) for m in (2, 3, 4) for a in range(1, 8) for b in range((2 * m - 1) * a, 2 * m * a + 1)]
    with Pool(min(150, len(pairs))) as p: res = p.map(run, pairs)
    print(len(res), 'pairs (m=2,3,4; a<=7), 1500x1500 tables')
    print('(A) translation on y>=x: exact in', sum(r[3] == 0 for r in res), 'pairs; positions tested', sum(r[4] for r in res))
    print('(B) band diagonal period, x>=2ma+b: exact in', sum(r[5] == 0 for r in res), 'pairs; positions', sum(r[6] for r in res))
    print('(B0) same without x restriction: exact in', sum(r[7] == 0 for r in res), 'pairs')
    print('(D) 1<->3 swap rule on -c<=d<0: exact in', sum(r[8] == 0 for r in res), 'pairs; positions', sum(r[9] for r in res), '; actual swaps', sum(r[10] for r in res))
    print('failures A:', [r[:4] for r in res if r[3]][:6]); print('failures B:', [(r[0], r[1], r[2], r[5]) for r in res if r[5]][:6]); print('failures D:', [(r[0], r[1], r[2], r[8]) for r in res if r[8]][:6])
