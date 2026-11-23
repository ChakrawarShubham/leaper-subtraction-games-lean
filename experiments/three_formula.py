"""Candidate global formulas for T(a,b), a<=b<=2a.  L(P) = longest run of u/v leaps from P;
M(P) = max{i+j : i*w1 + j*w2 <= P}, w1 = 2u+v, w2 = u+2v."""
import sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def longest(moves, N):
    L = np.zeros((N, N), dtype=np.int32)
    for x in range(N):
        best = np.zeros(N, dtype=np.int32)
        for (u, v) in moves:
            if x >= u and v < N:
                cand = np.zeros(N, dtype=np.int32); cand[v:] = L[x - u, :N - v] + 1
                best = np.maximum(best, cand)
        L[x] = best
    return L

def check(ab):
    a, b = ab; p = a + b; N = 700
    G = sg_fast([(a, b), (b, a), (p, p)], N, N).astype(np.int32)
    L = longest([(a, b), (b, a)], N)
    w1, w2 = (2 * a + b, a + 2 * b), (a + 2 * b, 2 * a + b)
    M = longest([w1, w2], N)
    H2 = L - 3 * M
    # H1: min over lattice reductions of L  (DP: H1(P) = min(L(P), H1(P-w1), H1(P-w2)))
    H1 = L.copy()
    for x in range(N):
        for w in (w1, w2):
            if x >= w[0]:
                H1[x, w[1]:] = np.minimum(H1[x, w[1]:], H1[x - w[0], :N - w[1]])
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    strip = np.minimum(X, Y) < 2 * a + b
    return a, b, int((G != H1).sum()), int((G != H2).sum()), int((G != L)[strip].sum())

if __name__ == '__main__':
    pairs = [(a, b) for a in range(1, 13) for b in range(a, 2 * a + 1)]
    with Pool(100) as pool: res = pool.map(check, pairs)
    print('pairs:', len(res), ' positions each: 490000')
    print('H1 (min over lattice reductions of L) exact for', sum(r[2] == 0 for r in res), 'pairs')
    print('H2 (L - 3M) exact for', sum(r[3] == 0 for r in res), 'pairs')
    print('G == L on strip min(x,y) < 2a+b for', sum(r[4] == 0 for r in res), 'pairs')
    print('sample mismatch counts (a,b,H1,H2,strip):', res[:12])
