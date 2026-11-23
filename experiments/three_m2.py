"""Linear regime m (default 2): (2m-1)a <= b <= 2ma.  w1 = 2m*u+v, w2 = u+2m*v.
(1) exact set of diagonals d=y-x on which G(P+w1)=G(P) holds everywhere;
(2) on the small region (neither w1 nor w2 fits) compare G with L = longest u/v run."""
import sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast
from three_formula import longest

def run(arg):
    a, b, m = arg; N = 1400; c = b - a
    G = sg_fast([(a, b), (b, a), (a + b, a + b)], N, N).astype(np.int32)
    w1 = (2 * m * a + b, 2 * m * b + a)
    X, Y = np.meshgrid(np.arange(N - w1[0]), np.arange(N - w1[1]), indexing='ij')
    D = (G[w1[0]:, w1[1]:] != G[:N - w1[0], :N - w1[1]])
    dd = (Y - X)
    badd = np.unique(dd[D])
    dmin_ok = int(badd.max()) + 1 if len(badd) and badd.max() < 0 else (None if len(badd) else -10**9)
    posbad = int((badd >= 0).sum())
    L = longest([(a, b), (b, a)], N)
    XX, YY = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    small = ~((XX >= w1[0]) & (YY >= w1[1])) & ~((XX >= w1[1]) & (YY >= w1[0]))
    badL = int(((G != L) & small).sum()); tot = int(small.sum())
    return a, b, c, dmin_ok, posbad, badL, tot, int(G[small].max()), int(L[small].max())

if __name__ == '__main__':
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    pairs = [(a, b, m) for a in range(1, 8) for b in range((2 * m - 1) * a, 2 * m * a + 1)]
    with Pool(len(pairs)) as p: res = p.map(run, pairs)
    for a, b, c, dmin, posbad, badL, tot, gm, lm in res:
        print(f'a={a} b={b} c={c}: translation ok for y-x >= {dmin} (={dmin/c if dmin else 0:.2f}c; bad diagonals >=0: {posbad}); small region: G!=L on {badL}/{tot}, maxG={gm}, maxL={lm}')
