"""Fast row-vectorised SG tables for finite 2-D vector subtraction games (all moves have positive first coord)."""
import sys
import numpy as np
from multiprocessing import Pool

def sg_fast(moves, N, M=None):
    M = M or N
    G = np.zeros((N, M), dtype=np.int8)
    for x in range(N):
        seen = np.zeros((4, M), dtype=bool)   # values 0..3
        for (u, v) in moves:
            if x >= u and v < M:
                row = G[x - u, :M - v]
                idx = np.arange(v, M)
                seen[row, idx] = True
        G[x] = np.argmin(np.vstack([seen, np.zeros((1, M), dtype=bool)]), axis=0)
    return G

def seq_period(s):
    """(pre, period) of an eventually periodic sequence, judged on the available prefix; None if not seen."""
    n = len(s)
    for q in range(1, n // 3):
        d = np.nonzero(s[q:] != s[:-q])[0]
        pre = 0 if len(d) == 0 else int(d[-1]) + 1
        if pre + 2 * q <= n * 2 // 3: return pre, q
    return None

def analyze(ab):
    a, b = ab; p = a + b
    N = 6000
    G = sg_fast([(a, b), (b, a), (p, p)], N)
    out = []
    for d in range(0, 4 * p):
        s = np.array([G[x, x + d] for x in range(N - d)])
        out.append(seq_period(s))
    pers = sorted({o[1] for o in out if o}); pres = max((o[0] for o in out if o), default=None)
    return a, b, pers, pres, sum(o is None for o in out), int(G.max())

if __name__ == '__main__':
    pairs = [(a, b) for a in range(1, 8) for b in range(a + 1, 3 * a + 5)]
    with Pool(120) as pool: res = pool.map(analyze, pairs, chunksize=1)
    for a, b, pers, pres, nn, mx in res:
        p = a + b
        print(f'({a},{b}) p={p} diag periods={pers} (as mult of p: {[round(q/p,3) for q in pers]}) max pre={pres} undetected={nn}')
