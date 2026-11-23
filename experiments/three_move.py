"""Three-move game T(a,b): moves (a,b),(b,a),(a+b,a+b). Explore SG structure."""
import sys, itertools
from multiprocessing import Pool
import numpy as np

def sg_table(moves, N):
    G = np.zeros((N, N), dtype=np.int8)
    for s in range(2 * N - 1):
        for x in range(max(0, s - N + 1), min(s, N - 1) + 1):
            y = s - x
            o = {G[x - u, y - v] for (u, v) in moves if x >= u and y >= v}
            m = 0
            while m in o: m += 1
            G[x, y] = m
    return G

def T(a, b, N): return sg_table([(a, b), (b, a), (a + b, a + b)], N)

def diag_period(G, maxk=400):
    """smallest q>0 with G[x+q,y+q]==G[x,y] everywhere (pure), else smallest (pre,q) eventual in min(x,y)>=pre."""
    N = G.shape[0]
    for q in range(1, min(maxk, N // 3)):
        if (G[q:, q:] == G[:-q, :-q]).all(): return (0, q)
    for q in range(1, min(maxk, N // 3)):
        D = (G[q:, q:] != G[:-q, :-q])
        idx = np.argwhere(D)
        if len(idx) == 0: return (0, q)
        pre = int(np.minimum(idx[:, 0], idx[:, 1]).max()) + 1
        if pre < N // 3: return (pre, q)
    return None

def analyze(ab):
    a, b = ab
    p = a + b
    N = 14 * p + 20
    G = T(a, b, N)
    return a, b, int(G.max()), diag_period(G)

if __name__ == '__main__':
    if len(sys.argv) > 1:
        a, b = int(sys.argv[1]), int(sys.argv[2]); N = int(sys.argv[3]) if len(sys.argv) > 3 else 4 * (a + b)
        G = T(a, b, N)
        for x in range(N): print(f'{x:3d} ' + ''.join(str(v) for v in G[x]))
    else:
        pairs = [(a, b) for a in range(1, 11) for b in range(a, 3 * a + 4)]
        with Pool(200) as pool: res = pool.map(analyze, pairs)
        for a, b, mx, dp in res:
            print(f'({a},{b}) p={a+b} max={mx} diag(pre,period)={dp}' + (f'  period/p={dp[1]/(a+b):g}' if dp else ''))
