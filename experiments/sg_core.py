"""Core Sprague-Grundy utilities used by all exploration scripts."""
import numpy as np

def mex(vals):
    s = set(vals)
    m = 0
    while m in s:
        m += 1
    return m

def sg_subtraction(S, N):
    """SG sequence g[0..N) of 1-heap subtraction game with finite set S."""
    g = [0] * N
    for n in range(N):
        g[n] = mex(g[n - s] for s in S if s <= n)
    return g

def exact_period(S, g):
    """Exact (preperiod, period) for a finite subtraction set S using the
    standard window criterion: if the length-max(S) window starting at n equals
    the one starting at n+p, the sequence is periodic from n with period p."""
    m = max(S)
    N = len(g)
    seen = {}
    for n in range(N - m + 1):
        w = tuple(g[n:n + m])
        if w in seen:
            n0 = seen[w]
            return n0, n - n0
        seen[w] = n
    return None

def sg_2d(moves_fn, N):
    """SG table for a 2D game on [0,N)^2 where moves_fn(x,y) yields options."""
    G = np.zeros((N, N), dtype=np.int32)
    for x in range(N):
        for y in range(N):
            G[x, y] = mex(G[u, v] for (u, v) in moves_fn(x, y))
    return G

def detect_2d_period(G, start=0, maxp=200):
    """Smallest p such that G[x+p,y]==G[x,y] and G[x,y+p]==G[x,y] on [start,N-p)."""
    N = G.shape[0]
    for p in range(1, min(maxp, (N - start) // 2) + 1):
        A = G[start:N - p, start:N - p]
        if np.array_equal(A, G[start + p:N, start:N - p]) and np.array_equal(A, G[start:N - p, start + p:N]):
            return p
    return None
