"""Compare the 2-D three-move game T(a,b) with the 1-D additive game {a,b,a+b}.
For each pair: (1) does G(x,y) = g1(min(x,y)) once |x-y| is large, and what is the smallest band width D
with G(x,y) = g1(min) for all |x-y| >= D on the board; (2) for 2a<b<3a, gcd(a,b-a)=1, check the
Larsson-Manabe 1-D classes W0..W3 against g1."""
import sys, math
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def g1(a, b, N):
    g = np.zeros(N, dtype=np.int64)
    for x in range(N):
        s = {int(g[x - m]) for m in (a, b, a + b) if x >= m}
        k = 0
        while k in s: k += 1
        g[x] = k
    return g

def lm_classes(a, b, N):
    d = b - a; W0 = sorted({n + a * (n // a) + b * (n // d) for n in range(N)})
    W0 = [w for w in W0 if w < N]; S0 = set(W0)
    val = {}
    for w in W0: val[w] = 0
    for w in W0:
        if w + a < N: val.setdefault(w + a, 1)
        if w - b >= 0: val.setdefault(w - b, 2)
        if w - d >= 0 and (w - d) not in S0: val.setdefault(w - d, 3)
    return val

def run(ab):
    a, b = ab; N = 900
    G = sg_fast([(a, b), (b, a), (a + b, a + b)], N, N).astype(np.int64)
    g = g1(a, b, N)
    X, Y = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    m = np.minimum(X, Y); dd = np.abs(X - Y)
    bad = (G != g[m])
    # smallest D such that no mismatch with |x-y| >= D, using only rows with min < N - 2*D region (all of board here)
    Dmax = int(dd[bad].max()) + 1 if bad.any() else 0
    lm = None
    if 2 * a < b < 3 * a and math.gcd(a, b - a) == 1:
        val = lm_classes(a, b, 600)
        lm = sum(1 for x in range(400) if val.get(x, -1) != g[x])
    return a, b, Dmax, lm

if __name__ == '__main__':
    pairs = [(a, b) for a in range(1, 9) for b in range(2 * a + 1, 6 * a + 1)]
    with Pool(120) as p: res = p.map(run, pairs)
    for a, b, D, lm in res:
        reg = 'quad' if any(2*m*a < b < (2*m+1)*a for m in range(1, 4)) else 'lin'
        print(f'a={a} b={b} {reg:4s} band width needed D={D:4d}  (D/(b-a)={D/(b-a):.2f})' + ('' if lm is None else f'  LM classes vs 1-D: {lm} mismatches'))
