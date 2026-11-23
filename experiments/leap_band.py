"""Leaper L(a,b): moves (x,y)->(x-a,y-b),(x-b,y-a). Study diagonals G(x,x+d)."""
import sys, itertools, json
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from sg_core import sg_2d, sg_subtraction

def leap_moves(a, b):
    def mv(x, y):
        if x >= a and y >= b: yield (x - a, y - b)
        if x >= b and y >= a: yield (x - b, y - a)
    return mv

def analyze(ab):
    a, b = ab
    p = a + b
    N = 12 * p + 40
    G = sg_2d(leap_moves(a, b), N)
    g = sg_subtraction((a, b), N)
    assert (G == G.T).all()
    res = {'a': a, 'b': b}
    # threshold: smallest D0 s.t. G(x,x+d)=g(x) for all d>=D0, x+d<N
    D0 = None
    for D in range(0, N // 2):
        if all(G[x, x + d] == g[x] for d in range(D, N // 2) for x in range(0, N - d - 0) if x + d < N and x < N // 2):
            D0 = D; break
    res['D0'] = D0
    # periodicity of each diagonal in x with period p
    per_ok = True
    for d in range(0, (D0 or 0) + 1):
        seq = [G[x, x + d] for x in range(N - d)]
        L = len(seq) // 2
        if any(seq[x] != seq[x + p] for x in range(L)):
            per_ok = False
    res['diag_periodic_p'] = per_ok
    return res

if __name__ == '__main__':
    pairs = [(a, b) for a, b in itertools.combinations(range(1, 13), 2)]
    with Pool(200) as pool:
        res = pool.map(analyze, pairs)
    json.dump(res, open('data/leap_band.json', 'w'))
    for r in res:
        print(r)
