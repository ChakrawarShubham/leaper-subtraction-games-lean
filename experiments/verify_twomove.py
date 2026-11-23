"""Independent check of the conjectured nim-value formula for ANY two-move vector subtraction game {u, v}:
   k = reps(u+v, x), y = x - k(u+v), m_w = reps(w, y);  G(x) = mex{ (m_w - 1) mod 2 : w in {u,v}, m_w >= 1 },
   where reps(w, z) = max{m : m*w <= z} = min_{i: w_i>0} floor(z_i / w_i)."""
import itertools, random, sys
from multiprocessing import Pool
import numpy as np

def reps(w, z):
    return min(z[i] // w[i] for i in range(len(w)) if w[i] > 0)

def formula(u, v, x):
    s = tuple(a + b for a, b in zip(u, v))
    k = reps(s, x)
    y = tuple(xi - k * si for xi, si in zip(x, s))
    vals = {(reps(w, y) - 1) % 2 for w in (u, v) if reps(w, y) >= 1}
    m = 0
    while m in vals: m += 1
    return m

def brute(u, v, shape):
    G = np.zeros(shape, dtype=np.int8)
    for x in sorted(itertools.product(*[range(n) for n in shape]), key=sum):
        vals = set()
        for w in (u, v):
            if all(xi >= wi for xi, wi in zip(x, w)):
                vals.add(G[tuple(xi - wi for xi, wi in zip(x, w))])
        m = 0
        while m in vals: m += 1
        G[x] = m
    return G

def check(task):
    u, v, shape = task
    G = brute(u, v, shape)
    bad = [x for x in itertools.product(*[range(n) for n in shape]) if G[x] != formula(u, v, x)]
    return u, v, int(np.prod(shape)), len(bad), (bad[0] if bad else None)

if __name__ == '__main__':
    vecs2 = [w for w in itertools.product(range(7), repeat=2) if any(w)]
    tasks = [(u, v, (70, 70)) for u in vecs2 for v in vecs2 if u <= v]            # includes u == v
    random.seed(1)
    vecs3 = [w for w in itertools.product(range(4), repeat=3) if any(w)]
    tasks += [(random.choice(vecs3), random.choice(vecs3), (16, 16, 16)) for _ in range(400)]
    with Pool(220) as pool:
        res = pool.map(check, tasks, chunksize=4)
    d2 = [r for r in res if len(r[0]) == 2]; d3 = [r for r in res if len(r[0]) == 3]
    print(f'2D: {len(d2)} move pairs (coords 0..6, incl. zero coords and u=v), {sum(r[2] for r in d2):,} positions, '
          f'pairs with mismatch: {sum(r[3] > 0 for r in d2)}')
    print(f'3D: {len(d3)} random move pairs (coords 0..3), {sum(r[2] for r in d3):,} positions, '
          f'pairs with mismatch: {sum(r[3] > 0 for r in d3)}')
    print('first failures:', [r for r in res if r[3]][:5])
