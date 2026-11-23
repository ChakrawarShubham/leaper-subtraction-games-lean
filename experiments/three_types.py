"""Combinatorial types of the three-move board in the regime 3a < b < 4a (m=2).
For each (a,b): window [0,X) x [0,Y) as in the certificate; breakpoints in x (columns that differ from the previous one)
and in y; the cell-value table.  Two games have the same type if their tables coincide."""
import sys, hashlib, math
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def sig(ab):
    a, b = ab; m = 2; p = 2 * m * a + b; r = 2 * m * b + a
    X = 3 * p + r + a + b; Y = 2 * p + 2 * r + (a + b) + (b - a)
    G = sg_fast([(a, b), (b, a), (a + b, a + b)], X, Y).astype(np.int8)
    bx = [0] + [x for x in range(1, X) if np.any(G[x] != G[x - 1])]
    by = [0] + [y for y in range(1, Y) if np.any(G[:, y] != G[:, y - 1])]
    T = G[np.ix_(bx, by)]
    return a, b, len(bx), len(by), hashlib.md5(T.tobytes()).hexdigest()[:10]

if __name__ == '__main__':
    pairs = [(a, b) for a in range(5, 24) for b in range(3 * a + 1, 4 * a) if math.gcd(a, b) == 1]
    with Pool(150) as P: res = P.map(sig, pairs)
    res.sort(key=lambda t: t[1] / t[0])
    types = {}
    for a, b, nx, ny, h in res: types.setdefault((nx, ny, h), []).append((a, b))
    print(len(res), 'coprime pairs, 5 <= a <= 23;', len(types), 'distinct cell tables')
    for (nx, ny, h), lst in sorted(types.items(), key=lambda kv: min(b / a for a, b in kv[1])):
        rs = [b / a for a, b in lst]
        print(f'  table {h} ({nx} x {ny} cells): {len(lst):3d} pairs, b/a from {min(rs):.4f} to {max(rs):.4f}   e.g. {lst[:3]}')
