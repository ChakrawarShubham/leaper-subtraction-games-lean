"""Search for translation rules in the quadratic regimes 2ma < b < (2m+1)a of T(a,b) = {(a,b),(b,a),(a+b,a+b)}.

For every candidate vector w = (p, r), p <= r, find the smallest D >= 0 such that
    G(P + w) = G(P)   for all P = (x, y) in the table with y - x >= D
(D = None if no such D below the table limit).  D = 0 is statement (A) of the linear regimes.
Also records, for the best vectors, whether the equality needs x >= some X0 (a pre-period) instead.

Usage: python experiments/three_quad_search.py a b [N]
"""
import sys, json, math
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast


def best_D(G, p, r, xmin=0):
    """smallest D with G[x+p, y+r] == G[x, y] for all x >= xmin, y - x >= D inside the table; None if none."""
    N = G.shape[0]
    A = G[xmin:N - p, :N - r]
    B = G[xmin + p:, r:]
    ne = A != B
    xs, ys = np.nonzero(ne)
    xs = xs + xmin
    up = ys >= xs                      # failures on or above the diagonal
    if not up.any():
        return 0
    d = int((ys[up] - xs[up]).max()) + 1
    # require a real margin: D must leave a non-trivial tested region
    return d


def main():
    a, b = int(sys.argv[1]), int(sys.argv[2])
    q = a + b
    m = 1
    while not (2 * m * a < b < (2 * m + 1) * a):
        m += 1
        if m > 50: raise SystemExit('not in a quadratic regime')
    L = q * (2 * b - (2 * m - 1) * a) // math.gcd(a, b)          # conjectured diagonal period
    N = int(sys.argv[3]) if len(sys.argv) > 3 else max(1200, 6 * L)
    G = sg_fast([(a, b), (b, a), (q, q)], N).astype(np.int8)
    PMAX, RMAX = min(N // 4, 2 * L + q), min(N // 3, 3 * L + q)
    rng = np.random.default_rng(0)
    # sample of test points well above the diagonal and away from the walls, for a cheap first filter
    res = []
    for p in range(1, PMAX + 1):
        for r in range(p, RMAX + 1):
            xs = rng.integers(q, N - p - 1, 300)
            ys = np.minimum(xs + rng.integers(0, N // 3, 300), N - r - 1)
            ok = ys >= xs
            if not np.array_equal(G[xs[ok], ys[ok]], G[xs[ok] + p, ys[ok] + r]):
                # not valid on the whole upper half; still may be valid far from the diagonal: test far sample
                far = ys - xs >= N // 4
                if far.sum() < 20 or not np.array_equal(G[xs[far], ys[far]], G[xs[far] + p, ys[far] + r]):
                    continue
            D = best_D(G, p, r)
            Dx = best_D(G, p, r, xmin=min(N // 4, 2 * L))
            res.append((p, r, D, Dx))
    lim = N // 3
    res = [t for t in res if t[2] < lim or t[3] < lim]
    res.sort(key=lambda t: (min(t[2], t[3]), t[0] + t[1]))
    print(f'T({a},{b}) m={m} conjectured diagonal period L={L}, table {N}x{N}, vectors tested p<={PMAX}, r<={RMAX}')
    print('valid on the whole upper half (D=0):', [(p, r) for p, r, D, Dx in res if D == 0][:12])
    print('valid on the upper half after a pre-period in x (Dx=0):', [(p, r) for p, r, D, Dx in res if Dx == 0 and D != 0][:12])
    print('best 15 (p, r, D, D after pre-period):')
    for t in res[:15]:
        print('  ', t)
    json.dump(dict(a=a, b=b, m=m, L=L, N=N, res=res[:200]), open(f'data/three_quad_search_{a}_{b}.json', 'w'))


if __name__ == '__main__':
    main()
