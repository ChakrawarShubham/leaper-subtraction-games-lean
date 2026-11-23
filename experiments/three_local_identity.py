"""Is the local shift rule tau self-consistent as a purely local statement?
Cells: Q and its descendants up to depth 2 under u, v, s (with u+v=s):
  depth 2: Q-2u, Q-u-v, Q-2v, Q-u-s, Q-v-s, Q-2s   (free values 0..3)
  depth 1: Q-u, Q-v, Q-s  (mex of their options);  depth 0: Q.
tau(g; gu, gv, gs): (1;2,0,3)->3, (1;3,0,2)->3, (3;0,1,2)->1, (3;0,2,1)->1, else g.
Claim tested: tau(Q) = mex{tau(Q-u), tau(Q-v), tau(Q-s)}, where tau at depth 1 uses the depth-2 values."""
import itertools, sys
from collections import Counter
def mex(*v):
    k = 0
    while k in v: k += 1
    return k
def tau(g, gu, gv, gs):
    if (g, gu, gv, gs) in ((1, 2, 0, 3), (1, 3, 0, 2)): return 3
    if (g, gu, gv, gs) in ((3, 0, 1, 2), (3, 0, 2, 1)): return 1
    return g
bad = []; tot = 0
for uu, uv, vv, us, vs, ss in itertools.product(range(4), repeat=6):
    # options: (Q-u): Q-2u, Q-u-v, Q-u-s ; (Q-v): Q-u-v, Q-2v, Q-v-s ; (Q-s): Q-u-s, Q-v-s, Q-2s
    gu, gv, gs = mex(uu, uv, us), mex(uv, vv, vs), mex(us, vs, ss)
    g = mex(gu, gv, gs); tot += 1
    lhs = tau(g, gu, gv, gs)
    rhs = mex(tau(gu, uu, uv, us), tau(gv, uv, vv, vs), tau(gs, us, vs, ss))
    if lhs != rhs: bad.append(((uu, uv, vv, us, vs, ss), (gu, gv, gs), g, lhs, rhs))
print('locally valid depth-2 configurations:', tot, ' identity fails on:', len(bad))
for b in bad[:12]: print('   depth2 (uu,uv,vv,us,vs,ss)=%s depth1 (gu,gv,gs)=%s g=%d tau(Q)=%d mex(tau(options))=%d' % b)
if len(sys.argv) > 1:
    # which depth-2 configurations actually occur in the mirrored band (away from walls and band edges)?
    import numpy as np
    sys.path.insert(0, 'experiments')
    from three_fast import sg_fast
    occ = Counter()
    for a, b in [(1,3),(1,4),(2,7),(3,10),(3,11),(4,13),(1,5),(1,6),(2,11),(3,16),(1,7),(1,8)]:
        m = (b + a - 1) // (2 * a) if b % a else (b // a + 1) // 2
        N = 700; c = b - a; W = (2 * m - 1) * c; p = 2 * m * a + b
        G = sg_fast([(a, b), (b, a), (a + b, a + b)], N, N).astype(int)
        for x in range(3 * p + 2 * (a + b), N):
            for d in range(-W + 2 * c, -2 * c):   # so that all depth-2 cells stay strictly inside the mirrored band
                y = x + d
                if y < 3 * p + 2 * (a + b): continue
                f = lambda i, j: int(G[x - i * a - j * b, y - i * b - j * a])
                occ[(f(2,0), f(1,1), f(0,2), f(2,1), f(1,2), f(2,2))] += 1
    badset = {b[0] for b in bad}
    print('configurations that occur:', len(occ), ' of which the identity fails on:', sum(1 for k in occ if k in badset))
