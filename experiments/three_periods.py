"""Stress test of the diagonal-period hypothesis for T(a,b) = {(a,b),(b,a),(a+b,a+b)}."""
import sys, math, json
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast

def predicted(a, b):
    p, g = a + b, math.gcd(a, b)
    m = 1
    while True:
        if (2 * m - 1) * a <= b <= 2 * m * a or (m == 1 and b <= 2 * a): return (2 * m + 1) * p, 'lin'
        if 2 * m * a < b < (2 * m + 1) * a: return p * (2 * b - (2 * m - 1) * a) // g, 'quad'
        m += 1

def seq_period(s, limit):
    n = len(s)
    for q in range(1, limit):
        d = np.nonzero(s[q:] != s[:-q])[0]
        pre = 0 if len(d) == 0 else int(d[-1]) + 1
        if pre + 3 * q <= n: return pre, q
    return None

def analyze(ab):
    a, b = ab; p = a + b
    P, kind = predicted(a, b)
    N = max(6000, 8 * P + 4000)
    G = sg_fast([(a, b), (b, a), (p, p)], N, N)
    pers, pres, und = set(), 0, 0
    for d in sorted(set(list(range(0, p + 1)) + [p + 3, 2 * p, 2 * p + 1, 3 * p + 2, 5 * p])):
        s = np.diagonal(G, d)
        r = seq_period(s, len(s) // 4)
        if r is None: und += 1
        else: pers.add(r[1]); pres = max(pres, r[0])
    L = 1
    for q in pers: L = math.lcm(L, q)
    return dict(a=a, b=b, kind=kind, pred=P, lcm=L, pre=pres, undetected=und, N=N)

if __name__ == '__main__':
    amax = int(sys.argv[1])
    pairs = [(a, b) for a in range(1, amax + 1) for b in range(a, 7 * a + 2)]
    pairs = [ab for ab in pairs if predicted(*ab)[0] <= 2600]
    with Pool(100) as pool: res = pool.map(analyze, pairs, chunksize=1)
    json.dump(res, open('data/three_periods.json', 'w'))
    for kind in ('lin', 'quad'):
        r = [x for x in res if x['kind'] == kind]
        ok = [x for x in r if x['lcm'] == x['pred'] and not x['undetected']]
        print(f'{kind}: {len(ok)}/{len(r)} pairs with observed lcm of diagonal periods == predicted')
        for x in r:
            if x not in ok: print('   MISMATCH', x)
