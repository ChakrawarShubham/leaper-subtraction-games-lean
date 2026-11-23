"""Counterexample search for the leaper closed form (C1) and band-width law (C2).
C1: for 1<=a<=b<=2a: G(x,y) = [r+min(d,c) >= b] + [r+min(max(d-c,0),c) >= a+b]
    with p=a+b, c=b-a, m=min(x,y), d=|x-y|, r=m mod p.
C2: for 1<=a<b: smallest D0 with G(x,y)=g_{a,b}(min(x,y)) for all |x-y|>=D0 is (b-a)*ceil(b/a)."""
import sys, json, math
from multiprocessing import Pool
import numpy as np

def leaper_sg(a, b, N):
    G = np.zeros((N, N), dtype=np.int8)
    for s in range(2 * N - 1):            # process by anti-diagonal x+y=s (options have smaller sum)
        for x in range(max(0, s - N + 1), min(s, N - 1) + 1):
            y = s - x
            o = set()
            if x >= a and y >= b: o.add(G[x - a, y - b])
            if x >= b and y >= a: o.add(G[x - b, y - a])
            m = 0
            while m in o: m += 1
            G[x, y] = m
    return G

def formula(a, b, N):
    p, c = a + b, b - a
    x = np.arange(N)[:, None]; y = np.arange(N)[None, :]
    m = np.minimum(x, y); d = np.abs(x - y); r = m % p
    return ((r + np.minimum(d, c) >= b).astype(np.int8) +
            (r + np.minimum(np.maximum(d - c, 0), c) >= p).astype(np.int8))

def g1(a, b, n):
    g = [0] * n
    for i in range(n):
        o = {g[i - s] for s in (a, b) if s <= i}
        m = 0
        while m in o: m += 1
        g[i] = m
    return g

def check(ab):
    a, b = ab
    p, c = a + b, b - a
    D0pred = c * math.ceil(b / a)
    N = max(6 * p, 2 * D0pred + 3 * p) + 10
    G = leaper_sg(a, b, N)
    out = dict(a=a, b=b, N=N)
    F = formula(a, b, N)
    bad = np.argwhere(G != F)
    out['C1_regime'] = b <= 2 * a
    out['C1_mismatches'] = int(len(bad))
    out['C1_first_bad'] = [int(v) for v in bad[0]] if len(bad) else None
    g = np.array(g1(a, b, N))
    x = np.arange(N)[:, None]; y = np.arange(N)[None, :]
    agree = (G == g[np.minimum(x, y)])
    d = np.abs(x - y)
    # D0 = 1 + max d with a disagreement (restricted to region where min(x,y) < N - D-range is fully observed)
    dis = d[~agree]
    D0 = int(dis.max()) + 1 if dis.size else 0
    out['D0'] = D0; out['D0pred'] = D0pred; out['C2_ok'] = (D0 == D0pred)
    return out

if __name__ == '__main__':
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    pairs = [(a, b) for a in range(1, amax + 1) for b in range(a, 3 * a + 8) if a < b or b == a]
    pairs = [(a, b) for (a, b) in pairs if b > a] + [(a, a) for a in range(1, amax + 1)]
    with Pool(230) as pool:
        res = pool.map(check, pairs, chunksize=1)
    json.dump(res, open('data/verify_leaper.json', 'w'))
    reg = [r for r in res if r['C1_regime']]
    non = [r for r in res if not r['C1_regime']]
    print(f'pairs tested: {len(res)}   (a up to {amax}, b up to 3a+7)')
    print(f'C1 regime a<=b<=2a: {len(reg)} pairs, total cells {sum(r["N"]**2 for r in reg):,}, mismatching pairs: {sum(r["C1_mismatches"]>0 for r in reg)}')
    print(f'C1 outside regime (b>2a): {len(non)} pairs, pairs where formula FAILS: {sum(r["C1_mismatches"]>0 for r in non)}')
    print('   sample failures outside regime:', [(r['a'], r['b'], r['C1_first_bad']) for r in non if r['C1_mismatches']][:6])
    c2 = [r for r in res if r['b'] > r['a']]
    print(f'C2 band-width law: {sum(r["C2_ok"] for r in c2)}/{len(c2)} pairs match D0=(b-a)ceil(b/a)')
    print('   C2 failures:', [(r['a'], r['b'], r['D0'], r['D0pred']) for r in c2 if not r['C2_ok']][:10])
