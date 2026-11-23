"""Check the general closed form for the (a,b)-leaper, all 1<=a<=b:
   x<=y, p=a+b, r=x mod p, Y=r+(y-x), m=min(r//a, Y//b):  G = m%2 if r<b else 2-(m%2)."""
import sys
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from verify_leaper import leaper_sg, formula as formula_b2a

def general(a, b, N):
    p = a + b
    x = np.arange(N)[:, None]; y = np.arange(N)[None, :]
    lo, hi = np.minimum(x, y), np.maximum(x, y)
    r = lo % p; Y = r + (hi - lo)
    m = np.minimum(r // a, Y // b)
    return np.where(r < b, m % 2, 2 - (m % 2)).astype(np.int8)

def check(ab):
    a, b = ab
    p = a + b
    N = max(6 * p, 2 * (b - a) * -(-b // a) + 3 * p) + 10
    G = leaper_sg(a, b, N)
    bad = int((G != general(a, b, N)).sum())
    agree_b2a = None
    if b <= 2 * a:
        agree_b2a = bool((formula_b2a(a, b, N) == general(a, b, N)).all())
    return a, b, N, bad, agree_b2a

if __name__ == '__main__':
    pairs = [(a, b) for a in range(1, 31) for b in range(a, 4 * a + 12)]
    with Pool(230) as pool:
        res = pool.map(check, pairs, chunksize=1)
    tot = sum(N * N for _, _, N, _, _ in res)
    print(f'pairs: {len(res)} (1<=a<=30, a<=b<=4a+11), positions checked: {tot:,}')
    print('pairs with any mismatch:', [(a, b) for a, b, _, bad, _ in res if bad][:20])
    print('b<=2a pairs where general == two-threshold formula:',
          sum(1 for *_, g in res if g), '/', sum(1 for *_, g in res if g is not None))
