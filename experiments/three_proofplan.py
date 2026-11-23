"""Brute-force check of the three arithmetic lemmas the induction proof needs (a<=b<=2a).
Lr(x,y) = [u or v fits] + [2u or s or 2v fits] + [3u or 3v fits]   (explicit thresholds; negative coords -> nothing fits)
(RM)  P in R (neither w1 nor w2 fits): mex{Lr(option) : legal options u,v,s} = Lr(P)
(C1)  Q>=0, q2-q1 >= -c, not Q>=s:  mex{A,B,C} = Lr(Q) where
        A = Lr(Q-u) if Q>=u else (Lr(Q-v) if Q>=v else Lr(Q+s)); B = Lr(Q-v) if Q>=v else Lr(Q+2u); C = Lr(Q+u)
      and the points used are in R.
(C2)  P>=w1, -c <= y-x < 0, y < 3p:  Lr(P-w1) = Lr(P-w2), both in R."""
import sys
from multiprocessing import Pool

def mk(a, b):
    p, c = a + b, b - a
    fits = lambda x, y, i, j: x >= i * a + j * b and y >= i * b + j * a
    def Lr(x, y):
        return (int(fits(x, y, 1, 0) or fits(x, y, 0, 1)) + int(fits(x, y, 2, 0) or fits(x, y, 1, 1) or fits(x, y, 0, 2))
                + int(fits(x, y, 3, 0) or fits(x, y, 0, 3)))
    inR = lambda x, y: x >= 0 and y >= 0 and not fits(x, y, 2, 1) and not fits(x, y, 1, 2)
    return p, c, fits, Lr, inR

def mex(vals):
    m = 0
    while m in vals: m += 1
    return m

def check(ab):
    a, b = ab
    p, c, fits, Lr, inR = mk(a, b)
    B = 5 * p + 3
    bad = {'RM': 0, 'C1': 0, 'C1R': 0, 'C2': 0, 'C2R': 0}
    n = {'RM': 0, 'C1': 0, 'C2': 0}
    for x in range(B):
        for y in range(B):
            if inR(x, y):
                n['RM'] += 1
                vals = {Lr(x - i * a - j * b, y - i * b - j * a) for (i, j) in ((1, 0), (0, 1), (1, 1)) if fits(x, y, i, j)}
                bad['RM'] += mex(vals) != Lr(x, y)
            if y - x >= -c and not fits(x, y, 1, 1):
                n['C1'] += 1
                q = (x, y); pts = []
                if fits(x, y, 1, 0): A = (x - a, y - b)
                elif fits(x, y, 0, 1): A = (x - b, y - a)
                else: A = (x + p, y + p)
                Bp = (x - b, y - a) if fits(x, y, 0, 1) else (x + 2 * a, y + 2 * b)
                C = (x + a, y + b)
                bad['C1R'] += not (inR(*A) and inR(*Bp) and inR(*C) and inR(x, y))
                bad['C1'] += mex({Lr(*A), Lr(*Bp), Lr(*C)}) != Lr(x, y)
            if fits(x, y, 2, 1) and -c <= y - x < 0 and y < 3 * p:
                n['C2'] += 1
                P1 = (x - 2 * a - b, y - a - 2 * b); P2 = (x - a - 2 * b, y - 2 * a - b)
                bad['C2R'] += not (inR(*P1) and inR(*P2))
                bad['C2'] += Lr(*P1) != Lr(*P2)
    return a, b, bad, n

if __name__ == '__main__':
    pairs = [(a, b) for a in range(1, 25) for b in range(a, 2 * a + 1)]
    with Pool(150) as pool: res = pool.map(check, pairs)
    tot = {k: sum(r[2][k] for r in res) for k in res[0][2]}
    cnt = {k: sum(r[3][k] for r in res) for k in res[0][3]}
    print(len(res), 'pairs (a<=24); instances checked:', cnt)
    print('violations:', tot)
    print('first failing:', [(r[0], r[1], r[2]) for r in res if any(r[2].values())][:5])
