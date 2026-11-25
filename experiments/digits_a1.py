"""Feasibility test for a proof uniform in m, for the games T(1,b), b >= 5.

Idea: write x = kx*b + jx and y = ky*b + jy (digits in base b).  If, on the window of the reduction theorem, the value
G(x,y) is one fixed piecewise function of (kx, jx, ky, jy, b) with linear pieces, then the hypotheses of the reduction
theorem become one statement of linear integer arithmetic valid for all b, which an SMT solver can check.
This script only TESTS that idea: it fits a decision tree on some values of b and scores it on other, larger b.
"""
import sys, numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast
from sklearn.tree import DecisionTreeClassifier

def window(b):
    m = (b + 1) // 2; p, r = 2 * m + b, 2 * m * b + 1; q = p + r
    Y1 = max(1 + b, max(b * (x + p) - r for x in range(1 + b)), max(b * x for x in range(1 + b)))
    X = 2 * p + q + 1 + b
    Y = max(Y1 + r + 1, p + q + (1 + b) + (b - 1) + r, 2 * p + b + (r - p) + q)
    return X, Y

def feats(b, pts=None, n=200000, rng=None):
    X, Y = window(b)
    G = sg_fast([(1, b), (b, 1), (b + 1, b + 1)], X, Y)
    if rng is None: rng = np.random.default_rng(b)
    xs = rng.integers(0, X, n); ys = rng.integers(0, Y, n)
    keep = ys >= xs; xs, ys = xs[keep], ys[keep]                       # upper half (the game is symmetric)
    kx, jx, ky, jy = xs // b, xs % b, ys // b, ys % b
    m = (b + 1) // 2; par = b % 2
    base = [kx, jx, ky, jy]
    F = {}
    names = ['kx', 'jx', 'ky', 'jy']
    for i, v in enumerate(base): F[names[i]] = v; F[names[i] + '%2'] = v % 2
    F['b-jx'] = b - jx; F['b-jy'] = b - jy; F['m-kx'] = m - kx; F['2m-ky'] = 2 * m - ky; F['bpar'] = np.full_like(xs, par)
    for i in range(4):
        for j in range(i + 1, 4):
            F[f'{names[i]}-{names[j]}'] = base[i] - base[j]; F[f'{names[i]}+{names[j]}'] = base[i] + base[j]
            F[f'({names[i]}+{names[j]})%2'] = (base[i] + base[j]) % 2
            F[f'{names[i]}+{names[j]}-b'] = base[i] + base[j] - b
    F['ky-kx*?'] = ky - 2 * kx; F['ky-jx-kx'] = ky - jx - kx; F['ky-jx+kx'] = ky - jx + kx; F['jy-jx-kx'] = jy - jx - kx
    F['d'] = ys - xs; F['d//b'] = (ys - xs) // b; F['d%b'] = (ys - xs) % b
    cols = list(F); A = np.stack([F[c] for c in cols], axis=1)
    return A, G[xs, ys], cols

if __name__ == '__main__':
    train = [int(t) for t in sys.argv[1].split(',')]; test = [int(t) for t in sys.argv[2].split(',')]
    As, vs = zip(*[feats(b)[:2] for b in train]); cols = feats(train[0])[2]
    A = np.concatenate(As); v = np.concatenate(vs)
    for depth in (8, 12, 16, 24, None):
        T = DecisionTreeClassifier(max_depth=depth, random_state=0).fit(A, v)
        out = [f'depth {depth}: leaves {T.get_n_leaves()}, train acc {T.score(A, v):.4f}']
        for b in test:
            At, vt, _ = feats(b); out.append(f'b={b}: {T.score(At, vt):.4f}')
        print(' | '.join(out), flush=True)
