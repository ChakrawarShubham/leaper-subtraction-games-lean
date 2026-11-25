"""Second feasibility test for a proof uniform in m for T(1,b): full windows (no sampling), coordinates adapted to the game.

For even b = 2m the translation is (p, r) = (2b, b^2+1), the band has width (b-1)^2 and diagonal period (b+1)^2, and the
difference d = y - x changes by multiples of b-1 under the moves.  Features: digits of x, y in bases b and b+1, digits of
d in base b-1, their parities and pairwise sums and differences.  Fit an exact tree on small b, score on larger b.
Usage: python experiments/digits_a1_v2.py even|odd
"""
import sys, numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast
from sklearn.tree import DecisionTreeClassifier
from digits_a1 import window

def feats(b):
    X, Y = window(b); G = sg_fast([(1, b), (b, 1), (b + 1, b + 1)], X, Y)
    xs, ys = np.meshgrid(np.arange(X), np.arange(Y), indexing='ij'); k = ys >= xs; xs, ys = xs[k], ys[k]
    d = ys - xs
    B = {'kxp': xs // (b + 1), 'jxp': xs % (b + 1), 'kd': d // (b - 1), 'jd': d % (b - 1), 'kyp': ys // (b + 1), 'jyp': ys % (b + 1),
         'kx': xs // b, 'jx': xs % b, 'ky': ys // b, 'jy': ys % b}
    F = dict(B); names = list(B)
    for n in names: F[n + '%2'] = B[n] % 2
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            F[names[i] + '-' + names[j]] = B[names[i]] - B[names[j]]; F[names[i] + '+' + names[j]] = B[names[i]] + B[names[j]]
    for n in names: F['b-' + n] = b - B[n]
    for i in range(len(names)):
        for j in range(i + 1, len(names)): F[names[i] + '+' + names[j] + '-b'] = B[names[i]] + B[names[j]] - b
    cols = list(F)
    return np.stack([F[c] for c in cols], 1).astype(np.int32), G[xs, ys], cols, xs, ys

if __name__ == '__main__':
    par = 0 if sys.argv[1] == 'even' else 1
    train = [b for b in range(8, 27) if b % 2 == par]; test = [b for b in (30, 31, 36, 37, 44, 45) if b % 2 == par]
    D = [feats(b) for b in train]; A = np.concatenate([t[0] for t in D]); v = np.concatenate([t[1] for t in D]); cols = D[0][2]
    print(f'{sys.argv[1]} b: train {train} ({len(v)} squares), features {len(cols)}', flush=True)
    T = DecisionTreeClassifier(random_state=0).fit(A, v)
    print(f'exact tree: {T.get_n_leaves()} leaves, depth {T.get_depth()}, train accuracy {T.score(A, v):.6f}', flush=True)
    for b in test:
        At, vt, _, xs, ys = feats(b); err = T.predict(At) != vt
        m = (b + 1) // 2; p, r = 2 * m + b, 2 * m * b + 1; d = ys - xs
        reg = {'walls': xs < p, 'band': (xs >= p) & (d < r - p), 'above': (xs >= p) & (d >= r - p)}
        print(f'b={b}: {len(vt)} squares, wrong {int(err.sum())} ({err.mean():.5%}) | ' +
              ', '.join(f'{k} {int(err[z].sum())}/{int(z.sum())}' for k, z in reg.items()), flush=True)
    imp = sorted(zip(T.feature_importances_, cols), reverse=True)[:15]
    print('top features:', [(c, round(float(i), 3)) for i, c in imp], flush=True)
