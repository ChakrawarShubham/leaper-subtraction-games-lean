"""Third feasibility test for T(1,b), b even: richer linear features (triples, shifts by m and 2b), full windows."""
import sys, itertools, numpy as np
sys.path.insert(0, 'experiments')
from three_fast import sg_fast
from sklearn.tree import DecisionTreeClassifier
from digits_a1 import window

NAMES = ['kxp', 'jxp', 'kd', 'jd', 'kx', 'jx', 'ky', 'jy']
def feats(b, sub=None):
    X, Y = window(b); G = sg_fast([(1, b), (b, 1), (b + 1, b + 1)], X, Y)
    xs, ys = np.meshgrid(np.arange(X), np.arange(Y), indexing='ij'); k = ys >= xs; xs, ys = xs[k], ys[k]
    if sub and len(xs) > sub:
        idx = np.random.default_rng(b).choice(len(xs), sub, replace=False); xs, ys = xs[idx], ys[idx]
    d = ys - xs; m = b // 2
    B = {'kxp': xs // (b + 1), 'jxp': xs % (b + 1), 'kd': d // (b - 1), 'jd': d % (b - 1),
         'kx': xs // b, 'jx': xs % b, 'ky': ys // b, 'jy': ys % b}
    F = {}
    for n in NAMES:
        F[n] = B[n]; F[n + '%2'] = B[n] % 2; F[n + '-m'] = B[n] - m; F[n + '-b'] = B[n] - b; F[n + '-2b'] = B[n] - 2 * b
    for i, j in itertools.combinations(range(8), 2):
        u, w = B[NAMES[i]], B[NAMES[j]]
        for s, t in ((u - w, f'{NAMES[i]}-{NAMES[j]}'), (u + w, f'{NAMES[i]}+{NAMES[j]}')):
            F[t] = s; F[t + '-m'] = s - m; F[t + '-b'] = s - b; F[t + '+m'] = s + m; F[t + '+b'] = s + b; F[t + '-2b'] = s - 2 * b
        F[f'({NAMES[i]}+{NAMES[j]})%2'] = (u + w) % 2
    for i, j, l in itertools.combinations(range(8), 3):
        u, w, z = B[NAMES[i]], B[NAMES[j]], B[NAMES[l]]
        for su, sw in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            s = z + su * u + sw * w; t = f'{NAMES[l]}{"+" if su>0 else "-"}{NAMES[i]}{"+" if sw>0 else "-"}{NAMES[j]}'
            F[t] = s; F[t + '-b'] = s - b; F[t + '+b'] = s + b
    cols = list(F)
    return np.stack([F[c] for c in cols], 1).astype(np.int16), G[xs, ys], cols, xs, ys

if __name__ == '__main__':
    train = [8, 10, 12, 14, 16, 18, 20, 22, 24]; test = [30, 36, 44]
    D = [feats(b, 400000) for b in train]; A = np.concatenate([t[0] for t in D]); v = np.concatenate([t[1] for t in D]); cols = D[0][2]
    print(f'train {train} ({len(v)} squares), features {len(cols)}', flush=True)
    T = DecisionTreeClassifier(random_state=0).fit(A, v)
    print(f'exact tree: {T.get_n_leaves()} leaves, depth {T.get_depth()}, train accuracy {T.score(A, v):.6f}', flush=True)
    for b in test:
        At, vt, _, xs, ys = feats(b, 1500000); err = T.predict(At) != vt
        m = b // 2; p, r = 2 * m + b, 2 * m * b + 1; d = ys - xs
        reg = {'walls': xs < p, 'band': (xs >= p) & (d < r - p), 'above': (xs >= p) & (d >= r - p)}
        print(f'b={b}: {len(vt)} squares, wrong {int(err.sum())} ({err.mean():.5%}) | ' +
              ', '.join(f'{k} {int(err[z].sum())}/{int(z.sum())}' for k, z in reg.items()), flush=True)
    imp = sorted(zip(T.feature_importances_, cols), reverse=True)[:14]
    print('top features:', [(c, round(float(i), 3)) for i, c in imp], flush=True)
