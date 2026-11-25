"""Fourth test for T(1,b), b even: one exact tree per region (walls x < p, band d < W, above band), fitted on FULL
windows of small b and scored on FULL windows of larger b.  Usage: python experiments/digits_a1_v4.py walls|band|above"""
import sys, pickle, numpy as np
sys.path.insert(0, 'experiments')
from sklearn.tree import DecisionTreeClassifier
import digits_a1_v3 as V

def region(b, xs, ys, which):
    p = 2 * b; W = (b - 1) ** 2; d = ys - xs
    return {'walls': xs < p, 'band': (xs >= p) & (d < W), 'above': (xs >= p) & (d >= W)}[which]

def data(b, which, cap=None):
    A, v, cols, xs, ys = V.feats(b)
    z = region(b, xs, ys, which); A, v = A[z], v[z]
    if cap and len(v) > cap:
        idx = np.random.default_rng(b).choice(len(v), cap, replace=False); A, v = A[idx], v[idx]
    return A, v, cols

if __name__ == '__main__':
    which = sys.argv[1]
    train = [8, 10, 12, 14, 16, 18, 20, 22, 24, 26]; test = [30, 36, 44]
    D = [data(b, which, 450000) for b in train]; A = np.concatenate([t[0] for t in D]); v = np.concatenate([t[1] for t in D]); cols = D[0][2]
    print(f'{which}: train {train} ({len(v)} squares), features {len(cols)}', flush=True)
    T = DecisionTreeClassifier(random_state=0).fit(A, v)
    print(f'{which}: exact tree {T.get_n_leaves()} leaves, depth {T.get_depth()}, train accuracy {T.score(A, v):.6f}', flush=True)
    pickle.dump((T, cols), open(f'data/digits_a1_tree_{which}.pkl', 'wb'))
    for b in test:
        At, vt, _ = data(b, which); err = T.predict(At) != vt
        print(f'{which}: b={b}: {len(vt)} squares (whole region), wrong {int(err.sum())} ({err.mean():.5%})', flush=True)
    used = sorted({cols[i] for i in T.tree_.feature if i >= 0})
    print(f'{which}: {len(used)} features used: {used}', flush=True)
