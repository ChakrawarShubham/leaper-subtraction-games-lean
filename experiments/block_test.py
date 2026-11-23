"""Test the 'three-region block structure' hypothesis for W(S) (subtract s in S from x, y or both)."""
import sys, itertools, json
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from sg_core import sg_2d, sg_subtraction, exact_period
from sweep_2d import fam_moves

def block_ok(G, p, off=0):
    N = G.shape[0]
    nb = (N - off) // p
    blocks = {}
    for X in range(nb):
        for Y in range(nb):
            reg = (X > Y) - (X < Y)
            B = G[off + X*p: off + (X+1)*p, off + Y*p: off + (Y+1)*p]
            if reg in blocks:
                if not np.array_equal(blocks[reg], B): return False
            else:
                blocks[reg] = B.copy()
    return True

def run(S):
    g = sg_subtraction(S, 400)
    pre, p = exact_period(S, g)
    N = max(8 * p, 60)
    if N > 260: return dict(S=S, pre=pre, p=p, skipped=True)
    G = sg_2d(fam_moves('wyth', S), N)
    return dict(S=S, pre=pre, p=p, block=block_ok(G, p), block2p=block_ok(G, 2*p), maxsg=int(G.max()))

sets = [S for k in (1, 2, 3) for S in itertools.combinations(range(1, 11), k)]
if __name__ == '__main__':
    with Pool(220) as pool:
        res = pool.map(run, sets)
    json.dump(res, open('data/block_test.json', 'w'))
    done = [r for r in res if not r.get('skipped')]
    pure = [r for r in done if r['pre'] == 0]
    print('tested', len(done), 'pure-periodic', len(pure))
    print('block holds (pure):', sum(r['block'] for r in pure), '/', len(pure))
    print('block holds (preperiodic):', sum(r['block'] for r in done if r['pre'] > 0), '/', len(done) - len(pure))
    print('holds examples:', [tuple(r['S']) for r in pure if r['block']][:60])
    print('fails examples:', [(tuple(r['S']), r['p']) for r in pure if not r['block']][:40])
