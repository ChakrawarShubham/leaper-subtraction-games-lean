"""Sweep 1: 2D impartial-game families. For each parameter tuple compute the SG table,
detect double periodicity, and compare with the XOR (disjunctive-sum) baseline."""
import sys, json, itertools
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, 'experiments')
from sg_core import sg_2d, detect_2d_period, sg_subtraction

N = 160

def fam_moves(fam, S):
    if fam == 'wyth':      # subtract s in S from x, from y, or from both
        def mv(x, y):
            for s in S:
                if s <= x: yield (x - s, y)
                if s <= y: yield (x, y - s)
                if s <= x and s <= y: yield (x - s, y - s)
        return mv
    if fam == 'wyth_ind':  # also subtract independent s,t in S from both
        def mv(x, y):
            for s in S:
                if s <= x: yield (x - s, y)
                if s <= y: yield (x, y - s)
                for t in S:
                    if s <= x and t <= y: yield (x - s, y - t)
        return mv
    if fam == 'diag_only': # subtract s from both heaps only (plus single heap with s in S)? -> pure diagonal
        def mv(x, y):
            for s in S:
                if s <= x and s <= y: yield (x - s, y - s)
        return mv
    if fam == 'leap2':     # (a,b)-leaper toward the corner: (-a,-b),(-b,-a)
        a, b = S
        def mv(x, y):
            if x >= a and y >= b: yield (x - a, y - b)
            if x >= b and y >= a: yield (x - b, y - a)
        return mv
    if fam == 'leap4':     # Winning-Ways-style generalized knight
        a, b = S
        def mv(x, y):
            for dx, dy in ((-a, -b), (-b, -a), (-a, b), (b, -a)):
                u, v = x + dx, y + dy
                if 0 <= u and 0 <= v and u + v < x + y: yield (u, v)
        return mv
    raise ValueError(fam)

def run(task):
    fam, S = task
    G = sg_2d(fam_moves(fam, S), N)
    if fam in ('wyth', 'wyth_ind'):
        g = sg_subtraction(S, N)
        X = np.bitwise_xor.outer(np.array(g), np.array(g))
        xor_agree = float((G == X).mean())
    else:
        xor_agree = None
    per = None
    for start in (0, 10, 40):
        per = detect_2d_period(G, start=start, maxp=70)
        if per: break
    return dict(fam=fam, S=list(S), period=per, period_start=start if per else None,
                maxsg=int(G.max()), xor_agree=xor_agree)

tasks = []
for a, b in itertools.combinations(range(1, 9), 2):
    for fam in ('wyth', 'wyth_ind', 'leap2', 'leap4'):
        tasks.append((fam, (a, b)))
for k in range(1, 7):
    tasks.append(('wyth', tuple(range(1, k + 1))))
    tasks.append(('wyth_ind', tuple(range(1, k + 1))))
for a in range(1, 6):
    tasks.append(('wyth', (a,)))

if __name__ == '__main__':
    with Pool(200) as p:
        res = p.map(run, tasks)
    json.dump(res, open('data/sweep_2d.json', 'w'), indent=0)
    for r in res:
        print(r['fam'], r['S'], 'period', r['period'], 'from', r['period_start'], 'max', r['maxsg'], 'xor', None if r['xor_agree'] is None else round(r['xor_agree'], 3))
