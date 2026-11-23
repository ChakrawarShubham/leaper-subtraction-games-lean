#!/usr/bin/env python3
"""Reproducible computational exploration for the two-move (a,b)-leaper game.

Game: a token on (x, y) in N^2 moves to (x-a, y-b) or (x-b, y-a) (coordinates stay >= 0);
the player who cannot move loses.  G(x, y) = Sprague-Grundy value.

Subcommands
  show A B [N]      print the SG table for (a,b) with the diagonal band highlighted
  search [AMAX]     counterexample search for the closed forms and the band-width law
  sweep             the original discovery sweep that produced the conjectures
  twomove           check the general formula for EVERY two-move vector game {u, v} (2-D and 3-D)
  all               search + sweep + twomove (default)

Everything here is independent of the Lean development: the SG values are computed by
brute-force dynamic programming and compared with the closed forms.
"""
import math
import sys
from multiprocessing import Pool, cpu_count

import numpy as np


# ---------------------------------------------------------------------------- brute force
def leaper_sg(a, b, N):
    """Exact SG table on [0,N)^2 (options have smaller x+y, so sweep anti-diagonals)."""
    G = np.zeros((N, N), dtype=np.int8)
    for s in range(2 * N - 1):
        for x in range(max(0, s - N + 1), min(s, N - 1) + 1):
            y = s - x
            opts = set()
            if x >= a and y >= b:
                opts.add(G[x - a, y - b])
            if x >= b and y >= a:
                opts.add(G[x - b, y - a])
            m = 0
            while m in opts:
                m += 1
            G[x, y] = m
    return G


def one_heap_sg(a, b, N):
    """SG sequence of the one-heap subtraction game {a, b}."""
    g = [0] * N
    for n in range(N):
        opts = {g[n - s] for s in (a, b) if s <= n}
        m = 0
        while m in opts:
            m += 1
        g[n] = m
    return np.array(g, dtype=np.int8)


# ---------------------------------------------------------------------------- closed forms
def _grid(N):
    x = np.arange(N)[:, None]
    y = np.arange(N)[None, :]
    lo, hi = np.minimum(x, y), np.maximum(x, y)
    return lo, hi - lo


def closed_form_two_threshold(a, b, N):
    """Theorem 1 (a <= b <= 2a): G = [r+min(d,c) >= b] + [r+min((d-c)^+, c) >= a+b]."""
    p, c = a + b, b - a
    m, d = _grid(N)
    r = m % p
    return ((r + np.minimum(d, c) >= b).astype(np.int8)
            + (r + np.minimum(np.maximum(d - c, 0), c) >= p).astype(np.int8))


def closed_form_general(a, b, N):
    """Theorem 2 (all 1 <= a <= b): r = min mod p, Y = r + |x-y|, m = min(r//a, Y//b);
    G = m mod 2 if r < b, else 1 + (min((r-a)//a, (Y-b)//b) mod 2)."""
    p = a + b
    lo, d = _grid(N)
    r = lo % p
    Y = r + d
    low = np.minimum(r // a, Y // b) % 2
    high = 1 + np.minimum(np.maximum(r - a, 0) // a, np.maximum(Y - b, 0) // b) % 2
    return np.where(r < b, low, high).astype(np.int8)


def band_width(a, b):
    """Theorem 3: D0 = (b-a) * ceil(b/a)."""
    return (b - a) * math.ceil(b / a)


# ---------------------------------------------------------------------------- checks
def check_pair(ab):
    a, b = ab
    p = a + b
    D0 = band_width(a, b)
    N = max(6 * p, 2 * D0 + 3 * p) + 10
    G = leaper_sg(a, b, N)
    out = {"a": a, "b": b, "cells": N * N}
    out["general_mismatch"] = int((G != closed_form_general(a, b, N)).sum())
    out["two_threshold_mismatch"] = int((G != closed_form_two_threshold(a, b, N)).sum())
    out["diag_periodic"] = bool((G[p:, p:] == G[:-p, :-p]).all())
    if a < b:
        g = one_heap_sg(a, b, N)
        lo, d = _grid(N)
        disagree = G != g[lo]
        out["D0_observed"] = int(d[disagree].max()) + 1 if disagree.any() else 0
        out["D0_predicted"] = D0
    return out


def search(amax=30):
    pairs = [(a, b) for a in range(1, amax + 1) for b in range(a, 4 * a + 12)]
    with Pool(min(len(pairs), max(1, cpu_count() - 4))) as pool:
        res = pool.map(check_pair, pairs, chunksize=1)
    cells = sum(r["cells"] for r in res)
    reg = [r for r in res if r["b"] <= 2 * r["a"]]
    non = [r for r in res if r["b"] > 2 * r["a"]]
    band = [r for r in res if r["a"] < r["b"]]
    print(f"[search] {len(res)} parameter pairs (1<=a<={amax}, a<=b<=4a+11), {cells:,} positions")
    print(f"  Theorem 2 (general closed form): mismatching pairs = "
          f"{sum(r['general_mismatch'] > 0 for r in res)} / {len(res)}")
    print(f"  Theorem 1 (two thresholds) inside a<=b<=2a: mismatching pairs = "
          f"{sum(r['two_threshold_mismatch'] > 0 for r in reg)} / {len(reg)}")
    print(f"  Theorem 1 outside its regime (b>2a): pairs where it FAILS = "
          f"{sum(r['two_threshold_mismatch'] > 0 for r in non)} / {len(non)}  (hypothesis is sharp)")
    print(f"  Band-width law D0=(b-a)ceil(b/a): matches = "
          f"{sum(r['D0_observed'] == r['D0_predicted'] for r in band)} / {len(band)}")
    print(f"  Diagonal periodicity G(x+p,y+p)=G(x,y) (known, DET 2026 Lemma 3.2): holds in "
          f"{sum(r['diag_periodic'] for r in res)} / {len(res)}")
    return res


def sweep():
    """Re-run the step of the original exploration that produced the conjectures:
    for each (a,b) find the smallest D0 with G(x,y)=g(min(x,y)) whenever |x-y|>=D0."""
    print("[sweep] observed band width D0 vs (b-a)*ceil(b/a) for a<b<=12:")
    rows = []
    for a in range(1, 13):
        for b in range(a + 1, 13):
            r = check_pair((a, b))
            rows.append(f"({a},{b}):{r['D0_observed']}{'' if r['D0_observed'] == r['D0_predicted'] else '!'}")
    for i in range(0, len(rows), 11):
        print("  " + "  ".join(rows[i:i + 11]))


def show(a, b, N=None):
    p, D0 = a + b, band_width(a, b)
    N = N or min(3 * p + 2, 40)
    G = leaper_sg(a, b, N)
    g = one_heap_sg(a, b, N)
    use_color = sys.stdout.isatty()
    print(f"(a,b)=({a},{b})  p=a+b={p}  band width D0=(b-a)ceil(b/a)={D0}")
    print("rows x, columns y.  [value] = inside the band where G(x,y) != g(min(x,y))")
    print("     " + "".join(f"{y % 10}" for y in range(N)))
    for x in range(N):
        line = []
        for y in range(N):
            v = str(G[x, y])
            if G[x, y] != g[min(x, y)]:
                v = f"\033[41m{v}\033[0m" if use_color else v.replace("0", "o").replace("1", "i").replace("2", "z")
            line.append(v)
        print(f"{x:4d} " + "".join(line))
    if not use_color:
        print("(no tty: band cells shown as o/i/z instead of 0/1/2)")


# ---------------------------------------------------------------------------- all two-move games
def _reps(w, z):
    return min(z[i] // w[i] for i in range(len(w)) if w[i] > 0)


def twomove_formula(u, v, x):
    """Theorem 4: strip k = reps(u+v, x) copies of u+v; m_w = reps(w, rest).
    G = 0 if m_u, m_v both even; 2 if one is odd and the other even and positive; else 1."""
    s = tuple(p + q for p, q in zip(u, v))
    k = _reps(s, x)
    y = tuple(xi - k * si for xi, si in zip(x, s))
    mu, mv = _reps(u, y), _reps(v, y)
    if mu % 2 == 0 and mv % 2 == 0:
        return 0
    return 2 if (mu > 0 and mu % 2 == 0) or (mv > 0 and mv % 2 == 0) else 1


def _twomove_check(task):
    import itertools
    u, v, shape = task
    G = np.zeros(shape, dtype=np.int8)
    bad = 0
    for x in sorted(itertools.product(*[range(n) for n in shape]), key=sum):
        vals = {G[tuple(xi - wi for xi, wi in zip(x, w))] for w in (u, v) if all(xi >= wi for xi, wi in zip(x, w))}
        m = 0
        while m in vals:
            m += 1
        G[x] = m
        bad += int(m != twomove_formula(u, v, x))
    return len(shape), int(np.prod(shape)), bad


def twomove():
    import itertools, random
    vecs2 = [w for w in itertools.product(range(7), repeat=2) if any(w)]
    tasks = [(u, v, (70, 70)) for u in vecs2 for v in vecs2 if u <= v]
    rng = random.Random(1)
    vecs3 = [w for w in itertools.product(range(4), repeat=3) if any(w)]
    tasks += [(rng.choice(vecs3), rng.choice(vecs3), (16, 16, 16)) for _ in range(400)]
    with Pool(max(1, cpu_count() - 4)) as pool:
        res = pool.map(_twomove_check, tasks, chunksize=4)
    for dim in (2, 3):
        r = [t for t in res if t[0] == dim]
        print(f"[twomove] {dim}-D: {len(r)} move pairs, {sum(t[1] for t in r):,} positions, "
              f"pairs with a mismatch: {sum(t[2] > 0 for t in r)}")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "all"
    if cmd == "show":
        show(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else None)
    elif cmd == "search":
        search(int(sys.argv[2]) if len(sys.argv) > 2 else 30)
    elif cmd == "sweep":
        sweep()
    elif cmd == "twomove":
        twomove()
    else:
        search(30)
        sweep()
        twomove()
