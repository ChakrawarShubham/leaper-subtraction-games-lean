# Candidate conjectures and test results

Ranked by (novelty potential, depth, verifiability, demo value). Status as of the end of the session.

| ID | Statement | Evidence | Status |
|----|-----------|----------|--------|
| **C4** | **Nim-values of every two-move vector game `{u,v}`** (strip `u+v`; parity rule on `m_u, m_v`) | 2-D: 1,176 pairs (coords 0..6, zero coords, `u=v`), 5.76M positions; 3-D: 400 pairs, 1.64M positions; 0 mismatches | **Proved in Lean** for ℕ² (`TwoMove.twoMove_sg`) and for `ℕ^ι`, any finite `ι` (`VecTwoMove.vecTwoMove_sg`, 2026-11-23) |
| **C2-gen** | **General closed form** for the `(a,b)`-leaper, all `1 ≤ a ≤ b` (see below) | 0 mismatches over **1,755** pairs, **667,597,889** positions | **Proved in Lean** (`leaper_sg_general`) |
| **C3** | **Band-width law**: `G(x,y) = g_{a,b}(min(x,y))` whenever `|x−y| ≥ D₀ = (b−a)⌈b/a⌉`, and this is sharp | 1,725 / 1,725 pairs with `a < b` | **Proved in Lean** (`band_outside`, `band_sharp`) |
| **C1** | Two-threshold closed form for `a ≤ b ≤ 2a` | 0 mismatches over 495 pairs; **fails for all 1,260 pairs with `b > 2a`** (hypothesis is sharp) | **Proved in Lean** (`leaper_sg_closed_form`); also `F_eq_Fgen` |
| K4 | Diagonal periodicity `G(x+a+b, y+a+b) = G(x,y)` | 1,755 / 1,755 pairs | Proved in Lean (`per`), but **known**: Danai–Ellis–Thanatipanonda 2026, Lemma 3.2 |
| H1 | `W(S)` ("Wythoff-ized" subtraction: take `s ∈ S` from x, y or both) has a three-region block structure with period `p` of the 1-heap game | holds for 70/164 purely periodic `S`; for `|S|=2` exactly when `b < 3a` (or after reduction) | Parked: blocks have values up to 6 with irregular strips; parametric proof would be a very large case analysis |
| K5 | `W({1, odd})` equals the king game `W({1})` | 100% in tested windows | Not pursued (follows from 1-heap equality; low novelty) |

## Precise statements

Game: from `(x, y) ∈ ℕ²` move to `(x−a, y−b)` or `(x−b, y−a)`; coordinates stay `≥ 0`; normal play.
Notation: `p = a+b`, `c = b−a`, `m = min(x,y)`, `d = |x−y|`, `r = m mod p`, `Y = r + d`.

**C1 (`1 ≤ a ≤ b ≤ 2a`).**  `G(x,y) = [r + min(d, c) ≥ b] + [r + min((d−c)⁺, c) ≥ a+b]`.

**C2-gen (`1 ≤ a ≤ b`).**  With `K = min(⌊r/a⌋, ⌊Y/b⌋)`:
`G(x,y) = K mod 2` if `r < b`, and `G(x,y) = 1 + (min(⌊(r−a)/a⌋, ⌊(Y−b)/b⌋) mod 2)` if `r ≥ b`
(equivalently `2 − (K mod 2)` when `r ≥ b`).

**C3 (`1 ≤ a < b`).**  With `D₀ = (b−a)·⌈b/a⌉`: if `d ≥ D₀` then `G(x,y) = g(m)`, where `g` is the SG
function of the one-heap subtraction game `{a,b}`; and there is a position with `d = D₀ − 1` and
`G(x,y) ≠ g(m)` (namely `x = a⌈b/a⌉`, `y = x + D₀ − 1`).

## How the conjectures arose (not supplied in advance)
1. Sweep of 2-D families (`experiments/sweep_2d.py`): naive double-periodicity detector found little; printing tables showed
   *diagonal* structure.
2. Leaper `L(a,b)` tables: far from the diagonal `G = g(min)`; a thin band near the diagonal deviates
   (`experiments/leap_band.py`). Fitting the measured band width over 66 pairs gave `D₀ = (b−a)⌈b/a⌉`.
3. For `b ≤ 2a` the band rows were visibly two moving thresholds → C1 (`experiments/verify_leaper.py`).
4. While attempting `b > 2a`, the reduction to the strip `x < a+b` (via two-move periodicity) produced C2-gen,
   which was then tested (`experiments/verify_general.py`) before any proof attempt.

## Counterexample searches (all exhaustive DP, independent of Lean)
- `python discovery.py search 30` — 1,755 pairs, 667.6 M positions: C2-gen 0 mismatching pairs; C1 0/495 inside regime and
  1,260/1,260 failing outside; C3 1,725/1,725; K4 1,755/1,755.
- Boundary conditions covered: `a = b` (single move), `b = 2a`, `b = 2a+1` (C1 first fails), `a = 1` (largest band `b(b−1)`),
  positions on the walls (`x = 0` or `y = 0`) and on the diagonal.

**C4 (all two-move games, `u, v ∈ ℕ²∖{0}`).** Let `k` be maximal with `k(u+v) ≤ x`, `y = x − k(u+v)`, `m_w` = number of times
`w` can be subtracted from `y`. Then `G(x) = 0` if `m_u, m_v` are both even; `2` if one is odd and the other is even and positive;
`1` otherwise. (Origin: proposed in a side session while discussing the leaper proof. The key fact is that from `y` the two moves can never both be
used, so play is a choice between two forced chains. Independently re-checked here with `python discovery.py twomove`
before formalizing.)

## Addendum (2026-11-23): three-move game `T(a,b) = {(a,b),(b,a),(a+b,a+b)}`

| ID | Statement | Evidence | Status |
|----|-----------|----------|--------|
| **T1** | `a ≤ b ≤ 2a`: `G = Lr` where neither `w₁=2u+v` nor `w₂=u+2v` fits; `G(P+w₁)=G(P)` for `x ≤ y+2(b−a)`; diagonal period `3(a+b)` in the band `|x−y| ≤ 2(b−a)` | 230 pairs (`a ≤ 20`), 600² boards, 0 failures | **Proved in Lean** (`ThreeMove.threeMove_main`, `translation`, `value_small`, `diag_period`, `upper_formula`, `far_value`) |
| T2 | Linear regime `(2m−1)a ≤ b ≤ 2ma`, `m ≥ 2`: `G(P + 2m·u + v) = G(P)` for `y ≥ x` | 171/171 pairs (`a ≤ 9`, includes `m=1`) | Conjecture, tested only |
| T3 | Diagonal period law: `(2m+1)(a+b)` in linear regimes; `(a+b)(2b−(2m−1)a)/gcd(a,b)` for `2ma < b < (2m+1)a`; `3a` for `a=b` | quadratic 134/134; linear 279/294 by the detector, the 15 others being `a=b` and three detector artifacts re-checked on 20000² tables | Conjecture, tested only (proved only for `m=1` inside the band, via T1) |

## Addendum (2026-11-23, later): structure of the linear regimes `m ≥ 2` of the three-move game

Setting: `(2m−1)a ≤ b ≤ 2ma`, `m ≥ 2`, `c = b−a`, `w₁ = 2m·u+v = (2ma+b, 2mb+a)`, `q = (2m+1)(a+b)`, `W = (2m−1)c`.
Tested exhaustively on 1500×1500 tables for all 105 pairs with `m ∈ {2,3,4}`, `a ≤ 7` (`experiments/three_linear_structure.py`,
output in `data/three_linear_structure.txt`). **Status (evening update):** T2a and T2b are now Lean-proved for individual games (see `results.md`, certified instances) and reduced, for every `a ≤ b`, to a finite check (`ThreeMove.reduce`); they remain conjectures for general `a, b`. T2c and the local shift rule are tested only.

| ID | Statement | Evidence |
|----|-----------|----------|
| T2a | `G(P+w₁) = G(P)` for **every** `P` with `y ≥ x` (and it fails immediately below the diagonal) | 105/105 pairs, 92.8M positions |
| T2b | Band: `G(P+(q,q)) = G(P)` whenever `0 ≤ y−x < W` and `x ≥ 2ma+b` (the restriction on `x` is needed: 0/105 without it) | 105/105 pairs, 12.5M positions |
| T2c | Swap rule: for `−c ≤ y−x < 0`, either `G(Q+w₁) = G(Q)` or `{G(Q), G(Q+w₁)} = {1,3}` | 105/105 pairs, 2.86M positions, 1.15M actual swaps |

Remarks. (i) For `m = 1` the translation is valid down to `y−x ≥ −2c`, so the two mirror translations overlap and give the
diagonal period; for `m ≥ 2` they do not overlap, and the band `|y−x| < W` has its own diagonal period (T2b), which does not
follow from T2a. (ii) T2a + T2b + symmetry imply the period law T3 in linear regimes. (iii) T2c is exactly what makes T2a
consistent: at `P` with `0 ≤ y−x < c` the `u`-option of `P+w₁` is not the translate of the `u`-option of `P`, but the only
discrepancies seen are `3→1` when the options of `P` have values `{3,3,2}` and `1→3` when they are `{1,1,0}`, which leave the mex
unchanged. (iv) Outside a wedge around the diagonal bounded by lines in direction `w₁` and its mirror, `G(x,y) = g(min(x,y))`
with `g` the 1-D game `{a,b,a+b}` (`experiments/three_vs_1d.py`). (v) On the strip `x < 2ma+b`, `y ≥ x`, the value is the
Sprague–Grundy value of a king-step game (moves `(1,0),(0,1),(1,1)`) on the 3-row lattice staircase
`{(I,J) : aI+bJ ≤ x, bI+aJ ≤ y}`; no closed form has been extracted.

### Local shift rule below the diagonal (2026-11-23, tested; `experiments/three_subband_rule.py`, 16 pairs, `m = 2,3,4`)
Write the option pattern of `Q` as `(g; g_u, g_v, g_s) = (G(Q); G(Q−u), G(Q−v), G(Q−s))`. For `Q` with `−W ≤ y−x < 0`, away
from the walls, `G(Q+w₁)` is a function of the pattern alone:
`(1;2,0,3) → 3`, `(1;3,0,2) → 3`, `(3;0,1,2) → 1`, `(3;0,2,1) → 1`, and `G(Q+w₁) = G(Q)` for every other pattern.
For `−W−c ≤ y−x < −W` the shift changes nothing. No ambiguous pattern was observed. Only 8–10 option patterns occur in each
sub-band of width `c` (`experiments/three_tiles.py`). This refines T2c. Consequence used in the proof plan: at `P` with
`0 ≤ y−x < c`, the mex is unchanged because the patterns of `P` are `(0;3,3,2)` or `(2;1,1,0)` whenever its `u`-option changes.

### Only 20 local neighbourhoods (2026-11-23, tested on 12 games; `experiments/three_local_identity.py`)
In the interior of the band below the diagonal, the six values at `Q−2u, Q−u−v, Q−2v, Q−2u−v, Q−u−2v, Q−2u−2v` take only 20 of
the 4096 possible combinations. The local shift rule is consistent with the mex rule on all 20, and inconsistent on 375 of the
4096 that do not occur. A proof that only these 20 occur would give T2a–T2c for all `a, b` in the linear regimes.

### Five board shapes for `3a < b < 4a` (2026-11-23, tested; `experiments/three_types.py`, `data/three_types_m2.txt`)
**Proved (Lean, `ThreeMove.class_transfer`):** `G(x,y)` depends on `x` and `y` only through the sets
`{(I,J) : aI+bJ ≤ x}` and `{(I,J) : aI+bJ ≤ y}`; two games agree at positions that see the same sets.
**Observed:** on the whole window used by the certificates, the table of values (cells between consecutive breakpoints)
takes exactly **5** forms over all 166 coprime pairs with `5 ≤ a ≤ 23`, `3a < b < 4a`, one for each range of `b/a`:
`(3, 13/4)`, `(13/4, 10/3)`, `(10/3, 7/2)`, `(7/2, 11/3)`, `(11/3, 4)` (about 137 × 137 cells each). Within a range every
breakpoint is a fixed combination `iα + jβ` of `α = b−3a`, `β = 4a−b`.
**Conjecture T4:** this holds for all `a, b` in the regime, so the regime is described by five fixed symbolic tables.
**Proof route (not carried out):** a symbolic version of the certificate (cells with breakpoints `iα+jβ`, checked for all
`α, β` in the cone of each range) together with `reduce` would prove T2a and T2b for every `3a < b < 4a`. A cruder rigorous
route through `class_transfer` and Farey intervals is sound but needs several hundred large certificates, which is infeasible
with the present checker.

## Addendum (2026-11-23, night): quadratic regimes `2ma < b < (2m+1)a`

**T5 (tested; proved for 12 games).** Let `gcd(a,b) = 1`, `2ma < b < (2m+1)a`, `w = 2(b−ma)·u + a·v = (p, r)`, `q = p+r`,
`W = r−p`, `D = a((2m+1)a − b)`. Then `G(P+w) = G(P)` for all `P` with `y − x ≥ D`, and `G(P+(q,q)) = G(P)` for
`x ≥ p+q`, `0 ≤ y−x < W+D`.

- Found by exhaustive search over translation vectors (`experiments/three_quad_search.py`, 13 games): no vector is valid on the
  whole half-plane `y ≥ x`; the multiples of `w` are the only vectors valid from a small distance on.
- Tested: 95 coprime pairs, `a ≤ 12`, `m ≤ 4`, `q ≤ 3000`, tables of side `3q+2p` (`experiments/three_quad_rule.py`,
  `data/three_quad_rule_big.json`): 95/95. Minimal `D` equals `a((2m+1)a−b)` in 48 games, smaller otherwise; minimal band start
  is `p` in 61 games and at most `p + 0.35q`.
- At `b = 2ma` and `b = (2m+1)a` the vector is `a` times the linear-regime vector, so T2a and T5 together give one translation
  vector for every `b > 2a`. `q` equals the period conjectured earlier (T3, quadratic case), which T5 now implies.
- **Proved in Lean for 12 games** (`threeQ_a_b`, with the minimal `D` and band start of each game): (2,5) (3,7) (3,8) (4,9)
  (4,11) (5,11) (5,12) (5,13) (2,9) (3,13) (3,14) (2,13), via `ThreeMove.reduceD`.
- Open: a proof for all `a, b`; why the factor `a` and the margin `D` appear.

## Addendum (2026-11-23, late night): T2a, T2b and T4 for `m = 2` are now proved (computer-assisted)

`scripts/check_symbolic_m2.py` verifies with Z3, for all integers `α, β ≥ 0` in each of the five closed ratio ranges, that the
symbolic table satisfies all hypotheses of `ThreeMove.certifiedD`. Hence (A) and (B) hold for **every** `a ≥ 1`, `3a ≤ b ≤ 4a`,
and the window table has exactly the five forms of T4. Not Lean-checked (trust: Z3 + the script). No infeasibility query was
even needed: every combination of reachable cells satisfies the mex rule and H1–H3 on the table values alone.
Open: the same for `m ≥ 3` and for the quadratic regimes (symbolic tables not yet extracted); a Lean version of the check.

## Addendum (2026-11-23/24): T2a, T2b proved for every `a` and each `m = 2, …, 10` (computer-assisted)

`experiments/three_symbolic_gen.py m` extracts the symbolic tables (ratio pieces found automatically) and
`scripts/check_symbolic.py m` verifies them with Z3 for all parameters. Verified: `m = 2, …, 10`. Cut points:
`m = 2`: 13/4, 10/3, 7/2, 11/3; `m ≥ 3`: `2m−1 + 1/3, 1/2, 2/3`. The end point `b = 2ma` needs its own table for `m ≥ 4`
(the window top `6mb + a + 1` has a constant term). Cells per piece: about 135² (`m = 2`) to 1530 × 1545 (`m = 10`).
Open: `m ≥ 11`; one description uniform in `m` (the regular cut points suggest it exists); a Lean version.
The quadratic regimes cannot be treated this way: there `p, r` are quadratic in `a, b`, so the constraints are not linear.


## Addendum 2026-11-24 (evening): status of C-AB and T5

- Z3 symbolic certificates extended to `m = 11, 12` (all `a`, ratios 21–22 and 23–24): all hypotheses verified.
- `experiments/open_cases.py` (reduction-window check, NumPy, not Lean): 870/870 linear-range games with `11 ≤ m ≤ 100`
  satisfy (A), (B); 862/862 quadratic-range games (`m ≤ 10`, `a ≤ 25`, `q ≤ 30000`) satisfy (A_D), (B_D) with the uniform
  T5 parameters `D = a((2m+1)a − b)`, `X0 = p + q`. So T5 is now PROVED (computer-assisted) for 862 games, where it had been
  tested on 95; in general it remains a conjecture, as does the linear statement for `m ≥ 13`.

- 2026-11-24, later: Z3 certificates also verified for `m = 13` and `m = 14` (all `a`, ratios 25–26 and 27–28; `logs/symbolic.log`). The symbolic theorem now covers `m = 2..14`; the linear statement is open for `m ≥ 15`.

- 2026-11-24, night: **T(1,b) proved for ALL b ≥ 3** (computer-assisted, Z3; `scripts/a1_uniform.py`, `paper/what_we_proved.md` §5e). First statement uniform in `m`. Conjecture C-AB is thereby settled for `a = 1`; it stays open for `a ≥ 2`, `m ≥ 15`.
- 2026-11-26: **T(2,4m−1) proved for ALL m ≥ 2** (computer-assisted, Z3; `scripts/fam_uniform.py a2_near`, `paper/what_we_proved.md` §5f). Paper Theorem `t:a2`. The far family b = 4m+1 remains open (no band candidate).
- 2026-11-26, evening: **T(3,6m−2), T(3,6m−1) proved for ALL m ≥ 2** (Z3; `fam_uniform.py a3_near1/2`; `what_we_proved.md` §5g). Corollary: every linear range with a ≤ 3, all m. Paper Theorem `t:a3`, Corollary `c:a3`.
