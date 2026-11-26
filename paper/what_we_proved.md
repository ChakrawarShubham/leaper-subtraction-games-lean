# What is proved

Status: 23 November 2026. Every statement in sections 1–5 is checked by Lean 4.36.0 with Mathlib v4.36.0
(`bash scripts/verify_lean.sh`): no `sorry`, no custom axioms, no `native_decide`. Section 6 lists what is **not** proved.

Throughout, a *game* is played with one token on a grid of non-negative integer points. A move subtracts one of a fixed
set of vectors; the token must stay on the grid; a player who cannot move loses. `G` denotes the Sprague–Grundy value
(nim-value) of a position: the smallest non-negative integer that is not the value of any position reachable in one move.
`G = 0` exactly when the player to move loses.

---

## 1. Two-move games, every pair of moves, every dimension

**Game.** Positions `x ∈ ℕⁿ`. Moves: subtract `u` or subtract `v`, where `u, v ∈ ℕⁿ` are any two non-zero vectors.

**Theorem 1.** Let `k` be the largest integer with `k(u+v) ≤ x` (coordinatewise) and put `x₀ = x − k(u+v)`. Let `m_u`
(resp. `m_v`) be the largest number of times `u` (resp. `v`) can be subtracted from `x₀`. Then

- `G(x) = 0` if `m_u` and `m_v` are both even;
- `G(x) = 2` if one of them is odd and the other is even and positive;
- `G(x) = 1` otherwise.

The Sprague–Grundy function exists and is unique.

*Lean:* `TwoMove.twoMove_sg` (`n = 2`), `VecTwoMove.vecTwoMove_sg` (positions `ι → ℕ`, any finite `ι`),
`VecTwoMove.Φ_fin2` (the two agree for `n = 2`).

## 2. The leaper `u = (a,b)`, `v = (b,a)`, `1 ≤ a ≤ b`

**Theorem 2 (closed form).** Let `r = min(x,y) mod (a+b)` and `Y = r + |x − y|`. Then
`G(x,y) = min(⌊r/a⌋, ⌊Y/b⌋) mod 2` if `r < b`, and `G(x,y) = 1 + (min(⌊(r−a)/a⌋, ⌊(Y−b)/b⌋) mod 2)` if `r ≥ b`.
For `b ≤ 2a` this simplifies to `[r + min(d,c) ≥ b] + [r + min((d−c)⁺, c) ≥ a+b]` with `d = |x−y|`, `c = b−a`.

**Theorem 3 (band-width law).** Let `g` be the value function of the one-heap game "remove `a` or `b`" and
`D₀ = (b−a)·⌈b/a⌉`. If `|x − y| ≥ D₀` then `G(x,y) = g(min(x,y))`. For `a < b` this is sharp: there is a position with
`|x − y| = D₀ − 1` and `G(x,y) ≠ g(min(x,y))`.

*Lean:* `Leaper.leaper_sg_general`, `Leaper.leaper_sg_closed_form`, `Leaper.band_outside`, `Leaper.band_sharp`.

## 3. The three-move game for `a ≤ b ≤ 2a`

**Game `T(a,b)`.** Positions `(x,y) ∈ ℕ²`. Moves: subtract `u = (a,b)`, `v = (b,a)` or `u+v = (a+b, a+b)`.
The game is symmetric: `G(x,y) = G(y,x)`.

Let `w₁ = 2u+v = (2a+b, a+2b)`, `w₂ = u+2v`, `c = b−a`, and let `Lr(x,y)` be the number of true statements among

1. `u ≤ (x,y)` or `v ≤ (x,y)`;
2. `2u ≤ (x,y)` or `u+v ≤ (x,y)` or `2v ≤ (x,y)`;
3. `3u ≤ (x,y)` or `3v ≤ (x,y)`.

**Theorem 4.** For `1 ≤ a ≤ b ≤ 2a`:

- (corner values) if neither `w₁ ≤ (x,y)` nor `w₂ ≤ (x,y)`, then `G(x,y) = Lr(x,y)`;
- (translation) if `x ≤ y + 2c`, then `G((x,y) + w₁) = G(x,y)`; by symmetry the same holds for `w₂` when `y ≤ x + 2c`;
- (diagonal period) if `|x − y| ≤ 2c`, then `G(x + 3(a+b), y + 3(a+b)) = G(x,y)`;
- (formula above the diagonal) for `r < 2a+b`, `r ≤ Y + 2c`, `k ≥ 0`: `G(r + k(2a+b), Y + k(a+2b)) = Lr(r, Y)`, and this
  equals `⌊r/a⌋` when `Y ≥ 3b`.

The corner values and the translation together determine every value. Existence and uniqueness are included.

*Lean:* `ThreeMove.threeMove_main`, `value_small`, `translation`, `diag_period`, `upper_formula`, `far_value`.

## 4. The three-move game for every `a ≤ b`: structure and reduction

**Theorem 5 (positions matter only through lattice combinations).** If `x, x'` satisfy
`aI + bJ ≤ x ⇔ a′I + b′J ≤ x′` for all `I, J ≥ 0`, and likewise `y, y'`, then `G_{a,b}(x,y) = G_{a′,b′}(x′,y′)`.

**Theorem 6 (saturation).** If `y, y′ ≥ b·⌊x/a⌋` then `G(x,y) = G(x,y′)`.

**Theorem 7 (reduction to a finite window).** Let `1 ≤ a ≤ b`, and let `p, r` be integers with `p ≥ a+b` and
`r − p ≥ 2(b−a)`; put `q = p + r`. Consider

- (A) `G(x+p, y+r) = G(x,y)` for all `y ≥ x`;
- (B) `G(x+q, y+q) = G(x,y)` for all `p ≤ x ≤ y < x + (r−p)`.

If (A) holds whenever `x < a+b`, and whenever `a+b ≤ x < 2p+r+a+b` and `0 ≤ y−x < b−a`, and (B) holds whenever
`p ≤ x < 2p+b`, then (A) and (B) hold in full.

Together with Theorem 6, the hypotheses involve only finitely many positions, and Lean can check them on a table
(`certifiedD`).

*Lean:* `ThreeMove.class_transfer`, `sat`, `reduce`, `window`, `certifiedD`.

## 5. The three-move game solved for 60 individual games with `b > 2a`

**Theorem 8.** Let `m ∈ {2,3,4}`, `1 ≤ a ≤ 5` and `(2m−1)a ≤ b ≤ 2ma` (60 pairs `(a,b)`), and put
`p = 2ma+b`, `r = 2mb+a`. Then in `T(a,b)`:

- (A) `G(x+p, y+r) = G(x,y)` for all `y ≥ x`;
- (B) `G(x + (2m+1)(a+b), y + (2m+1)(a+b)) = G(x,y)` whenever `p ≤ x ≤ y < x + (2m−1)(b−a)`.

With the symmetry `G(x,y) = G(y,x)`, statement (A) reduces every position to one with `min(x,y) < p` or `|x−y| < (2m−1)(b−a)`,
(B) reduces the second kind to one period, and Theorem 6 makes the first kind eventually constant. So each of these games is
determined by a finite table.

*Lean:* `ThreeMove.three_a_b`, one theorem per game, in `lean/src/ThreeInst_a_b.lean`. Each is `certifiedD` applied to a
table that Lean's kernel checks. The pairs: `a=1`: `b=3..8`; `a=2`: `b=6..8, 10..12, 14..16`; `a=3`: `b=9..12, 15..18, 21..24`;
`a=4`: `b=12..16, 20..24, 28..32`; `a=5`: `b=15..20, 25..30, 35..40`.

## 5b. The remaining ranges `2ma < b < (2m+1)a`: reduction with a margin, and 12 solved games

**Theorem 7′ (reduction with a margin).** In Theorem 7, let `D, X₀ ≥ 0` and replace (A), (B) by

- (A_D) `G(x+p, y+r) = G(x,y)` for all `y ≥ x + D`;
- (B_D) `G(x+q, y+q) = G(x,y)` for all `X₀ ≤ x ≤ y < x + (r−p) + D`.

If (A_D) holds whenever `x < a+b`, and whenever `a+b ≤ x < X₀+q+a+b` and `D ≤ y−x < D+(b−a)`, and (B_D) holds whenever
`X₀ ≤ x < X₀+p+b`, then (A_D) and (B_D) hold in full. Theorem 7 is the case `D = 0`, `X₀ = p`.

**Theorem 9.** For the 12 pairs below, with `(p,r) = 2(b−ma)·u + a·v`, statements (A_D) and (B_D) hold in `T(a,b)`:

| `(a,b)` | `m` | `(p,r)` | `D` | `X₀` | `q = p+r` |
|---|---|---|---|---|---|
| (2,5) | 1 | (22,34) | 2 | 22 | 56 |
| (3,7) | 1 | (45,65) | 6 | 58 | 110 |
| (3,8) | 1 | (54,89) | 3 | 54 | 143 |
| (4,9) | 1 | (76,106) | 12 | 110 | 182 |
| (4,11) | 1 | (100,170) | 4 | 100 | 270 |
| (5,11) | 1 | (115,157) | 20 | 178 | 272 |
| (5,12) | 1 | (130,193) | 10 | 152 | 323 |
| (5,13) | 1 | (145,233) | 10 | 168 | 378 |
| (2,9) | 2 | (38,94) | 2 | 38 | 132 |
| (3,13) | 2 | (81,191) | 6 | 81 | 272 |
| (3,14) | 2 | (90,233) | 3 | 90 | 323 |
| (2,13) | 3 | (54,186) | 2 | 54 | 240 |

Each of these games is therefore determined by a finite table. `(2,5)` is the second game pictured in the 2024 paper.

*Lean:* `ThreeMove.reduceD`, `certifiedQ` (`lean/src/ThreeReduceD.lean`); `ThreeMove.threeQ_a_b` (`lean/src/ThreeQInst_a_b.lean`).

## 5c. Every game with `(2m−1)a ≤ b ≤ 2ma`, for each `m = 2, …, 10` (computer-assisted, **not** Lean-checked)

**Theorem 10.** Let `2 ≤ m ≤ 10`. For all `a ≥ 1` and `(2m−1)a ≤ b ≤ 2ma`, statements (A) and (B) of Theorem 8 hold, with
`(p,r) = (2ma+b, 2mb+a)`.

*Proof method.* With `α = b−(2m−1)a`, `β = 2ma−b`: the ratio interval `[2m−1, 2m]` is cut at `13/4, 10/3, 7/2, 11/3` for `m = 2` and
at `2m−1+1/3, 2m−1+1/2, 2m−1+2/3` for `m ≥ 3`; the end point `b = 2ma` is a piece of its own. For each piece a symbolic table
(breakpoints `iα+jβ`, one value per cell; `data/three_symbolic_m{m}.json`, made by `experiments/three_symbolic_gen.py`) is
verified, for **all** integers `α, β ≥ 0` in the piece, to satisfy every hypothesis of the Lean theorem `certifiedD` (mex rule
on the whole window, H1–H3). The verification is linear integer arithmetic, done with the SMT solver Z3
(`python scripts/check_symbolic.py m`; 3 s for `m = 2`, 143 s for `m = 10`). A corrupted table entry is rejected; for `m ≤ 6`,
170 instantiated games agree with direct computation. Trust base: Z3 and that script. A Lean version of this check has not
been written. Tables for `m ≥ 8` are not stored in the repository (14–30 MB each); regenerate them with the generator.

---

## 6. Not proved

Tested on large tables with no counterexample, and stated as conjectures in `conjectures.md`:

- **(A) and (B) of Theorem 8 for all `a, b`** in the linear regimes with `m ≥ 11`, and a single proof for all `m`. (`m ≤ 10` is
  Theorem 10, computer-assisted.)
- **The swap rule.** For `−(2m−1)(b−a) ≤ y−x < 0`, away from the walls, `G((x,y)+w)` with `w = (2ma+b, 2mb+a)` equals
  `G(x,y)` except that it is `3` when `(G(Q); G(Q−u), G(Q−v), G(Q−s))` is `(1;2,0,3)` or `(1;3,0,2)`, and `1` when it is
  `(3;0,1,2)` or `(3;0,2,1)`.
- **Twenty local patterns.** Only 20 of the 4096 possible depth-two neighbourhoods occur in the interior of the band.
- **Theorem 9 for all coprime `a, b`** with `2ma < b < (2m+1)a`, with `D = a((2m+1)a − b)` and `X₀ = p + q` (tested on 95 games,
  `a ≤ 12`, `m ≤ 4`). The formula `2(b−ma)·u + a·v` was found by exhaustive search over vectors and is not explained.

## 7. Relation to earlier work

- Larsson, Saha, Yokoo (2024) determine the positions with `G = 0` for all two-move games, and for `T(a,b)` with
  `b ≤ 2a` (their Proposition 47, proof written for `(a,b) = (1,2)`). Theorems 1 and 4 give the full values.
- Danai, Ellis, Thanatipanonda (2026), Lemma 3.2: `G(x+u+v) = G(x)` in two-move games. Theorem 1 uses it (re-proved in Lean).
- For `T(a,b)` with `b > 2a`, the 2024 paper shows pictures of `(1,5)` and `(2,5)` and proves nothing. We found no proved
  solution of any such game in the literature. `(1,5)` is covered by Theorem 8 and `(2,5)` by Theorem 9.
- Novelty has not been confirmed by a specialist. Search details: `novelty_report.md`.


## 5d. Added 2026-11-24 (evening): more ratio bands and 1,732 further single games

**Theorem 10, extended.** The symbolic Z3 certificates now cover `m = 2..12`: statements (A), (B) hold for every `a ≥ 1`
with `(2m−1)a ≤ b ≤ 2ma`, i.e. every near-range ratio up to 24 (`logs/symbolic.log`). Not in Lean.

**Proposition (computer-assisted, NOT Lean; `experiments/open_cases.py`, `logs/open_cases_*.log`,
`data/open_cases_*.json`).** The program computes the table on the window of the reduction theorem and checks every
hypothesis of the Lean theorem `certifiedQ` (H1–H3, saturation bounds, side conditions).
- (i) Linear ranges: (A), (B) hold for the 870 coprime pairs with `11 ≤ m ≤ 40, a ≤ 8` or `41 ≤ m ≤ 100, a ≤ 2`
  (ratios 21 to 200). 870/870.
- (ii) Quadratic ranges: (A_D), (B_D) hold with the UNIFORM parameters of conjecture T5, `D = a((2m+1)a − b)`,
  `X0 = p + q`, for the 862 coprime pairs with `m ≤ 10`, `2 ≤ a ≤ 25`, `q ≤ 30000`. 862/862. The 12 Lean games are among them.

Trust: Python + NumPy + a 92-line script, plus the Lean reduction theorem. This is weaker than the Lean certificates.

**Still not proved:** (A), (B) for all `a` when `m ≥ 13`; T5 for all coprime `a, b`; any statement uniform in `m`.
No game examined (more than 1,700 with `b > 2a`) violates its translation rule.

- 2026-11-24, later: Z3 certificates also verified for `m = 13` and `m = 14` (all `a`, ratios 25–26 and 27–28; `logs/symbolic.log`). The symbolic theorem now covers `m = 2..14`; the linear statement is open for `m ≥ 15`.


## 5e. Added 2026-11-24 (night): the games T(1,b) for ALL b  (first result uniform in m)

**Theorem (computer-assisted with Z3, NOT Lean).** For every `b ≥ 3`, statements (A) and (B) hold in `T(1,b)`, with
`m = ⌈b/2⌉`:
- `b` even: `(p, r) = (2b, b²+1)`, diagonal period `q = (b+1)²`, band width `W = (b−1)²`;
- `b` odd: `(p, r) = (2b+1, b²+b+1)`, `q = (b+1)(b+2)`, `W = b(b−1)`.
By class transfer the values of `T(k, kb)` are those of `T(1,b)` at `(⌊x/k⌋, ⌊y/k⌋)`, so every game with integer ratio
`b/a` is determined.

**How.** `b ≤ 8`: the Lean certificates `three_1_3 … three_1_8`. For even `b ≥ 8` and odd `b ≥ 9`: positions are written in
base-`b` digits `x = kx·b + jx`, `y = ky·b + jy`. A candidate `F` on the window of the reduction theorem is given by two
decision trees per parity (walls `x < p`: 21 / 23 leaves; band: 75 / 151 leaves; files `data/a1_{even,odd}_tree_*.json`),
by `F(x,y) = F(x−p, y−r)` above the band, and by symmetry below the diagonal. Tree tests are linear inequalities or
parities in the digits of `x`, `y` in base `b`, of `x` in base `b+1`, of `y−x` in base `b−1`, and in `b`. Moves and
translations act on the digits with at most one borrow/carry, so "F satisfies the mex rule on the window" and H1–H3 are
linear integer arithmetic with `b` free. `scripts/a1_uniform.py {even,odd} {conv,mex_walls,mex_rest,h1,h2,h3}`:
all `unsat` (no counterexample); logs `logs/a1_*_z3_*.log`.

**Checks of the check.** Conversions always solvable (`conv`: unsat). Candidate equals the true table on the whole window
for 16 values of `b` up to 67 (2.06·10⁸ squares, 0 differences; `logs/a1_*_numeric.log`). Changing one leaf gives a
counterexample (3/3; `logs/a1_even_corrupt.log`). Window bounds, side conditions and saturation bounds in digit form
agree with the theorem's formulas for all `b < 400` of each parity.

**Trust.** Z3, the 244-line script, the tree files, the hand-derived digit encodings of the window, plus the Lean
reduction theorem. Weaker than the Lean certificates. The trees were found by fitting (scikit-learn) on `b ≤ 27`; that
step is not trusted, only the Z3 verification of the result is.

**Still open.** Linear ranges with `a ≥ 2` and `m ≥ 15` (single games only); all quadratic ranges in general (single
games only). Whether the digit method extends to fixed `a ≥ 2` has not been tried.

## 5f. Added 2026-11-26: the games T(2, 4m−1) for ALL m  (digit method for a = 2)

**Theorem (computer-assisted with Z3, NOT Lean).** For every `m ≥ 2`, statements (A) and (B) hold in `T(2,b)`, `b = 4m−1`
(the odd `b` in linear ranges for `a = 2`): `(p, r) = (2b+1, (b²+b+4)/2)`, `q = (b+2)(b+3)/2`, `W = (b−1)(b−2)/2`.
By class transfer this also gives `T(2k, (4m−1)k)`. For `m ≤ 14` it was already contained in §5c; new for `m ≥ 15`.

**How.** `m = 2, 3`: Lean certificates `three_2_7`, `three_2_11`. `m ≥ 4`: as in §5e, with low digits split as `j = 2h + e`
and tree tests that may compare a high digit with a multiple of `m`. Trees: walls 52 leaves, band 264 leaves
(`data/fam_a2_near_tree_*.json`). `scripts/fam_uniform.py a2_near …`: `conv`, `h1`, `h2`, `h3` unsat
(`logs/fam_a2_near_z3_*.log`); mex rule on the walls: 32 of 32 cases unsat (`logs/fam_a2_near_walls_split.log`); mex rule
on band and above: 32 of 32 cases unsat (`logs/fam_a2_near_mex_split.log`, longest case about 90 minutes).

**Checks of the check.** Candidate equals the true table on the whole window for b = 15, 19, 31, 67, 75, 91
(1.09·10⁸ squares, 0 differences). Changing one leaf of the walls tree gives counterexamples (8 of the 32 cases sat;
`logs/fam_a2_near_corrupt/`). The same test on a band leaf: 1 case(s) sat, for instance b = 75, (x, y) = (3306, 5930).
Digit forms of the window bounds equal the directly computed bounds, and the side conditions hold, for m = 4..250
(`logs/fam_a2_near_forms_check.log`); for larger m this rests on the forms being the right polynomials, not on a check.

**Not done.** `a = 2`, `b = 4m+1` (quadratic ranges): no valid band candidate. `a = 3`: fits started 2026-11-26
(`scripts/run_fit_bg.sh`), candidates only.

## 5g. Added 2026-11-26 (evening): T(3, 6m−2) and T(3, 6m−1) for ALL m; hence all linear ranges with a ≤ 3

**Theorem (computer-assisted with Z3, NOT Lean).** For every `m ≥ 2` and `b ∈ {6m−2, 6m−1}`, statements (A), (B) hold in
`T(3,b)` with `(p, r) = (6m+b, 2mb+3)`, `q = p+r`, `W = (2m−1)(b−3)`.

**Corollary.** (A), (B) (transported by class transfer when gcd > 1) hold for every pair with `a ≤ 3` in a linear range,
every `m ≥ 2`: a = 1 is §5e; a = 2 is §5f or (b even) T(1, b/2); a = 3 is this theorem or (3 | b) T(1, b/3).

**How.** `m = 2, 3`: Lean certificates `ThreeInst_3_10, _11, _16, _17`. `m ≥ 4`: `scripts/fam_uniform.py a3_near1 | a3_near2`,
low digits split as `j = 3h + e`. Trees: 53 + 358 leaves (6m−2), 29 + 320 leaves (6m−1). `conv`, `h1`, `h2`, `h3` unsat;
mex rule on walls 32/32 unsat and on band+above 32/32 unsat for each family (`logs/fam_a3_near*_{walls,mex}_split.log`;
the last case of 6m−2 finished after about 12.5 hours).

**Checks of the check.** Candidate equals the true table on the whole window for b = 82, 94, 106 and 83, 95, 107
(2.1·10⁸ squares, 0 differences). Digit forms of window bounds and side conditions verified for m = 4..167
(`logs/fam_a3_near_forms_check.log`). Corruption tests (one leaf changed in memory, `scripts/run_corrupt_bg.sh`): all four a = 3 trees caught. Walls: 6 and 4 of 32 cases sat. Band: sat cases found for both families (e.g. b = 22, (337, 428); b = 29, (60, 166)); the band runs were stopped before all 32 cases finished because the machine was shut down. (The submitted paper v1 says only one of the four had finished.)

**Not done.** Far (quadratic-range) families for a = 2, 3; a ≥ 4; Lean port.
