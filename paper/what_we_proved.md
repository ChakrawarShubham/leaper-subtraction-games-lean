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
