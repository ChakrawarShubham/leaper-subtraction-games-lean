# Results

## Success criteria (from the brief)

| # | Criterion | Met? | Evidence |
|---|-----------|------|----------|
| 1 | Emerged from computational exploration | Yes | 2-D family sweeps → leaper band pattern → fitted formulas → strip reduction → general two-move form; `research_log.md` |
| 2 | Not supplied as a known answer | Yes | The brief named only broad areas; ruleset and formulas found by the sweeps |
| 3 | Survived counterexample testing | Yes | Leaper: 667,597,889 positions / 1,755 pairs. All two-move games: 5.76M positions / 1,176 pairs (2-D) + 1.64M / 400 pairs (3-D). 0 mismatches |
| 4 | Complete Lean-verified proof | Yes | `Proof.lean` (1,079 lines), Lean 4.36.0 + Mathlib v4.36.0, no `sorry`/`admit`/custom axioms/`native_decide`; axioms `[propext, Classical.choice, Quot.sound]` |
| 5 | Honest novelty assessment | Yes | `novelty_report.md`: P-positions and periodicity known; nim-value formula and band law not found; proof short given DET 2026 → modest |

## What Lean proved

Definitions (all in `Proof.lean`): `Move`/`IsSG` (mex property at every position) for the leaper (`Leaper`) and for general
moves `u=(a,b)`, `v=(c,d)` (`TwoMove`); computable SG functions `Leaper.sg`, `Leaper.sg1`, `TwoMove.sg` (well-founded
recursion), proved to satisfy `IsSG` → existence/non-vacuity; uniqueness by strong induction on `x+y`.

**Theorem 4 — all two-move games (`TwoMove`).**
```lean
def reps (a b x y : ℕ) : ℕ := if a = 0 then y / b else if b = 0 then x / a else min (x / a) (y / b)
def Ψ (a b c d x y : ℕ) : ℕ :=
  if reps a b x y % 2 = 1 ∨ reps c d x y % 2 = 1 then
    (if (0 < reps a b x y ∧ reps a b x y % 2 = 0) ∨ (0 < reps c d x y ∧ reps c d x y % 2 = 0) then 2 else 1)
  else 0
def Φ (a b c d x y : ℕ) : ℕ :=
  Ψ a b c d (x - reps (a + c) (b + d) x y * (a + c)) (y - reps (a + c) (b + d) x y * (b + d))

theorem twoMove_sg (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b c d G ∧ ∀ x y, G x y = Φ a b c d x y
theorem Φ_eq_Fgen (ha : 0 < a) (hab : a ≤ b) (x y : ℕ) : Φ a b b a x y = Leaper.Fgen a b x y
```

**Theorem 2 — leaper, all `1 ≤ a ≤ b` (`Leaper`).**
```lean
theorem leaper_sg_general (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b G ∧ ∀ x y, G x y = Fgen a b x y
```
(`Fgen`: with `r = min x y % (a+b)`, `Y = r + |x−y|`: `min(r/a, Y/b) % 2` if `r < b`, else `1 + min((r−a)/a, (Y−b)/b) % 2`.)

**Theorem 1 — leaper, `a ≤ b ≤ 2a`** (`leaper_sg_closed_form`): two-threshold form `[r+min(d,c) ≥ b] + [r+min((d−c)⁺,c) ≥ a+b]`.

**Theorem 3 — band-width law** (`D0 a b = (b − a) * ((b + a − 1) / a)`):
```lean
theorem band_outside (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) (hg : IsSG1 a b g)
    (x y : ℕ) (h : D0 a b ≤ max x y - min x y) : G x y = g (min x y)
theorem band_sharp (ha : 0 < a) (hab : a < b) (hG : IsSG a b G) (hg : IsSG1 a b g) :
    ∃ x y, max x y - min x y = D0 a b - 1 ∧ G x y ≠ g (min x y)
```
Supporting lemmas: `per`/`per_iter` (periodicity along `u+v`, after DET 2026 Lemma 3.2), `chain` (forced chains),
`strip`, `reps_*`, `large_y`, `F_eq_Fgen`.

**Non-vacuity:** hypotheses satisfiable; explicit computable SG functions satisfy `IsSG`; `#eval` shows `sg` and `Φ` agree
(knight-like `{(1,2),(2,1)}`, zero-coordinate `{(3,0),(1,2)}`, equal moves `{(2,2),(2,2)}`).
**Not true by definition:** `Φ`/`Fgen` are arithmetic; `IsSG` is the game recursion; linking them required the periodicity
argument and chain analysis.

## Verified numbers
- All two-move games: 2-D, every pair of non-zero moves with coordinates 0..6 (1,176 pairs incl. zero coordinates and `u=v`),
  70×70 boards, 5,762,400 positions; 3-D, 400 random pairs, 16³ boards, 1,638,400 positions: **0 mismatches**.
- Leaper: 1,755 pairs, 667,597,889 positions, 0 mismatches; two-threshold form fails for all 1,260 pairs with `b > 2a`;
  band law 1,725/1,725.
- Lean: `lake build` 18,258 jobs OK; standalone `Proof.lean` ≈18 s.

## Not claimed
- Novelty is not established (see `novelty_report.md`). (Update 2026-11-23: the general-dimension version is now proved,
  `VecTwoMove.vecTwoMove_sg` in `lean/src/VecTwoMove.lean`, positions `ι → ℕ` for any finite `ι`.)
- The `decide +kernel` board check was inconclusive and is not counted.
- **No fine-tuning was performed** (deferred by the user; `training/README.md`).

---

# Addendum (2026-11-23): three-move game, `a ≤ b ≤ 2a`

Game `T(a,b)`: from `(x,y)` move by subtracting `u=(a,b)`, `v=(b,a)` or `u+v=(a+b,a+b)`. Write `w₁ = 2u+v = (2a+b, a+2b)`,
`w₂ = u+2v`. Lean files: `lean/src/Three*.lean` (26 files, 858 lines; main file `ThreeMove.lean`). **Not** part of the
single-file `Proof.lean`; it is checked by `lake build` and `demo/ThreeAxioms.lean`.

```lean
def Lr (a b x y : ℕ) : ℕ :=
  (if (a ≤ x ∧ b ≤ y) ∨ (b ≤ x ∧ a ≤ y) then 1 else 0) +
  (if (2*a ≤ x ∧ 2*b ≤ y) ∨ (a+b ≤ x ∧ a+b ≤ y) ∨ (2*b ≤ x ∧ 2*a ≤ y) then 1 else 0) +
  (if (3*a ≤ x ∧ 3*b ≤ y) ∨ (3*b ≤ x ∧ 3*a ≤ y) then 1 else 0)

theorem threeMove_main (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b G ∧
      (∀ x y, x ≤ y + 2 * (b - a) → G (x + (2*a+b)) (y + (a+2*b)) = G x y) ∧
      (∀ x y, ¬(2*a+b ≤ x ∧ a+2*b ≤ y) → ¬(a+2*b ≤ x ∧ 2*a+b ≤ y) → G x y = Lr a b x y)
```
For any `G` with `IsSG a b G` (hypotheses `0 < a ≤ b ≤ 2a`):
- `translation`: `x ≤ y + 2(b−a) → G(x+2a+b, y+a+2b) = G(x,y)` (mirror statement by the symmetry `IsSG.symm`);
- `value_small`: `G = Lr` wherever neither `w₁` nor `w₂` fits;
- `diag_period`: `|x−y| ≤ 2(b−a) → G(x+3(a+b), y+3(a+b)) = G(x,y)`;
- `upper_formula`: `r < 2a+b`, `r ≤ Y+2(b−a)` → `G(r+k(2a+b), Y+k(a+2b)) = Lr(r,Y)`;
- `far_value`: additionally `3b ≤ Y` → that value is `⌊r/a⌋`.

Verification (2026-11-23 15:46 UTC, `logs/three_audit_2026-11-23.log`): `lake build` completed (18,306 jobs); no
`sorry`/`admit`/custom axioms/`native_decide`; all six theorems depend only on `[propext, Classical.choice, Quot.sound]`.
Numerical check before the proof: `experiments/three_reduce.py`, 230 pairs (`a ≤ 20`), 600×600 boards, 0 failures.

**Not proved:** anything for `b > 2a`. The period law and the translation `2m·u+v` for higher regimes are tested conjectures
(`conjectures.md`). The diagonal period is proved only inside the band `|x−y| ≤ 2(b−a)`. Novelty is not established: the
P-positions and the translation vectors for outcomes are already in LSY Prop. 47 (see `novelty_report.md`).

---

# Addendum (2026-11-23): two-move games in any dimension

`lean/src/VecTwoMove.lean` (≈460 lines). Positions are `x : ι → ℕ` for any finite type `ι` (`ι = Fin n` gives `ℕⁿ`);
moves `u, v : ι → ℕ`, both non-zero; `≤` and `−` are coordinatewise.
```lean
theorem vecTwoMove_sg (u v : ι → ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃! G : (ι → ℕ) → ℕ, IsSG u v G ∧ ∀ x, G x = Φ u v x
theorem Φ_fin2 (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) (x y : ℕ) :
    Φ ![a, b] ![c, d] ![x, y] = TwoMove.Φ a b c d x y
```
`Φ`: strip the maximal multiple of `u+v` (`reps w x` = `Nat.findGreatest` of `k` with `k·w ≤ x`), then the same parity rule
`Ψ` as in 2-D. Same proof as `TwoMove` (periodicity along `u+v`, forced chains), with coordinate arithmetic done pointwise.
`Φ_fin2` shows the 2-D theorem is the case `ι = Fin 2`. Non-vacuity: `demo/VecAxioms.lean` evaluates the recursive `sg` and `Φ`
for `u = (1,2,0)`, `v = (2,0,1)` on the 6×6×6 box: no mismatches. All three theorems depend only on
`[propext, Classical.choice, Quot.sound]`; `bash scripts/verify_lean.sh` passes (2026-11-23). A sample row also matches an
independent Python brute force. Known ingredients (DET Lemma 3.2, LSY Lemma 2) already hold in any dimension, so this is a
routine extension.

---

# Addendum (2026-11-23, evening): three-move game beyond `b ≤ 2a`

**New Lean theorems** (`lean/src/ThreeReduce.lean`, `ThreeCert.lean`, `ThreeInst_a_b.lean`). Game
`{(a,b),(b,a),(a+b,a+b)}`, any `1 ≤ a ≤ b`; `G` any Sprague–Grundy function; `w = (p,r)` any vector with `p ≥ a+b`,
`r−p ≥ 2(b−a)`; `q = p+r`.

* (A) `G(x+p, y+r) = G(x,y)` for all `y ≥ x`  (translation on and above the diagonal);
* (B) `G(x+q, y+q) = G(x,y)` for `p ≤ x ≤ y < x+(r−p)`  (diagonal period in the band).

```lean
theorem reduce (ha : 0 < a) (hab : a ≤ b) (p r : ℕ) (hp : a + b ≤ p) (hr : p + 2 * (b - a) ≤ r) (hG : IsSG a b G)
    (H1 : ∀ x y, x < a + b → x ≤ y → G (x + p) (y + r) = G x y)
    (H2 : ∀ x y, a + b ≤ x → x < 2 * p + r + (a + b) → x ≤ y → y < x + (b - a) → G (x + p) (y + r) = G x y)
    (H3 : ∀ x y, p ≤ x → x < 2 * p + b → x ≤ y → y < x + (r - p) → G (x + (p + r)) (y + (p + r)) = G x y) :
    (∀ x y, x ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x + (r - p) → G (x + (p + r)) (y + (p + r)) = G x y)
```
`reduce` is parametric in `a, b, p, r`: (A) and (B) hold everywhere as soon as they hold on the wall strip `x < a+b` and on
two finite sets. `sat` (once `y ≥ b⌊x/a⌋` the second coordinate no longer matters) makes the wall strip finite too, and
`certified` turns all hypotheses into decidable checks on a literal table, which Lean's kernel evaluates (`decide +kernel`;
no `native_decide`).

**Certified instances.** With `(p,r) = (2ma+b, 2mb+a)` in the linear regime `(2m−1)a ≤ b ≤ 2ma`, `m ≥ 2`, the theorem
`three_a_b : IsSG a b G → (A) ∧ (B)` is proved for all 60 games attempted (every pair with `a ≤ 5`, `m ∈ {2,3,4}`):
(1,3) (1,4) (1,5) (1,6) (1,7) (1,8) (2,6) (2,7) (2,8) (2,10) (2,11) (2,12) (2,14) (2,15) (2,16) (3,9) (3,10) (3,11) (3,12) (3,15) (3,16) (3,17) (3,18) (3,21) (3,22) (3,23) (3,24) (4,12) (4,13) (4,14) (4,15) (4,16) (4,20) (4,21) (4,22) (4,23) (4,24) (4,28) (4,29) (4,30) (4,31) (4,32) (5,15) (5,16) (5,17) (5,18) (5,19) (5,20) (5,25) (5,26) (5,27) (5,28) (5,29) (5,30) (5,35) (5,36) (5,37) (5,38) (5,39) (5,40)
The six largest, `(5,35)`–`(5,40)`, needed the row-packed certificate (`gen_three_cert.py --rows`, `certifiedD`): about 9 minutes and
80 GB each; the single-number packing was stopped at 200 GB. `(1,5)` is one of the two games pictured as unsolved in LSY Fig. 16.
Example: `three_1_3 : IsSG 1 3 G → (∀ x y, x ≤ y → G (x+7) (y+13) = G x y) ∧ (∀ x y, 7 ≤ x → x ≤ y → y < x+6 → G (x+20) (y+20) = G x y)`.
Axioms: `reduce`, `certified`, `three_1_3`, `three_1_4`, `three_1_5` depend only on `[propext, Quot.sound]`.
Negative test: flipping one table entry makes the certificate fail.

**What this gives for each certified game:** together with the symmetry `G(x,y)=G(y,x)`, every value is determined by the
values on the strip `min(x,y) < p` and on one period of the band; the strip values are eventually constant in the larger
coordinate (`sat`). So the game is completely solved by a finite table, with proof.

**Not proved:** (A) and (B) for all `a, b` in the linear regimes (conjectures T2a, T2b: tested on 105 pairs, certified on the
games above); any closed formula for the band; anything in the quadratic regimes.

---

# Addendum (2026-11-23, night): quadratic regimes `2ma < b < (2m+1)a`

**New Lean theorems** (`lean/src/ThreeReduceD.lean`, `ThreeQInst_a_b.lean`).
```lean
theorem reduceD (ha : 0 < a) (hab : a ≤ b) (p r D X0 : ℕ) (hp : a + b ≤ p) (hr : p + 2 * (b - a) ≤ r) (hG : IsSG a b G)
    (H1 : ∀ x y, x < a + b → x + D ≤ y → G (x + p) (y + r) = G x y)
    (H2 : ∀ x y, a + b ≤ x → x < X0 + (p + r) + (a + b) → x + D ≤ y → y < x + D + (b - a) → G (x + p) (y + r) = G x y)
    (H3 : ∀ x y, X0 ≤ x → x < X0 + p + b → x ≤ y → y < x + (r - p) + D → G (x + (p + r)) (y + (p + r)) = G x y) :
    (∀ x y, x + D ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, X0 ≤ x → x ≤ y → y < x + (r - p) + D → G (x + (p + r)) (y + (p + r)) = G x y)

theorem threeQ_2_5 (hG : IsSG 2 5 G) :
    (∀ x y, x + 2 ≤ y → G (x + 22) (y + 34) = G x y) ∧
    (∀ x y, 22 ≤ x → x ≤ y → y < x + 12 + 2 → G (x + 56) (y + 56) = G x y)
```
`reduce` is the case `D = 0`, `X0 = p`. Certified games (translation `2(b−ma)·u + a·v`; parameters in
`paper/what_we_proved.md`, Theorem 9): (2,5) (3,7) (3,8) (4,9) (4,11) (5,11) (5,12) (5,13) (2,9) (3,13) (3,14) (2,13).
Check times 10 s to 733 s (`logs/three_quad.log`). Axioms of `reduceD`, `certifiedQ`, `threeQ_2_5`: `[propext, Quot.sound]`.
Negative test: one corrupted table digit makes the check fail. `threeQ_2_5` is in the default build; re-check the others with
`bash scripts/verify_three_instances.sh a b`. `bash scripts/verify_lean.sh` passes (18,324 jobs).

**Totals:** 72 games with `b > 2a` solved in Lean (60 linear + 12 quadratic; 45 coprime).
**Not proved:** T5 for all `a, b` (tested on 95 games).


## Addendum 2026-11-24 (evening)

- Z3 symbolic certificates extended to `m = 11, 12` (all `a`, ratios 21–22 and 23–24): all hypotheses verified.
- `experiments/open_cases.py` (reduction-window check, NumPy, not Lean): 870/870 linear-range games with `11 ≤ m ≤ 100`
  satisfy (A), (B); 862/862 quadratic-range games (`m ≤ 10`, `a ≤ 25`, `q ≤ 30000`) satisfy (A_D), (B_D) with the uniform
  T5 parameters `D = a((2m+1)a − b)`, `X0 = p + q`. So T5 is now PROVED (computer-assisted) for 862 games, where it had been
  tested on 95; in general it remains a conjecture, as does the linear statement for `m ≥ 13`.

- 2026-11-24, later: Z3 certificates also verified for `m = 13` and `m = 14` (all `a`, ratios 25–26 and 27–28; `logs/symbolic.log`). The symbolic theorem now covers `m = 2..14`; the linear statement is open for `m ≥ 15`.

- 2026-11-24, night: **T(1,b) proved for ALL b ≥ 3** (computer-assisted, Z3; `scripts/a1_uniform.py`, `paper/what_we_proved.md` §5e). First statement uniform in `m`. Conjecture C-AB is thereby settled for `a = 1`; it stays open for `a ≥ 2`, `m ≥ 15`.
- 2026-11-26: **T(2,4m−1) proved for ALL m ≥ 2** (computer-assisted, Z3; `scripts/fam_uniform.py a2_near`, `paper/what_we_proved.md` §5f). Paper Theorem `t:a2`. The far family b = 4m+1 remains open (no band candidate).
- 2026-11-26, evening: **T(3,6m−2), T(3,6m−1) proved for ALL m ≥ 2** (Z3; `fam_uniform.py a3_near1/2`; `what_we_proved.md` §5g). Corollary: every linear range with a ≤ 3, all m. Paper Theorem `t:a3`, Corollary `c:a3`.
