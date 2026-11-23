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
- Novelty is not established (see `novelty_report.md`). The general-dimension (`ℕⁿ`) version is checked numerically in 3-D
  only, **not** proved in Lean (the Lean proof is for `ℕ²`).
- The `decide +kernel` board check was inconclusive and is not counted.
- **No fine-tuning was performed** (deferred by the user; `training/README.md`).
