import GameProof.ThreeRMne
import GameProof.ThreeRMex
import GameProof.ThreeC1ne
import GameProof.ThreeC1ex

/-!
# The additive three-move game `{(a,b), (b,a), (a+b,a+b)}` for `a ≤ b ≤ 2a`

**Game.**  From `(x,y) ∈ ℕ²` move to `(x,y) - u`, `(x,y) - v` or `(x,y) - (u+v)`, where `u = (a,b)`,
`v = (b,a)`; coordinates stay `≥ 0`; the player who cannot move loses.

**Results (for `1 ≤ a ≤ b ≤ 2a`, `G` any Sprague–Grundy function).**  Put `w₁ = 2u+v = (2a+b, a+2b)`,
`w₂ = u+2v`, `c = b-a`.
* `translation`:  `G(P + w₁) = G(P)` whenever `y - x ≥ -2c`  (and the mirror statement for `w₂`).
* `value_small`:  if neither `w₁` nor `w₂` fits in `P`, then `G(P) = Lr(P)`, the length of the longest
  run of `u`/`v` leaps from `P` (an explicit threshold function with values in `{0,1,2,3}`).
* `upper_formula`:  `G(r + k(2a+b), Y + k(a+2b)) = Lr(r, Y)` for `r < 2a+b`, `Y ≥ r - 2c`.
* `diag_period`:  `G(P + 3(a+b)(1,1)) = G(P)` in the band `|y - x| ≤ 2c`.
* `far_value`: far above the diagonal, `G = ⌊(x mod (2a+b)) / a⌋`.

Proof: strong induction on `x+y`.  Away from the walls the options of `P + w₁` and `P` correspond; just
below the diagonal one uses both translations; near the walls everything reduces to three arithmetic
identities about `Lr` (`RM`, `C1`, `C2`), proved by case analysis and linear arithmetic.
-/

namespace ThreeMove

/-! ### The induction -/

section main
variable {a b : ℕ} {G : ℕ → ℕ → ℕ}

lemma Lr_congr {x x' y y' : ℕ} (hx : x = x') (hy : y = y') : Lr a b x y = Lr a b x' y' := by
  subst hx hy; rfl

/-- Step for positions in which neither `w₁` nor `w₂` fits. -/
lemma stepR (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (x y : ℕ)
    (hR : ∀ x' y', x' + y' < x + y → ¬(2 * a + b ≤ x' ∧ a + 2 * b ≤ y') →
      ¬(a + 2 * b ≤ x' ∧ 2 * a + b ≤ y') → G x' y' = Lr a b x' y')
    (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y)) :
    G x y = Lr a b x y := by
  apply hG.eq_of
  · rintro x' y' (⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩)
    · rw [hR (x - a) (y - b) (by omega) (by omega) (by omega)]
      exact RM_u a b ha hab hb x y h1 h2 g1 g2
    · rw [hR (x - b) (y - a) (by omega) (by omega) (by omega)]
      exact RM_v a b ha hab hb x y h1 h2 g1 g2
    · rw [hR (x - (a + b)) (y - (a + b)) (by omega) (by omega) (by omega)]
      exact RM_s a b ha hab hb x y h1 h2 g1 g2
  · intro w hw
    rcases RM_ex a b ha hab hb x y h1 h2 w hw with ⟨g1, g2, e⟩ | ⟨g1, g2, e⟩ | ⟨g1, g2, e⟩
    · exact ⟨_, _, Or.inl ⟨g1, g2, rfl, rfl⟩, by
        rw [hR (x - a) (y - b) (by omega) (by omega) (by omega)]; exact e⟩
    · exact ⟨_, _, Or.inr (Or.inl ⟨g1, g2, rfl, rfl⟩), by
        rw [hR (x - b) (y - a) (by omega) (by omega) (by omega)]; exact e⟩
    · exact ⟨_, _, Or.inr (Or.inr ⟨g1, g2, rfl, rfl⟩), by
        rw [hR (x - (a + b)) (y - (a + b)) (by omega) (by omega) (by omega)]; exact e⟩

/-- Step for the translation at a position on or above the diagonal, written as `Q + w₁`. -/
lemma stepPos (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (q₁ q₂ : ℕ)
    (hq : q₁ ≤ q₂ + (b - a))
    (hR : ∀ x' y', x' + y' < q₁ + (2 * a + b) + (q₂ + (a + 2 * b)) →
      ¬(2 * a + b ≤ x' ∧ a + 2 * b ≤ y') → ¬(a + 2 * b ≤ x' ∧ 2 * a + b ≤ y') → G x' y' = Lr a b x' y')
    (hT : ∀ x' y', x' + y' < q₁ + (2 * a + b) + (q₂ + (a + 2 * b)) → 2 * a + b ≤ x' → a + 2 * b ≤ y' →
      x' ≤ y' + (b - a) → G x' y' = G (x' - (2 * a + b)) (y' - (a + 2 * b))) :
    G (q₁ + (2 * a + b)) (q₂ + (a + 2 * b)) = G q₁ q₂ := by
  have hT2 : ∀ x' y', x' + y' < q₁ + (2 * a + b) + (q₂ + (a + 2 * b)) → a + 2 * b ≤ x' →
      2 * a + b ≤ y' → y' ≤ x' + (b - a) → G x' y' = G (x' - (a + 2 * b)) (y' - (2 * a + b)) := by
    intro x' y' hs g1 g2 g3
    rw [hG.symm ha x' y', hT y' x' (by omega) g2 g1 g3]
    exact hG.symm ha _ _
  by_cases hs : a + b ≤ q₁ ∧ a + b ≤ q₂
  · -- all three options of `Q` exist: options of `Q + w₁` and of `Q` correspond
    obtain ⟨s1, s2⟩ := hs
    have kU : G (q₁ + (2 * a + b) - a) (q₂ + (a + 2 * b) - b) = G (q₁ - a) (q₂ - b) := by
      rw [hT (q₁ + (2 * a + b) - a) (q₂ + (a + 2 * b) - b) (by omega) (by omega) (by omega) (by omega)]
      exact G_congr (by omega) (by omega)
    have kV : G (q₁ + (2 * a + b) - b) (q₂ + (a + 2 * b) - a) = G (q₁ - b) (q₂ - a) := by
      rw [hT (q₁ + (2 * a + b) - b) (q₂ + (a + 2 * b) - a) (by omega) (by omega) (by omega) (by omega)]
      exact G_congr (by omega) (by omega)
    have kS : G (q₁ + (2 * a + b) - (a + b)) (q₂ + (a + 2 * b) - (a + b)) =
        G (q₁ - (a + b)) (q₂ - (a + b)) := by
      rw [hT (q₁ + (2 * a + b) - (a + b)) (q₂ + (a + 2 * b) - (a + b)) (by omega) (by omega)
        (by omega) (by omega)]
      exact G_congr (by omega) (by omega)
    apply hG.eq_of
    · rintro x' y' (⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩)
      · rw [kU]; exact (hG q₁ q₂).1 _ _ (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
      · rw [kV]; exact (hG q₁ q₂).1 _ _ (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
      · rw [kS]; exact (hG q₁ q₂).1 _ _ (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩))
    · intro w hw
      obtain ⟨x', y', hm, hv⟩ := (hG q₁ q₂).2 w hw
      rcases hm with ⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩
      · exact ⟨_, _, Or.inl ⟨by omega, by omega, rfl, rfl⟩, by rw [kU]; exact hv⟩
      · exact ⟨_, _, Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩), by rw [kV]; exact hv⟩
      · exact ⟨_, _, Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩), by rw [kS]; exact hv⟩
  · -- wall case: `u + v` does not fit in `Q`
    rw [hR q₁ q₂ (by omega) (by omega) (by omega)]
    have vC : G (q₁ + (2 * a + b) - (a + b)) (q₂ + (a + 2 * b) - (a + b)) =
        Lr a b (q₁ + a) (q₂ + b) := by
      rw [hR (q₁ + (2 * a + b) - (a + b)) (q₂ + (a + 2 * b) - (a + b)) (by omega) (by omega) (by omega)]
      exact Lr_congr (by omega) (by omega)
    have vB : G (q₁ + (2 * a + b) - b) (q₂ + (a + 2 * b) - a) = VB a b q₁ q₂ := by
      unfold VB
      split_ifs with g
      · rw [hT (q₁ + (2 * a + b) - b) (q₂ + (a + 2 * b) - a) (by omega) (by omega) (by omega) (by omega),
          hR (q₁ + (2 * a + b) - b - (2 * a + b)) (q₂ + (a + 2 * b) - a - (a + 2 * b)) (by omega)
            (by omega) (by omega)]
        exact Lr_congr (by omega) (by omega)
      · rw [hR (q₁ + (2 * a + b) - b) (q₂ + (a + 2 * b) - a) (by omega) (by omega) (by omega)]
        exact Lr_congr (by omega) (by omega)
    have vA : G (q₁ + (2 * a + b) - a) (q₂ + (a + 2 * b) - b) = VA a b q₁ q₂ := by
      unfold VA
      split_ifs with g1 g2
      · rw [hT (q₁ + (2 * a + b) - a) (q₂ + (a + 2 * b) - b) (by omega) (by omega) (by omega) (by omega),
          hR (q₁ + (2 * a + b) - a - (2 * a + b)) (q₂ + (a + 2 * b) - b - (a + 2 * b)) (by omega)
            (by omega) (by omega)]
        exact Lr_congr (by omega) (by omega)
      · rw [hT2 (q₁ + (2 * a + b) - a) (q₂ + (a + 2 * b) - b) (by omega) (by omega) (by omega) (by omega),
          hR (q₁ + (2 * a + b) - a - (a + 2 * b)) (q₂ + (a + 2 * b) - b - (2 * a + b)) (by omega)
            (by omega) (by omega)]
        exact Lr_congr (by omega) (by omega)
      · rw [hR (q₁ + (2 * a + b) - a) (q₂ + (a + 2 * b) - b) (by omega) (by omega) (by omega)]
        exact Lr_congr (by omega) (by omega)
    apply hG.eq_of
    · rintro x' y' (⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl, rfl⟩)
      · rw [vA]; exact C1_A a b ha hab hb q₁ q₂ hq hs
      · rw [vB]; exact C1_B a b ha hab hb q₁ q₂ hq hs
      · rw [vC]; exact C1_C a b ha hab hb q₁ q₂ hq hs
    · intro w hw
      rcases C1_ex a b ha hab hb q₁ q₂ hq hs w hw with e | e | e
      · exact ⟨_, _, Or.inl ⟨by omega, by omega, rfl, rfl⟩, by rw [vA]; exact e⟩
      · exact ⟨_, _, Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩), by rw [vB]; exact e⟩
      · exact ⟨_, _, Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩), by rw [vC]; exact e⟩

/-- Step for the translation at a position just below the diagonal. -/
lemma stepNeg (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (x y : ℕ)
    (h1 : y < x) (h2 : x ≤ y + (b - a)) (h3 : 2 * a + b ≤ x) (h4 : a + 2 * b ≤ y)
    (hR : ∀ x' y', x' + y' < x + y → ¬(2 * a + b ≤ x' ∧ a + 2 * b ≤ y') →
      ¬(a + 2 * b ≤ x' ∧ 2 * a + b ≤ y') → G x' y' = Lr a b x' y')
    (hT : ∀ x' y', x' + y' < x + y → 2 * a + b ≤ x' → a + 2 * b ≤ y' →
      x' ≤ y' + (b - a) → G x' y' = G (x' - (2 * a + b)) (y' - (a + 2 * b))) :
    G x y = G (x - (2 * a + b)) (y - (a + 2 * b)) := by
  have hT2 : ∀ x' y', x' + y' < x + y → a + 2 * b ≤ x' →
      2 * a + b ≤ y' → y' ≤ x' + (b - a) → G x' y' = G (x' - (a + 2 * b)) (y' - (2 * a + b)) := by
    intro x' y' hs g1 g2 g3
    rw [hG.symm ha x' y', hT y' x' (by omega) g2 g1 g3]
    exact hG.symm ha _ _
  -- the mirror position is above the diagonal, where `stepPos` applies
  have m1 : G x y = G (x - (a + 2 * b)) (y - (2 * a + b)) := by
    have key := stepPos ha hab hb hG (y - (2 * a + b)) (x - (a + 2 * b)) (by omega)
      (fun x' y' hs => hR x' y' (by omega)) (fun x' y' hs => hT x' y' (by omega))
    rw [show y - (2 * a + b) + (2 * a + b) = y by omega,
      show x - (a + 2 * b) + (a + 2 * b) = x by omega] at key
    rw [hG.symm ha x y, key]
    exact hG.symm ha _ _
  rw [m1]
  by_cases h5 : 3 * (a + b) ≤ y
  · rw [hT (x - (a + 2 * b)) (y - (2 * a + b)) (by omega) (by omega) (by omega) (by omega),
      hT2 (x - (2 * a + b)) (y - (a + 2 * b)) (by omega) (by omega) (by omega) (by omega)]
    exact G_congr (by omega) (by omega)
  · rw [hR (x - (a + 2 * b)) (y - (2 * a + b)) (by omega) (by omega) (by omega),
      hR (x - (2 * a + b)) (y - (a + 2 * b)) (by omega) (by omega) (by omega)]
    exact C2 a b ha hab hb x y h1 h2 h3 h4 (by omega)

/-- The joint induction. -/
theorem main (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) : ∀ n x y, x + y = n →
    (¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y) → ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y) → G x y = Lr a b x y) ∧
    (2 * a + b ≤ x → a + 2 * b ≤ y → x ≤ y + (b - a) →
      G x y = G (x - (2 * a + b)) (y - (a + 2 * b))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    have hR : ∀ x' y', x' + y' < x + y → ¬(2 * a + b ≤ x' ∧ a + 2 * b ≤ y') →
        ¬(a + 2 * b ≤ x' ∧ 2 * a + b ≤ y') → G x' y' = Lr a b x' y' :=
      fun x' y' hs => (ih (x' + y') (by omega) x' y' rfl).1
    have hT : ∀ x' y', x' + y' < x + y → 2 * a + b ≤ x' → a + 2 * b ≤ y' →
        x' ≤ y' + (b - a) → G x' y' = G (x' - (2 * a + b)) (y' - (a + 2 * b)) :=
      fun x' y' hs => (ih (x' + y') (by omega) x' y' rfl).2
    refine ⟨stepR ha hab hb hG x y hR, ?_⟩
    intro h3 h4 h2
    rcases Nat.lt_or_ge y x with h1 | h1
    · exact stepNeg ha hab hb hG x y h1 h2 h3 h4 hR hT
    · have key := stepPos ha hab hb hG (x - (2 * a + b)) (y - (a + 2 * b)) (by omega)
        (fun x' y' hs => hR x' y' (by omega)) (fun x' y' hs => hT x' y' (by omega))
      rw [show x - (2 * a + b) + (2 * a + b) = x by omega,
        show y - (a + 2 * b) + (a + 2 * b) = y by omega] at key
      exact key

/-! ### Main results -/

/-- **Values near the walls.** If neither `w₁ = (2a+b, a+2b)` nor `w₂ = (a+2b, 2a+b)` fits in `(x,y)`,
the SG value is `Lr`, the length of the longest run of `(a,b)`/`(b,a)` leaps. -/
theorem value_small (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (x y : ℕ)
    (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y)) :
    G x y = Lr a b x y :=
  (main ha hab hb hG _ x y rfl).1 h1 h2

/-- **Translation symmetry.** `G(P + w₁) = G(P)` whenever `y - x ≥ -2(b-a)`. -/
theorem translation (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (x y : ℕ)
    (h : x ≤ y + 2 * (b - a)) : G (x + (2 * a + b)) (y + (a + 2 * b)) = G x y := by
  rw [(main ha hab hb hG _ (x + (2 * a + b)) (y + (a + 2 * b)) rfl).2 (by omega) (by omega) (by omega)]
  exact G_congr (by omega) (by omega)

/-- Mirror image of `translation`. -/
theorem translation' (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (x y : ℕ)
    (h : y ≤ x + 2 * (b - a)) : G (x + (a + 2 * b)) (y + (2 * a + b)) = G x y := by
  rw [hG.symm ha, translation ha hab hb hG y x h]
  exact hG.symm ha _ _

/-- **Diagonal periodicity in the band** `|y - x| ≤ 2(b-a)`: period `3(a+b)`. -/
theorem diag_period (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (x y : ℕ)
    (h1 : x ≤ y + 2 * (b - a)) (h2 : y ≤ x + 2 * (b - a)) :
    G (x + 3 * (a + b)) (y + 3 * (a + b)) = G x y := by
  rcases Nat.lt_or_ge (x + (b - a)) y with h | h
  · have e := translation ha hab hb hG (x + (a + 2 * b)) (y + (2 * a + b)) (by omega)
    rw [translation' ha hab hb hG x y h2] at e
    rw [← e]; exact G_congr (by omega) (by omega)
  · have e := translation' ha hab hb hG (x + (2 * a + b)) (y + (a + 2 * b)) (by omega)
    rw [translation ha hab hb hG x y h1] at e
    rw [← e]; exact G_congr (by omega) (by omega)

/-- **Closed form above the cone.** For `r < 2a+b` and `Y ≥ r - 2(b-a)`:
`G(r + k(2a+b), Y + k(a+2b)) = Lr(r, Y)`. -/
theorem upper_formula (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (r Y k : ℕ)
    (hr : r < 2 * a + b) (hY : r ≤ Y + 2 * (b - a)) :
    G (r + k * (2 * a + b)) (Y + k * (a + 2 * b)) = Lr a b r Y := by
  induction k with
  | zero => simpa using value_small ha hab hb hG r Y (by omega) (by omega)
  | succ k ih =>
    have hk : k * (2 * a + b) ≤ k * (a + 2 * b) := Nat.mul_le_mul_left k (by omega)
    have e := translation ha hab hb hG (r + k * (2 * a + b)) (Y + k * (a + 2 * b)) (by omega)
    rw [ih] at e
    have e1 : (k + 1) * (2 * a + b) = k * (2 * a + b) + (2 * a + b) := by ring
    have e2 : (k + 1) * (a + 2 * b) = k * (a + 2 * b) + (a + 2 * b) := by ring
    rw [← e]
    exact G_congr (by omega) (by omega)

/-- Far above the diagonal the game is the one-pile game `{a, b, a+b}`: value `⌊r/a⌋`. -/
theorem far_value (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hG : IsSG a b G) (r Y k : ℕ)
    (hr : r < 2 * a + b) (hY : 3 * b ≤ Y) :
    G (r + k * (2 * a + b)) (Y + k * (a + 2 * b)) = r / a := by
  rw [upper_formula ha hab hb hG r Y k hr (by omega)]
  rcases Nat.lt_or_ge r a with h0 | h0
  · rw [Nat.div_eq_of_lt h0]; unfold Lr; ifs_omega
  rcases Nat.lt_or_ge r (2 * a) with h1 | h1
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; unfold Lr; ifs_omega
  rcases Nat.lt_or_ge r (3 * a) with h2 | h2
  · rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]; unfold Lr; ifs_omega
  · rw [Nat.div_eq_of_lt_le (k := 3) (by omega) (by omega)]; unfold Lr; ifs_omega

end main

/-! ### Existence: a computable SG function -/

lemma le_foldr_max (l : List ℕ) : ∀ n ∈ l, n ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons h t ih =>
    intro n hn
    simp only [List.foldr_cons, List.mem_cons] at *
    rcases hn with rfl | hn
    · exact le_max_left _ _
    · exact le_trans (ih n hn) (le_max_right _ _)

lemma exists_not_mem (l : List ℕ) : ∃ n, n ∉ l :=
  ⟨l.foldr max 0 + 1, fun h => by have := le_foldr_max l _ h; omega⟩

/-- Minimum excludant of a list. -/
def mexL (l : List ℕ) : ℕ := Nat.find (exists_not_mem l)

lemma mexL_not_mem (l : List ℕ) : mexL l ∉ l := Nat.find_spec (exists_not_mem l)

lemma mem_of_lt_mexL {l : List ℕ} {w : ℕ} (h : w < mexL l) : w ∈ l := by
  by_contra hc
  exact Nat.find_min (exists_not_mem l) h hc

/-- A computable Sprague–Grundy function of the three-move game. -/
def sg (a b : ℕ) (ha : 0 < a) (x y : ℕ) : ℕ :=
  mexL ((if _h : a ≤ x ∧ b ≤ y then [sg a b ha (x - a) (y - b)] else []) ++
        (if _h : b ≤ x ∧ a ≤ y then [sg a b ha (x - b) (y - a)] else []) ++
        (if _h : a + b ≤ x ∧ a + b ≤ y then [sg a b ha (x - (a + b)) (y - (a + b))] else []))
termination_by x + y
decreasing_by all_goals omega

theorem sg_isSG (a b : ℕ) (ha : 0 < a) : IsSG a b (sg a b ha) := by
  intro x y
  have e : sg a b ha x y =
      mexL ((if _h : a ≤ x ∧ b ≤ y then [sg a b ha (x - a) (y - b)] else []) ++
        (if _h : b ≤ x ∧ a ≤ y then [sg a b ha (x - b) (y - a)] else []) ++
        (if _h : a + b ≤ x ∧ a + b ≤ y then [sg a b ha (x - (a + b)) (y - (a + b))] else [])) := by
    rw [sg]
  refine ⟨?_, ?_⟩
  · intro x' y' hm heq
    have hmem : sg a b ha x' y' ∈
        ((if _h : a ≤ x ∧ b ≤ y then [sg a b ha (x - a) (y - b)] else []) ++
        (if _h : b ≤ x ∧ a ≤ y then [sg a b ha (x - b) (y - a)] else []) ++
        (if _h : a + b ≤ x ∧ a + b ≤ y then [sg a b ha (x - (a + b)) (y - (a + b))] else [])) := by
      rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;> simp [h1, h2]
    rw [heq] at hmem
    exact mexL_not_mem _ (e ▸ hmem)
  · intro w hw
    rw [e] at hw
    have hmem := mem_of_lt_mexL hw
    simp only [List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · split_ifs at h with g
      · exact ⟨_, _, Or.inl ⟨g.1, g.2, rfl, rfl⟩, (List.mem_singleton.1 h).symm⟩
      · simp at h
    · split_ifs at h with g
      · exact ⟨_, _, Or.inr (Or.inl ⟨g.1, g.2, rfl, rfl⟩), (List.mem_singleton.1 h).symm⟩
      · simp at h
    · split_ifs at h with g
      · exact ⟨_, _, Or.inr (Or.inr ⟨g.1, g.2, rfl, rfl⟩), (List.mem_singleton.1 h).symm⟩
      · simp at h

/-- **Main theorem (three-move game, `a ≤ b ≤ 2a`).** The game has a unique Sprague–Grundy function;
it is invariant under translation by `w₁ = (2a+b, a+2b)` on `y - x ≥ -2(b-a)`, and equals `Lr`
wherever neither `w₁` nor its mirror image fits. -/
theorem threeMove_main (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b G ∧
      (∀ x y, x ≤ y + 2 * (b - a) → G (x + (2 * a + b)) (y + (a + 2 * b)) = G x y) ∧
      (∀ x y, ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y) → ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y) →
        G x y = Lr a b x y) := by
  refine ⟨sg a b ha, ⟨sg_isSG a b ha, translation ha hab hb (sg_isSG a b ha),
    value_small ha hab hb (sg_isSG a b ha)⟩, ?_⟩
  rintro G ⟨hG, -, -⟩
  funext x y
  exact IsSG.unique ha hG (sg_isSG a b ha) x y

end ThreeMove
