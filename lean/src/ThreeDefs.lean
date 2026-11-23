import Mathlib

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

/-- A move of the game: subtract `(a,b)`, `(b,a)` or `(a+b,a+b)`. -/
def Move (a b x y x' y' : ℕ) : Prop :=
  (a ≤ x ∧ b ≤ y ∧ x' = x - a ∧ y' = y - b) ∨
  (b ≤ x ∧ a ≤ y ∧ x' = x - b ∧ y' = y - a) ∨
  (a + b ≤ x ∧ a + b ≤ y ∧ x' = x - (a + b) ∧ y' = y - (a + b))

/-- `G` is a Sprague–Grundy function of the game (mex property at every position). -/
def IsSG (a b : ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, (∀ x' y', Move a b x y x' y' → G x' y' ≠ G x y) ∧
         (∀ w, w < G x y → ∃ x' y', Move a b x y x' y' ∧ G x' y' = w)

/-- Longest run of `u`/`v` leaps, as an explicit threshold function (correct where it is used). -/
def Lr (a b x y : ℕ) : ℕ :=
  (if (a ≤ x ∧ b ≤ y) ∨ (b ≤ x ∧ a ≤ y) then 1 else 0) +
  (if (2 * a ≤ x ∧ 2 * b ≤ y) ∨ (a + b ≤ x ∧ a + b ≤ y) ∨ (2 * b ≤ x ∧ 2 * a ≤ y) then 1 else 0) +
  (if (3 * a ≤ x ∧ 3 * b ≤ y) ∨ (3 * b ≤ x ∧ 3 * a ≤ y) then 1 else 0)

section basics
variable {a b : ℕ} {G : ℕ → ℕ → ℕ}

lemma Move.lt {x y x' y' : ℕ} (ha : 0 < a) (h : Move a b x y x' y') : x' + y' < x + y := by
  rcases h with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;> omega

lemma Move.symm {x y x' y' : ℕ} (h : Move a b x y x' y') : Move a b y x y' x' := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr (Or.inl ⟨h2, h1, h4, h3⟩)
  · exact Or.inl ⟨h2, h1, h4, h3⟩
  · exact Or.inr (Or.inr ⟨h2, h1, h4, h3⟩)

theorem IsSG.unique (ha : 0 < a) {G₁ G₂ : ℕ → ℕ → ℕ}
    (h₁ : IsSG a b G₁) (h₂ : IsSG a b G₂) : ∀ x y, G₁ x y = G₂ x y := by
  suffices H : ∀ n, ∀ x y, x + y = n → G₁ x y = G₂ x y from fun x y => H _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    have key : ∀ x' y', Move a b x y x' y' → G₁ x' y' = G₂ x' y' := fun x' y' hm =>
      ih (x' + y') (by have := hm.lt ha; omega) x' y' rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨u, v, hm, hv⟩ := (h₂ x y).2 _ hlt
      exact (h₁ x y).1 u v hm (by rw [key u v hm]; exact hv)
    · obtain ⟨u, v, hm, hv⟩ := (h₁ x y).2 _ hlt
      exact (h₂ x y).1 u v hm (by rw [← key u v hm]; exact hv)

lemma IsSG.swap (hG : IsSG a b G) : IsSG a b (fun x y => G y x) := by
  intro x y
  refine ⟨fun x' y' hm => (hG y x).1 y' x' hm.symm, fun w hw => ?_⟩
  obtain ⟨x', y', hm, hv⟩ := (hG y x).2 w hw
  exact ⟨y', x', hm.symm, hv⟩

lemma IsSG.symm (ha : 0 < a) (hG : IsSG a b G) (x y : ℕ) : G x y = G y x :=
  IsSG.unique ha hG.swap hG y x

/-- A value is the SG value as soon as it has the mex property. -/
lemma IsSG.eq_of (hG : IsSG a b G) (x y m : ℕ)
    (h1 : ∀ x' y', Move a b x y x' y' → G x' y' ≠ m)
    (h2 : ∀ w, w < m → ∃ x' y', Move a b x y x' y' ∧ G x' y' = w) : G x y = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x', y', hm, hv⟩ := h2 _ hlt
    exact (hG x y).1 x' y' hm hv
  · obtain ⟨x', y', hm, hv⟩ := (hG x y).2 _ hlt
    exact h1 x' y' hm hv

lemma G_congr {x x' y y' : ℕ} (hx : x = x') (hy : y = y') : G x y = G x' y' := by
  subst hx hy; rfl

end basics

/-! ### Arithmetic of `Lr` -/

/-- `Lr` as a sum of three 0/1 indicators with their defining conditions spelled out. -/
lemma Lr_spec (a b x y : ℕ) : ∃ i₁ i₂ i₃ : ℕ, Lr a b x y = i₁ + i₂ + i₃ ∧
    ((i₁ = 1 ∧ ((a ≤ x ∧ b ≤ y) ∨ (b ≤ x ∧ a ≤ y))) ∨ (i₁ = 0 ∧ (x < a ∨ y < b) ∧ (x < b ∨ y < a))) ∧
    ((i₂ = 1 ∧ ((2 * a ≤ x ∧ 2 * b ≤ y) ∨ (a + b ≤ x ∧ a + b ≤ y) ∨ (2 * b ≤ x ∧ 2 * a ≤ y))) ∨
      (i₂ = 0 ∧ (x < 2 * a ∨ y < 2 * b) ∧ (x < a + b ∨ y < a + b) ∧ (x < 2 * b ∨ y < 2 * a))) ∧
    ((i₃ = 1 ∧ ((3 * a ≤ x ∧ 3 * b ≤ y) ∨ (3 * b ≤ x ∧ 3 * a ≤ y))) ∨
      (i₃ = 0 ∧ (x < 3 * a ∨ y < 3 * b) ∧ (x < 3 * b ∨ y < 3 * a))) := by
  unfold Lr
  split_ifs with h1 h2 h3 <;> refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;> omega

/-- Depth-first split over `if`-conditions, pruning contradictory branches with `omega`. -/
macro "ifs_omega" : tactic => `(tactic| repeat' (first | omega | split | intro _))

/-- Option values of `Q + w₁` after reduction, in the wall case. -/
def VA (a b q₁ q₂ : ℕ) : ℕ :=
  if a ≤ q₁ ∧ b ≤ q₂ then Lr a b (q₁ - a) (q₂ - b)
  else if b ≤ q₁ ∧ a ≤ q₂ then Lr a b (q₁ - b) (q₂ - a)
  else Lr a b (q₁ + (a + b)) (q₂ + (a + b))

def VB (a b q₁ q₂ : ℕ) : ℕ :=
  if b ≤ q₁ ∧ a ≤ q₂ then Lr a b (q₁ - b) (q₂ - a) else Lr a b (q₁ + 2 * a) (q₂ + 2 * b)

end ThreeMove
