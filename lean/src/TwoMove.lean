import GameProof.LeaperGeneral

/-!
# Nim-values of every two-move vector subtraction game on `ℕ²`

**Game.**  Fix moves `u = (a,b)` and `v = (c,d)` in `ℕ²`, both non-zero.  From `(x,y)` a player may
move to `(x,y) - u` or `(x,y) - v` provided the result stays in `ℕ²`; the player unable to move loses.
Larsson–Saha–Yokoo (TCS 2024) determined the *outcomes* (P/N) of all such games; here we determine
the *Sprague–Grundy values*.

**Theorem.**  Let `s = u + v`, let `k` be the largest integer with `k·s ≤ (x,y)` and put
`(x₀,y₀) = (x,y) - k·s`.  Let `m_u`, `m_v` be the number of times `u`, resp. `v`, can be subtracted
from `(x₀,y₀)`.  Then
* `G(x,y) = 0` if `m_u` and `m_v` are both even;
* `G(x,y) = 2` if one of them is odd and the other is even and positive;
* `G(x,y) = 1` otherwise.

**Proof idea.**  (1) Two-move periodicity `G(p + s) = G(p)` (Danai–Ellis–Thanatipanonda 2026,
Lemma 3.2), re-proved here.  (2) From `(x₀,y₀)` one can never use both moves (that would need
`(x₀,y₀) ≥ u + v`), so after the first move play is a forced chain: each option has value
`(m_w - 1) mod 2`, and `G(x₀,y₀)` is the mex of these.

The leaper results of `Leaper.lean` / `LeaperGeneral.lean` are the special case `v = (b,a)`
(`Φ_eq_Fgen`).
-/

namespace TwoMove

open Leaper (mex2 mex2_ne_left mex2_ne_right mex2_lt)

/-- `Move a b c d x y x' y'`: from `(x,y)` one may move to `(x',y')` using `u = (a,b)` or `v = (c,d)`. -/
def Move (a b c d x y x' y' : ℕ) : Prop :=
  (a ≤ x ∧ b ≤ y ∧ x' = x - a ∧ y' = y - b) ∨ (c ≤ x ∧ d ≤ y ∧ x' = x - c ∧ y' = y - d)

/-- `G` is a Sprague–Grundy function of the game (mex property at every position). -/
def IsSG (a b c d : ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, (∀ x' y', Move a b c d x y x' y' → G x' y' ≠ G x y) ∧
         (∀ w, w < G x y → ∃ x' y', Move a b c d x y x' y' ∧ G x' y' = w)

/-- Number of times the non-zero vector `(a,b)` can be subtracted from `(x,y)`. -/
def reps (a b x y : ℕ) : ℕ :=
  if a = 0 then y / b else if b = 0 then x / a else min (x / a) (y / b)

/-- Value at a position from which `u + v` cannot be subtracted. -/
def Ψ (a b c d x y : ℕ) : ℕ :=
  if reps a b x y % 2 = 1 ∨ reps c d x y % 2 = 1 then
    (if (0 < reps a b x y ∧ reps a b x y % 2 = 0) ∨ (0 < reps c d x y ∧ reps c d x y % 2 = 0)
      then 2 else 1)
  else 0

/-- The closed form: strip off as many copies of `u + v` as possible, then apply `Ψ`. -/
def Φ (a b c d x y : ℕ) : ℕ :=
  Ψ a b c d (x - reps (a + c) (b + d) x y * (a + c)) (y - reps (a + c) (b + d) x y * (b + d))

/-! ### `reps` -/

section reps
variable {a b x y : ℕ}

lemma reps_pos_iff (h : 0 < a + b) : 0 < reps a b x y ↔ a ≤ x ∧ b ≤ y := by
  unfold reps
  split_ifs with ha hb
  · subst ha; rw [Nat.div_pos_iff]; omega
  · subst hb; rw [Nat.div_pos_iff]; omega
  · rw [lt_min_iff, Nat.div_pos_iff, Nat.div_pos_iff]; omega

lemma reps_sub (h : 0 < a + b) (hx : a ≤ x) (hy : b ≤ y) :
    reps a b (x - a) (y - b) + 1 = reps a b x y := by
  unfold reps
  split_ifs with ha hb
  · subst ha; rw [Nat.div_eq_sub_div (by omega) hy]
  · subst hb; rw [Nat.div_eq_sub_div (by omega) hx]
  · rw [Nat.div_eq_sub_div (by omega) hx, Nat.div_eq_sub_div (by omega) hy]; omega

lemma reps_mul_le (h : 0 < a + b) : reps a b x y * a ≤ x ∧ reps a b x y * b ≤ y := by
  unfold reps
  split_ifs with ha hb
  · subst ha; exact ⟨by simp, Nat.div_mul_le_self y b⟩
  · subst hb; exact ⟨Nat.div_mul_le_self x a, by simp⟩
  · exact ⟨le_trans (Nat.mul_le_mul_right a (min_le_left _ _)) (Nat.div_mul_le_self x a),
           le_trans (Nat.mul_le_mul_right b (min_le_right _ _)) (Nat.div_mul_le_self y b)⟩

lemma reps_max (h : 0 < a + b) :
    ¬ ((reps a b x y + 1) * a ≤ x ∧ (reps a b x y + 1) * b ≤ y) := by
  unfold reps
  split_ifs with ha hb
  · subst ha
    have := Nat.lt_div_mul_add (a := y) (show 0 < b by omega)
    rw [add_one_mul, add_one_mul]; omega
  · subst hb
    have := Nat.lt_div_mul_add (a := x) (show 0 < a by omega)
    rw [add_one_mul, add_one_mul]; omega
  · have h1 := Nat.lt_div_mul_add (a := x) (show 0 < a by omega)
    have h2 := Nat.lt_div_mul_add (a := y) (show 0 < b by omega)
    rw [add_one_mul, add_one_mul]
    rcases min_choice (x / a) (y / b) with hm | hm <;> rw [hm] <;> omega

end reps

/-! ### Computable SG function (existence) -/

/-- A computable Sprague–Grundy function (well-founded recursion on `x + y`). -/
def sg (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) (x y : ℕ) : ℕ :=
  mex2 (if _h : a ≤ x ∧ b ≤ y then some (sg a b c d hu hv (x - a) (y - b)) else none)
       (if _h : c ≤ x ∧ d ≤ y then some (sg a b c d hu hv (x - c) (y - d)) else none)
termination_by x + y
decreasing_by all_goals omega

theorem sg_isSG (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) :
    IsSG a b c d (sg a b c d hu hv) := by
  intro x y
  have e : sg a b c d hu hv x y =
      mex2 (if _h : a ≤ x ∧ b ≤ y then some (sg a b c d hu hv (x - a) (y - b)) else none)
           (if _h : c ≤ x ∧ d ≤ y then some (sg a b c d hu hv (x - c) (y - d)) else none) := by
    rw [sg]
  refine ⟨?_, ?_⟩
  · rintro x' y' (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · rw [e, dif_pos (show a ≤ x ∧ b ≤ y from ⟨h1, h2⟩)]; exact (mex2_ne_left _ _).symm
    · rw [e, dif_pos (show c ≤ x ∧ d ≤ y from ⟨h1, h2⟩)]; exact (mex2_ne_right _ _).symm
  · intro w hw
    rw [e] at hw
    rcases mex2_lt hw with h1 | h1
    · split_ifs at h1 with hA
      · exact ⟨_, _, Or.inl ⟨hA.1, hA.2, rfl, rfl⟩, Option.some.inj h1⟩
    · split_ifs at h1 with hB
      · exact ⟨_, _, Or.inr ⟨hB.1, hB.2, rfl, rfl⟩, Option.some.inj h1⟩

/-! ### Local facts, uniqueness, symmetry in the two moves -/

variable {a b c d : ℕ} {G : ℕ → ℕ → ℕ}

lemma IsSG.facts (hG : IsSG a b c d G) (x y xa ya xb yb : ℕ)
    (hxa : xa = x - a) (hya : ya = y - b) (hxb : xb = x - c) (hyb : yb = y - d) :
    (a ≤ x → b ≤ y → G xa ya ≠ G x y) ∧
    (c ≤ x → d ≤ y → G xb yb ≠ G x y) ∧
    (0 < G x y → (a ≤ x ∧ b ≤ y ∧ G xa ya = 0) ∨ (c ≤ x ∧ d ≤ y ∧ G xb yb = 0)) ∧
    (1 < G x y → (a ≤ x ∧ b ≤ y ∧ G xa ya = 1) ∨ (c ≤ x ∧ d ≤ y ∧ G xb yb = 1)) ∧
    G x y ≤ 2 := by
  subst hxa hya hxb hyb
  refine ⟨fun h1 h2 => (hG x y).1 _ _ (Or.inl ⟨h1, h2, rfl, rfl⟩),
          fun h1 h2 => (hG x y).1 _ _ (Or.inr ⟨h1, h2, rfl, rfl⟩), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨u, v, hm, hv⟩ := (hG x y).2 0 h
    rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
    · exact Or.inl ⟨h1, h2, hv⟩
    · exact Or.inr ⟨h1, h2, hv⟩
  · intro h
    obtain ⟨u, v, hm, hv⟩ := (hG x y).2 1 h
    rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
    · exact Or.inl ⟨h1, h2, hv⟩
    · exact Or.inr ⟨h1, h2, hv⟩
  · by_contra h
    push_neg at h
    obtain ⟨u0, v0, h0, e0⟩ := (hG x y).2 0 (by omega)
    obtain ⟨u1, v1, h1, e1⟩ := (hG x y).2 1 (by omega)
    obtain ⟨u2, v2, h2, e2⟩ := (hG x y).2 2 (by omega)
    rcases h0 with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;>
    rcases h1 with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;>
    rcases h2 with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ <;> omega

theorem IsSG.unique (hu : 0 < a + b) (hv : 0 < c + d) {G₁ G₂ : ℕ → ℕ → ℕ}
    (h₁ : IsSG a b c d G₁) (h₂ : IsSG a b c d G₂) : ∀ x y, G₁ x y = G₂ x y := by
  suffices H : ∀ n, ∀ x y, x + y = n → G₁ x y = G₂ x y from fun x y => H _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    have key : ∀ x' y', Move a b c d x y x' y' → G₁ x' y' = G₂ x' y' := by
      intro x' y' hm
      refine ih (x' + y') ?_ x' y' rfl
      rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;> omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨u, v, hm, hv⟩ := (h₂ x y).2 _ hlt
      exact (h₁ x y).1 u v hm (by rw [key u v hm]; exact hv)
    · obtain ⟨u, v, hm, hv⟩ := (h₁ x y).2 _ hlt
      exact (h₂ x y).1 u v hm (by rw [← key u v hm]; exact hv)

/-- Swapping the roles of the two moves gives the same game. -/
lemma IsSG.swapMoves (hG : IsSG a b c d G) : IsSG c d a b G := by
  intro x y
  refine ⟨fun x' y' hm => (hG x y).1 x' y' (Or.comm.mp hm), fun w hw => ?_⟩
  obtain ⟨x', y', hm, hv⟩ := (hG x y).2 w hw
  exact ⟨x', y', Or.comm.mp hm, hv⟩

/-! ### Step 1: two-move periodicity `G(p + u + v) = G(p)` -/

lemma per01 (hG : IsSG a b c d G) (x y : ℕ) (h : G x y ≤ 1) :
    G (x + (a + c)) (y + (b + d)) = G x y := by
  -- X = (x,y), U = X+u, V = X+v, P = X+u+v, U' = U-v, V' = V-u
  obtain ⟨-, -, fX0, -, -⟩ := hG.facts x y (x - a) (y - b) (x - c) (y - d) rfl rfl rfl rfl
  obtain ⟨fU1, -, fU0, -, fU2⟩ :=
    hG.facts (x + a) (y + b) x y (x + a - c) (y + b - d) (by omega) (by omega) rfl rfl
  obtain ⟨-, fV1, fV0, -, fV2⟩ :=
    hG.facts (x + c) (y + d) (x + c - a) (y + d - b) x y rfl rfl (by omega) (by omega)
  obtain ⟨fPA, fPB, fP0, fP1, -⟩ := hG.facts (x + (a + c)) (y + (b + d)) (x + c) (y + d)
    (x + a) (y + b) (by omega) (by omega) (by omega) (by omega)
  have hUX : G x y ≠ G (x + a) (y + b) := fU1 (by omega) (by omega)
  have hVX : G x y ≠ G (x + c) (y + d) := fV1 (by omega) (by omega)
  have hPV : G (x + c) (y + d) ≠ G (x + (a + c)) (y + (b + d)) := fPA (by omega) (by omega)
  have hPU : G (x + a) (y + b) ≠ G (x + (a + c)) (y + (b + d)) := fPB (by omega) (by omega)
  rcases Nat.eq_zero_or_pos (G x y) with h0 | h1
  · have : ¬ 0 < G (x + (a + c)) (y + (b + d)) := by
      intro hpos
      rcases fP0 hpos with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega
    omega
  · have hx1 : G x y = 1 := by omega
    have key : G (x + a) (y + b) = 0 ∨ G (x + c) (y + d) = 0 := by
      by_contra hc
      push_neg at hc
      have hU' : c ≤ x + a ∧ d ≤ y + b ∧ G (x + a - c) (y + b - d) = 0 := by
        rcases fU0 (by omega) with ⟨-, -, e⟩ | e
        · omega
        · exact e
      have hV' : a ≤ x + c ∧ b ≤ y + d ∧ G (x + c - a) (y + d - b) = 0 := by
        rcases fV0 (by omega) with e | ⟨-, -, e⟩
        · exact e
        · omega
      obtain ⟨fU'A, -, -, -, -⟩ := hG.facts (x + a - c) (y + b - d) (x - c) (y - d)
        (x + a - c - c) (y + b - d - d) (by omega) (by omega) rfl rfl
      obtain ⟨-, fV'B, -, -, -⟩ := hG.facts (x + c - a) (y + d - b) (x + c - a - a)
        (y + d - b - b) (x - a) (y - b) rfl rfl (by omega) (by omega)
      rcases fX0 (by omega) with ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩
      · exact fV'B (by omega) (by omega) (by omega)
      · exact fU'A (by omega) (by omega) (by omega)
    have hP1 : ¬ 1 < G (x + (a + c)) (y + (b + d)) := by
      intro hlt
      rcases fP1 hlt with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega
    omega

lemma per (hG : IsSG a b c d G) (x y : ℕ) : G (x + (a + c)) (y + (b + d)) = G x y := by
  have fX := hG.facts x y (x - a) (y - b) (x - c) (y - d) rfl rfl rfl rfl
  rcases Nat.lt_or_ge (G x y) 2 with h | h
  · exact per01 hG x y (by omega)
  · have hA : a ≤ x ∧ b ≤ y := by omega
    have hB : c ≤ x ∧ d ≤ y := by omega
    have pA := per01 hG (x - a) (y - b) (by omega)
    have pB := per01 hG (x - c) (y - d) (by omega)
    rw [show x - a + (a + c) = x + c by omega, show y - b + (b + d) = y + d by omega] at pA
    rw [show x - c + (a + c) = x + a by omega, show y - d + (b + d) = y + b by omega] at pB
    have fP := hG.facts (x + (a + c)) (y + (b + d)) (x + c) (y + d) (x + a) (y + b)
      (by omega) (by omega) (by omega) (by omega)
    omega

lemma per_iter (hG : IsSG a b c d G) (x y k : ℕ) :
    G (x + k * (a + c)) (y + k * (b + d)) = G x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x + (k + 1) * (a + c) = (x + k * (a + c)) + (a + c) by ring,
      show y + (k + 1) * (b + d) = (y + k * (b + d)) + (b + d) by ring, per hG, ih]

/-! ### Step 2: forced chains -/

/-- If `v` is not available, play is a forced chain of `u`-moves. -/
lemma chain (hu : 0 < a + b) (hG : IsSG a b c d G) :
    ∀ n x y, x + y = n → ¬ (c ≤ x ∧ d ≤ y) → G x y = reps a b x y % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn hv
    have fX := hG.facts x y (x - a) (y - b) (x - c) (y - d) rfl rfl rfl rfl
    by_cases hA : a ≤ x ∧ b ≤ y
    · have ih' := ih (x - a + (y - b)) (by omega) (x - a) (y - b) rfl (by omega)
      have hr := reps_sub hu hA.1 hA.2
      omega
    · have h0 : reps a b x y = 0 := by
        by_contra hne
        exact hA ((reps_pos_iff hu).1 (Nat.pos_of_ne_zero hne))
      rw [h0]; omega

/-- At a position from which `u + v` cannot be subtracted, the value is `Ψ`. -/
lemma strip (hu : 0 < a + b) (hv : 0 < c + d) (hG : IsSG a b c d G) (x y : ℕ)
    (hs : ¬ (a + c ≤ x ∧ b + d ≤ y)) : G x y = Ψ a b c d x y := by
  obtain ⟨fA, fB, f0, f1, f2⟩ := hG.facts x y (x - a) (y - b) (x - c) (y - d) rfl rfl rfl rfl
  have pu := reps_pos_iff (x := x) (y := y) hu
  have pv := reps_pos_iff (a := c) (b := d) (x := x) (y := y) hv
  have vu : a ≤ x → b ≤ y → G (x - a) (y - b) = (reps a b x y - 1) % 2 := by
    intro h1 h2
    have hr := reps_sub hu h1 h2
    rw [chain hu hG _ (x - a) (y - b) rfl (by omega)]; omega
  have vv : c ≤ x → d ≤ y → G (x - c) (y - d) = (reps c d x y - 1) % 2 := by
    intro h1 h2
    have hr := reps_sub hv h1 h2
    rw [chain hv hG.swapMoves _ (x - c) (y - d) rfl (by omega)]; omega
  have pu1 := pu.1; have pu2 := pu.2; have pv1 := pv.1; have pv2 := pv.2
  unfold Ψ
  split_ifs <;> omega

/-! ### Main theorems -/

/-- Every SG function of the game equals the closed form `Φ`. -/
theorem sg_eq_Φ (hu : 0 < a + b) (hv : 0 < c + d) (hG : IsSG a b c d G) (x y : ℕ) :
    G x y = Φ a b c d x y := by
  have hs : 0 < a + c + (b + d) := by omega
  obtain ⟨h1, h2⟩ := reps_mul_le (a := a + c) (b := b + d) (x := x) (y := y) hs
  have hmax := reps_max (a := a + c) (b := b + d) (x := x) (y := y) hs
  show G x y = Ψ a b c d (x - reps (a + c) (b + d) x y * (a + c))
    (y - reps (a + c) (b + d) x y * (b + d))
  generalize reps (a + c) (b + d) x y = k at h1 h2 hmax ⊢
  have e := per_iter hG (x - k * (a + c)) (y - k * (b + d)) k
  rw [show x - k * (a + c) + k * (a + c) = x by omega,
    show y - k * (b + d) + k * (b + d) = y by omega] at e
  rw [e]
  apply strip hu hv hG
  rw [add_one_mul, add_one_mul] at hmax
  omega

/-- **Main theorem.**  For non-zero moves `u = (a,b)`, `v = (c,d)`, the two-move vector subtraction
game has a unique Sprague–Grundy function, and it is the closed form `Φ`. -/
theorem twoMove_sg (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b c d G ∧ ∀ x y, G x y = Φ a b c d x y := by
  refine ⟨sg a b c d hu hv, ⟨sg_isSG a b c d hu hv, sg_eq_Φ hu hv (sg_isSG a b c d hu hv)⟩, ?_⟩
  rintro G ⟨hG, -⟩
  funext x y
  exact IsSG.unique hu hv hG (sg_isSG a b c d hu hv) x y

theorem Φ_isSG (hu : 0 < a + b) (hv : 0 < c + d) : IsSG a b c d (Φ a b c d) := by
  have e : sg a b c d hu hv = Φ a b c d := funext fun x => funext fun y =>
    sg_eq_Φ hu hv (sg_isSG a b c d hu hv) x y
  rw [← e]; exact sg_isSG a b c d hu hv

/-- The leaper game of `Leaper.lean` is the two-move game with `v = (b,a)` ... -/
theorem leaper_isSG_iff (a b : ℕ) (G : ℕ → ℕ → ℕ) : Leaper.IsSG a b G ↔ IsSG a b b a G :=
  Iff.rfl

/-- ... so the general two-move formula specializes to the leaper formula. -/
theorem Φ_eq_Fgen (ha : 0 < a) (hab : a ≤ b) (x y : ℕ) : Φ a b b a x y = Leaper.Fgen a b x y :=
  (sg_eq_Φ (by omega) (by omega) ((leaper_isSG_iff a b _).1 (Leaper.Fgen_isSG ha hab)) x y).symm

end TwoMove
