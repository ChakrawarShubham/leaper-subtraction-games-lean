import GameProof.TwoMove

/-!
# Nim-values of every two-move vector subtraction game, in any dimension

**Game.**  Fix a finite index type `ι` (the coordinates; `ι = Fin n` gives `ℕⁿ`) and two non-zero
moves `u v : ι → ℕ`.  From a position `x : ι → ℕ` a player may move to `x - u` if `u ≤ x`
(coordinatewise) or to `x - v` if `v ≤ x`; the player unable to move loses.

**Theorem** (`vecTwoMove_sg`).  Let `s = u + v`, let `k` be the largest integer with `k·s ≤ x`,
`x₀ = x - k·s`, and let `m_u`, `m_v` be the number of times `u`, resp. `v`, can be subtracted from
`x₀`.  Then `G(x) = 0` if `m_u, m_v` are both even; `2` if one is odd and the other even and
positive; `1` otherwise.

This is the same statement as `TwoMove.twoMove_sg` (the case `ι = Fin 2`), with the same proof:
two-move periodicity `G(x + s) = G(x)` (Danai–Ellis–Thanatipanonda 2026, Lemma 3.2) and forced
chains once `s` no longer fits.  Coordinate arithmetic is done pointwise.
-/

namespace VecTwoMove

open Leaper (mex2 mex2_ne_left mex2_ne_right mex2_lt)

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι]

/-- `Move u v x x'`: from `x` one may move to `x'` using `u` or `v`. -/
def Move (u v x x' : ι → ℕ) : Prop := (u ≤ x ∧ x' = x - u) ∨ (v ≤ x ∧ x' = x - v)

/-- `G` is a Sprague–Grundy function of the game (mex property at every position). -/
def IsSG (u v : ι → ℕ) (G : (ι → ℕ) → ℕ) : Prop :=
  ∀ x, (∀ x', Move u v x x' → G x' ≠ G x) ∧ (∀ w, w < G x → ∃ x', Move u v x x' ∧ G x' = w)

/-- Sum of the coordinates (termination measure). -/
def size (x : ι → ℕ) : ℕ := ∑ i, x i

/-- The vector `k·w`. -/
def mulv (k : ℕ) (w : ι → ℕ) : ι → ℕ := fun i => k * w i

/-- Number of times the non-zero vector `w` can be subtracted from `x`. -/
def reps (w x : ι → ℕ) : ℕ := Nat.findGreatest (fun k => mulv k w ≤ x) (size x)

/-- Value from the two counts, at a position from which `u + v` cannot be subtracted. -/
def Ψ (m n : ℕ) : ℕ :=
  if m % 2 = 1 ∨ n % 2 = 1 then (if (0 < m ∧ m % 2 = 0) ∨ (0 < n ∧ n % 2 = 0) then 2 else 1) else 0

/-- What is left after stripping as many copies of `u + v` as possible. -/
def base (u v x : ι → ℕ) : ι → ℕ := x - mulv (reps (u + v) x) (u + v)

/-- The closed form. -/
def Φ (u v x : ι → ℕ) : ℕ := Ψ (reps u (base u v x)) (reps v (base u v x))

/-! ### Pointwise vector facts -/

section vec
variable {x y a b X : ι → ℕ}

lemma le_at (h : x ≤ y) (i : ι) : x i ≤ y i := Pi.le_def.mp h i

lemma exists_ne_zero (h : a ≠ 0) : ∃ i, a i ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact h (funext hc)

lemma add_ne_zero_left (h : a ≠ 0) : a + b ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero h
  intro e
  have := congrFun e i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  omega

lemma size_sub_lt (ha : a ≠ 0) (h : a ≤ x) : size (x - a) < size x := by
  obtain ⟨i, hi⟩ := exists_ne_zero ha
  unfold size
  apply Finset.sum_lt_sum
  · intro j _; simp only [Pi.sub_apply]; omega
  · exact ⟨i, Finset.mem_univ _, by have := le_at h i; simp only [Pi.sub_apply]; omega⟩

lemma v_add_sub (X a : ι → ℕ) : X + a - a = X := by
  funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_le_add (X a : ι → ℕ) : a ≤ X + a :=
  Pi.le_def.mpr fun i => by simp only [Pi.add_apply]; omega

lemma v_le_add2l (X a b : ι → ℕ) : a ≤ X + (a + b) :=
  Pi.le_def.mpr fun i => by simp only [Pi.add_apply]; omega

lemma v_le_add2r (X a b : ι → ℕ) : b ≤ X + (a + b) :=
  Pi.le_def.mpr fun i => by simp only [Pi.add_apply]; omega

lemma v_add2_subl (X a b : ι → ℕ) : X + (a + b) - a = X + b := by
  funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_add2_subr (X a b : ι → ℕ) : X + (a + b) - b = X + a := by
  funext i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_le_swap (h : a ≤ X) : b ≤ X + b - a :=
  Pi.le_def.mpr fun i => by have := le_at h i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_swap_sub (h : a ≤ X) : X + b - a - b = X - a := by
  funext i; have := le_at h i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_sub_add_l (h : a ≤ X) : X - a + (a + b) = X + b := by
  funext i; have := le_at h i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_sub_add_r (h : b ≤ X) : X - b + (a + b) = X + a := by
  funext i; have := le_at h i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma v_le_of_le_sub (h : b ≤ X - a) : b ≤ X :=
  Pi.le_def.mpr fun i => by have := le_at h i; simp only [Pi.sub_apply] at this; omega

lemma v_add_le_of_le_sub (h1 : a ≤ X) (h2 : b ≤ X - a) : a + b ≤ X :=
  Pi.le_def.mpr fun i => by
    have := le_at h1 i; have := le_at h2 i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega

lemma v_sub_add_cancel (h : a ≤ X) : X - a + a = X := by
  funext i; have := le_at h i; simp only [Pi.add_apply, Pi.sub_apply]; omega

lemma mulv_zero (w : ι → ℕ) : mulv 0 w = 0 := by funext i; simp [mulv]

lemma mulv_succ (k : ℕ) (w : ι → ℕ) : mulv (k + 1) w = mulv k w + w := by
  funext i; simp only [mulv, Pi.add_apply]; ring

lemma mulv_one (w : ι → ℕ) : mulv 1 w = w := by funext i; simp [mulv]

lemma mulv_mono {j k : ℕ} {w : ι → ℕ} (hjk : j ≤ k) (h : mulv k w ≤ x) : mulv j w ≤ x :=
  Pi.le_def.mpr fun i => le_trans (Nat.mul_le_mul_right (w i) hjk) (le_at h i)

end vec

/-! ### `reps` -/

section reps
variable {w x : ι → ℕ}

lemma feasible_le (hw : w ≠ 0) {k : ℕ} (h : mulv k w ≤ x) : k ≤ size x := by
  obtain ⟨i, hi⟩ := exists_ne_zero hw
  have h1 : k * w i ≤ x i := le_at h i
  have h2 : x i ≤ size x := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  have h3 : k ≤ k * w i := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * w i := Nat.mul_le_mul_left k (Nat.one_le_iff_ne_zero.mpr hi)
  omega

lemma reps_spec : mulv (reps w x) w ≤ x := by
  have h0 : mulv 0 w ≤ x := by rw [mulv_zero]; exact Pi.le_def.mpr fun i => Nat.zero_le _
  exact Nat.findGreatest_spec (P := fun k => mulv k w ≤ x) (m := 0) (Nat.zero_le _) h0

lemma reps_max (hw : w ≠ 0) : ¬ mulv (reps w x + 1) w ≤ x := fun h =>
  Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (feasible_le hw h) h

lemma reps_eq (hw : w ≠ 0) {k : ℕ} (h1 : mulv k w ≤ x) (h2 : ¬ mulv (k + 1) w ≤ x) :
    reps w x = k := by
  rcases lt_trichotomy (reps w x) k with h | h | h
  · exact absurd (mulv_mono h h1) (reps_max hw)
  · exact h
  · exact absurd (mulv_mono h reps_spec) h2

lemma reps_sub (hw : w ≠ 0) (h : w ≤ x) : reps w (x - w) + 1 = reps w x := by
  have s1 : mulv (reps w (x - w)) w ≤ x - w := reps_spec
  have s2 : ¬ mulv (reps w (x - w) + 1) w ≤ x - w := reps_max hw
  symm
  apply reps_eq hw
  · rw [mulv_succ]
    exact Pi.le_def.mpr fun i => by
      have := le_at s1 i; have := le_at h i
      simp only [Pi.add_apply, Pi.sub_apply] at *; omega
  · intro h3
    apply s2
    rw [mulv_succ, mulv_succ] at h3
    rw [mulv_succ]
    exact Pi.le_def.mpr fun i => by
      have := le_at h3 i; have := le_at h i
      simp only [Pi.add_apply, Pi.sub_apply] at *; omega

lemma reps_zero (hw : w ≠ 0) (h : ¬ w ≤ x) : reps w x = 0 :=
  reps_eq hw (by rw [mulv_zero]; exact Pi.le_def.mpr fun i => Nat.zero_le _)
    (by rw [zero_add, mulv_one]; exact h)

lemma reps_pos_iff (hw : w ≠ 0) : 0 < reps w x ↔ w ≤ x := by
  constructor
  · intro h
    have := mulv_mono (show 1 ≤ reps w x from h) reps_spec
    rwa [mulv_one] at this
  · intro h
    have := reps_sub hw h
    omega

end reps

/-! ### Computable SG function (existence) -/

/-- A Sprague–Grundy function, by well-founded recursion on the coordinate sum. -/
def sg (u v : ι → ℕ) (hu : u ≠ 0) (hv : v ≠ 0) (x : ι → ℕ) : ℕ :=
  mex2 (if _h : u ≤ x then some (sg u v hu hv (x - u)) else none)
       (if _h : v ≤ x then some (sg u v hu hv (x - v)) else none)
termination_by size x
decreasing_by
  all_goals first
    | exact size_sub_lt hu (by assumption)
    | exact size_sub_lt hv (by assumption)

theorem sg_isSG (u v : ι → ℕ) (hu : u ≠ 0) (hv : v ≠ 0) : IsSG u v (sg u v hu hv) := by
  intro x
  have e : sg u v hu hv x =
      mex2 (if _h : u ≤ x then some (sg u v hu hv (x - u)) else none)
           (if _h : v ≤ x then some (sg u v hu hv (x - v)) else none) := by
    rw [sg]
  refine ⟨?_, ?_⟩
  · rintro x' (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · rw [e, dif_pos h1]; exact (mex2_ne_left _ _).symm
    · rw [e, dif_pos h1]; exact (mex2_ne_right _ _).symm
  · intro w hw
    rw [e] at hw
    rcases mex2_lt hw with h1 | h1
    · split_ifs at h1 with hA
      exact ⟨_, Or.inl ⟨hA, rfl⟩, Option.some.inj h1⟩
    · split_ifs at h1 with hB
      exact ⟨_, Or.inr ⟨hB, rfl⟩, Option.some.inj h1⟩

/-! ### Local facts, uniqueness, symmetry in the two moves -/

variable {u v : ι → ℕ} {G : (ι → ℕ) → ℕ}

lemma ne_u (hG : IsSG u v G) {x : ι → ℕ} (h : u ≤ x) : G (x - u) ≠ G x :=
  (hG x).1 _ (Or.inl ⟨h, rfl⟩)

lemma ne_v (hG : IsSG u v G) {x : ι → ℕ} (h : v ≤ x) : G (x - v) ≠ G x :=
  (hG x).1 _ (Or.inr ⟨h, rfl⟩)

lemma ex_val (hG : IsSG u v G) (x : ι → ℕ) (w : ℕ) (hw : w < G x) :
    (u ≤ x ∧ G (x - u) = w) ∨ (v ≤ x ∧ G (x - v) = w) := by
  obtain ⟨x', hm, e⟩ := (hG x).2 w hw
  rcases hm with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact Or.inl ⟨h1, e⟩
  · exact Or.inr ⟨h1, e⟩

lemma le2 (hG : IsSG u v G) (x : ι → ℕ) : G x ≤ 2 := by
  by_contra h
  push_neg at h
  rcases ex_val hG x 0 (by omega) with ⟨-, e0⟩ | ⟨-, e0⟩ <;>
  rcases ex_val hG x 1 (by omega) with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
  rcases ex_val hG x 2 (by omega) with ⟨-, e2⟩ | ⟨-, e2⟩ <;> omega

theorem IsSG.unique (hu : u ≠ 0) (hv : v ≠ 0) {G₁ G₂ : (ι → ℕ) → ℕ}
    (h₁ : IsSG u v G₁) (h₂ : IsSG u v G₂) : ∀ x, G₁ x = G₂ x := by
  suffices H : ∀ n, ∀ x, size x = n → G₁ x = G₂ x from fun x => H _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn
    have key : ∀ x', Move u v x x' → G₁ x' = G₂ x' := by
      intro x' hm
      refine ih (size x') ?_ x' rfl
      rcases hm with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · rw [← hn]; exact size_sub_lt hu h1
      · rw [← hn]; exact size_sub_lt hv h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨x', hm, e⟩ := (h₂ x).2 _ hlt
      exact (h₁ x).1 x' hm (by rw [key x' hm]; exact e)
    · obtain ⟨x', hm, e⟩ := (h₁ x).2 _ hlt
      exact (h₂ x).1 x' hm (by rw [← key x' hm]; exact e)

lemma IsSG.swapMoves (hG : IsSG u v G) : IsSG v u G := by
  intro x
  refine ⟨fun x' hm => (hG x).1 x' (Or.comm.mp hm), fun w hw => ?_⟩
  obtain ⟨x', hm, e⟩ := (hG x).2 w hw
  exact ⟨x', Or.comm.mp hm, e⟩

/-! ### Step 1: two-move periodicity `G(x + u + v) = G(x)` -/

lemma per01 (hG : IsSG u v G) (X : ι → ℕ) (h : G X ≤ 1) : G (X + (u + v)) = G X := by
  have hUX : G X ≠ G (X + u) := by
    have := ne_u hG (v_le_add X u); rwa [v_add_sub] at this
  have hVX : G X ≠ G (X + v) := by
    have := ne_v hG (v_le_add X v); rwa [v_add_sub] at this
  have hPV : G (X + v) ≠ G (X + (u + v)) := by
    have := ne_u hG (v_le_add2l X u v); rwa [v_add2_subl] at this
  have hPU : G (X + u) ≠ G (X + (u + v)) := by
    have := ne_v hG (v_le_add2r X u v); rwa [v_add2_subr] at this
  have hP0 : 0 < G (X + (u + v)) → G (X + v) = 0 ∨ G (X + u) = 0 := by
    intro hp
    rcases ex_val hG (X + (u + v)) 0 hp with ⟨-, e⟩ | ⟨-, e⟩
    · rw [v_add2_subl] at e; exact Or.inl e
    · rw [v_add2_subr] at e; exact Or.inr e
  have hP1 : 1 < G (X + (u + v)) → G (X + v) = 1 ∨ G (X + u) = 1 := by
    intro hp
    rcases ex_val hG (X + (u + v)) 1 hp with ⟨-, e⟩ | ⟨-, e⟩
    · rw [v_add2_subl] at e; exact Or.inl e
    · rw [v_add2_subr] at e; exact Or.inr e
  rcases Nat.eq_zero_or_pos (G X) with h0 | hpos
  · omega
  · have hx1 : G X = 1 := by omega
    have key : G (X + u) = 0 ∨ G (X + v) = 0 := by
      by_contra hc
      push_neg at hc
      -- `X + u` has value > 0, and its `u`-option `X` has value 1, so its `v`-option has value 0
      have hU' : v ≤ X + u ∧ G (X + u - v) = 0 := by
        rcases ex_val hG (X + u) 0 (by omega) with ⟨-, e⟩ | e
        · rw [v_add_sub] at e; omega
        · exact e
      have hV' : u ≤ X + v ∧ G (X + v - u) = 0 := by
        rcases ex_val hG (X + v) 0 (by omega) with e | ⟨-, e⟩
        · exact e
        · rw [v_add_sub] at e; omega
      rcases ex_val hG X 0 (by omega) with ⟨hA, e⟩ | ⟨hB, e⟩
      · -- `X + v - u` has the `v`-option `X - u`, both of value 0
        have := ne_v hG (v_le_swap (b := v) hA)
        rw [v_swap_sub hA] at this
        omega
      · have := ne_u hG (v_le_swap (b := u) hB)
        rw [v_swap_sub hB] at this
        omega
    omega

lemma per (hG : IsSG u v G) (X : ι → ℕ) : G (X + (u + v)) = G X := by
  rcases Nat.lt_or_ge (G X) 2 with h | h
  · exact per01 hG X (by omega)
  · have h2 := le2 hG X
    have hPV : G (X + v) ≠ G (X + (u + v)) := by
      have := ne_u hG (v_le_add2l X u v); rwa [v_add2_subl] at this
    have hPU : G (X + u) ≠ G (X + (u + v)) := by
      have := ne_v hG (v_le_add2r X u v); rwa [v_add2_subr] at this
    have hP2 := le2 hG (X + (u + v))
    rcases ex_val hG X 0 (by omega) with ⟨hA, e0⟩ | ⟨hB, e0⟩ <;>
    rcases ex_val hG X 1 (by omega) with ⟨hA', e1⟩ | ⟨hB', e1⟩
    · omega
    · have pA := per01 hG (X - u) (by omega)
      have pB := per01 hG (X - v) (by omega)
      rw [v_sub_add_l hA] at pA
      rw [v_sub_add_r hB'] at pB
      omega
    · have pA := per01 hG (X - u) (by omega)
      have pB := per01 hG (X - v) (by omega)
      rw [v_sub_add_l hA'] at pA
      rw [v_sub_add_r hB] at pB
      omega
    · omega

lemma per_iter (hG : IsSG u v G) (X : ι → ℕ) (k : ℕ) : G (X + mulv k (u + v)) = G X := by
  induction k with
  | zero => rw [mulv_zero, add_zero]
  | succ k ih => rw [mulv_succ, ← add_assoc, per hG, ih]

/-! ### Step 2: forced chains -/

lemma chain (hu : u ≠ 0) (hG : IsSG u v G) :
    ∀ n x, size x = n → ¬ v ≤ x → G x = reps u x % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hnv
    have e0 : 0 < G x → u ≤ x ∧ G (x - u) = 0 := fun hp => by
      rcases ex_val hG x 0 hp with e | ⟨hB, -⟩
      · exact e
      · exact absurd hB hnv
    have e1 : 1 < G x → u ≤ x ∧ G (x - u) = 1 := fun hp => by
      rcases ex_val hG x 1 hp with e | ⟨hB, -⟩
      · exact e
      · exact absurd hB hnv
    by_cases hA : u ≤ x
    · have ih' := ih (size (x - u)) (hn ▸ size_sub_lt hu hA) (x - u) rfl
        (fun h => hnv (v_le_of_le_sub h))
      have hr := reps_sub hu hA
      have hne := ne_u hG hA
      simp only [hA, true_and] at e0 e1
      omega
    · rw [reps_zero hu hA]
      have : ¬ 0 < G x := fun hp => hA (e0 hp).1
      omega

/-- At a position from which `u + v` cannot be subtracted, the value is `Ψ`. -/
lemma strip (hu : u ≠ 0) (hv : v ≠ 0) (hG : IsSG u v G) (x : ι → ℕ) (hs : ¬ u + v ≤ x) :
    G x = Ψ (reps u x) (reps v x) := by
  have pu := reps_pos_iff (x := x) hu
  have pv := reps_pos_iff (x := x) hv
  have vu : u ≤ x → G (x - u) = (reps u x - 1) % 2 := by
    intro h
    have hr := reps_sub hu h
    rw [chain hu hG _ (x - u) rfl (fun h2 => hs (v_add_le_of_le_sub h h2))]
    omega
  have vv : v ≤ x → G (x - v) = (reps v x - 1) % 2 := by
    intro h
    have hr := reps_sub hv h
    rw [chain hv hG.swapMoves _ (x - v) rfl
      (fun h2 => hs (by rw [add_comm]; exact v_add_le_of_le_sub h h2))]
    omega
  have nu : u ≤ x → G (x - u) ≠ G x := fun h => ne_u hG h
  have nv : v ≤ x → G (x - v) ≠ G x := fun h => ne_v hG h
  have e0 := ex_val hG x 0
  have e1 := ex_val hG x 1
  have l2 := le2 hG x
  rw [← pu] at vu nu e0 e1
  rw [← pv] at vv nv e0 e1
  unfold Ψ
  split_ifs <;> omega

/-! ### Main theorems -/

theorem sg_eq_Φ (hu : u ≠ 0) (hv : v ≠ 0) (hG : IsSG u v G) (x : ι → ℕ) : G x = Φ u v x := by
  have hs : u + v ≠ 0 := add_ne_zero_left hu
  have h1 : mulv (reps (u + v) x) (u + v) ≤ x := reps_spec
  have hmax := reps_max (x := x) hs
  have e := per_iter hG (x - mulv (reps (u + v) x) (u + v)) (reps (u + v) x)
  rw [v_sub_add_cancel h1] at e
  rw [e]
  show G (base u v x) = Ψ (reps u (base u v x)) (reps v (base u v x))
  apply strip hu hv hG
  intro h2
  apply hmax
  rw [mulv_succ]
  exact v_add_le_of_le_sub h1 h2

/-- **Main theorem.**  For non-zero moves `u, v ∈ ℕ^ι` (`ι` finite), the two-move vector
subtraction game has a unique Sprague–Grundy function, and it is the closed form `Φ`. -/
theorem vecTwoMove_sg (u v : ι → ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃! G : (ι → ℕ) → ℕ, IsSG u v G ∧ ∀ x, G x = Φ u v x := by
  refine ⟨sg u v hu hv, ⟨sg_isSG u v hu hv, sg_eq_Φ hu hv (sg_isSG u v hu hv)⟩, ?_⟩
  rintro G ⟨hG, -⟩
  funext x
  exact IsSG.unique hu hv hG (sg_isSG u v hu hv) x

theorem Φ_isSG (hu : u ≠ 0) (hv : v ≠ 0) : IsSG u v (Φ u v) := by
  have e : sg u v hu hv = Φ u v := funext fun x => sg_eq_Φ hu hv (sg_isSG u v hu hv) x
  rw [← e]; exact sg_isSG u v hu hv

/-! ### The case `ι = Fin 2` is `TwoMove` -/

lemma le_fin2 {z : Fin 2 → ℕ} {a b : ℕ} : ![a, b] ≤ z ↔ a ≤ z 0 ∧ b ≤ z 1 := by
  constructor
  · intro h; exact ⟨le_at h 0, le_at h 1⟩
  · rintro ⟨h0, h1⟩
    exact Pi.le_def.mpr fun i => by fin_cases i <;> simpa

theorem isSG_fin2 (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) :
    IsSG ![a, b] ![c, d] (fun z => TwoMove.Φ a b c d (z 0) (z 1)) := by
  intro z
  have hT := TwoMove.Φ_isSG (a := a) (b := b) (c := c) (d := d) hu hv (z 0) (z 1)
  refine ⟨?_, ?_⟩
  · rintro z' (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · rw [le_fin2] at h
      exact hT.1 _ _ (Or.inl ⟨h.1, h.2, rfl, rfl⟩)
    · rw [le_fin2] at h
      exact hT.1 _ _ (Or.inr ⟨h.1, h.2, rfl, rfl⟩)
  · intro w hw
    obtain ⟨x', y', hm, e⟩ := hT.2 w hw
    rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
    · exact ⟨z - ![a, b], Or.inl ⟨le_fin2.mpr ⟨h1, h2⟩, rfl⟩, e⟩
    · exact ⟨z - ![c, d], Or.inr ⟨le_fin2.mpr ⟨h1, h2⟩, rfl⟩, e⟩

/-- In dimension 2 the general closed form is the one of `TwoMove`. -/
theorem Φ_fin2 (a b c d : ℕ) (hu : 0 < a + b) (hv : 0 < c + d) (x y : ℕ) :
    Φ ![a, b] ![c, d] ![x, y] = TwoMove.Φ a b c d x y := by
  have hne : ∀ p q : ℕ, 0 < p + q → (![p, q] : Fin 2 → ℕ) ≠ 0 := by
    intro p q hpq h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    omega
  exact (sg_eq_Φ (hne a b hu) (hne c d hv) (isSG_fin2 a b c d hu hv) ![x, y]).symm

end VecTwoMove
