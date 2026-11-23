import GameProof.Leaper

/-!
# The two-move `(a,b)`-leaper game: general closed form and the band-width law

Same game as in `GameProof/Leaper.lean`: from `(x,y)` move to `(x-a,y-b)` or `(x-b,y-a)`
(coordinates stay `≥ 0`); the player unable to move loses.  Here `1 ≤ a ≤ b` is arbitrary
(the earlier file needed `b ≤ 2a`).

**Theorem (general closed form).**  For `x ≤ y`, let `p = a+b`, `r = x mod p`,
`Y = r + (y - x)`.  Then
* if `r < b`:  `G(x,y) = min(⌊r/a⌋, ⌊Y/b⌋) mod 2`;
* if `r ≥ b`:  `G(x,y) = 1 + (min(⌊(r-a)/a⌋, ⌊(Y-b)/b⌋) mod 2)`.
(`G` is symmetric, which covers `x ≥ y`.)

**Theorem (band-width law).**  For `1 ≤ a < b` let `D₀ = (b-a)·⌈b/a⌉`.  If `|x-y| ≥ D₀`, the value
equals the Sprague–Grundy value `g(min x y)` of the one-heap subtraction game `{a,b}`; and this
is sharp: some position with `|x-y| = D₀ - 1` has `G(x,y) ≠ g(min x y)`.

Proof route: (1) two-move periodicity `G(x+p, y+p) = G(x,y)` (cf. Danai–Ellis–Thanatipanonda,
arXiv:2602.14325, Lemma 3.2; re-proved here for this ruleset), (2) the strip `x < b`, where only
the `(-a,-b)` leap is ever available, (3) the strip `b ≤ x < a+b`, where the `(-b,-a)` leap
reaches a dead position.  Existence of SG functions is shown by an explicit computable
definition (`sg`, `sg1`) by well-founded recursion.
-/

namespace Leaper

/-! ### A mex for at most two optional values, and computable SG functions -/

/-- `mex` of the (at most two) values present in `o₁, o₂`. -/
def mex2 (o₁ o₂ : Option ℕ) : ℕ :=
  if o₁ ≠ some 0 ∧ o₂ ≠ some 0 then 0 else if o₁ ≠ some 1 ∧ o₂ ≠ some 1 then 1 else 2

lemma mex2_ne_left (v : ℕ) (o : Option ℕ) : mex2 (some v) o ≠ v := by
  unfold mex2; rcases o with _ | w <;>
    simp only [ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, and_true] <;>
    split_ifs <;> omega

lemma mex2_ne_right (v : ℕ) (o : Option ℕ) : mex2 o (some v) ≠ v := by
  unfold mex2; rcases o with _ | w <;>
    simp only [ne_eq, Option.some.injEq, reduceCtorEq, not_false_eq_true, and_true,
      true_and] <;>
    split_ifs <;> omega

lemma mex2_lt {w : ℕ} {o₁ o₂ : Option ℕ} (h : w < mex2 o₁ o₂) : o₁ = some w ∨ o₂ = some w := by
  unfold mex2 at h
  split_ifs at h with h1 h2
  · omega
  · have hw : w = 0 := by omega
    subst hw; by_contra hc; push_neg at hc; exact h1 hc
  · have hw : w = 0 ∨ w = 1 := by omega
    rcases hw with rfl | rfl
    · by_contra hc; push_neg at hc; exact h1 hc
    · by_contra hc; push_neg at hc; exact h2 hc

/-- A computable Sprague–Grundy function of the leaper game (well-founded recursion on `x+y`). -/
def sg (a b : ℕ) (h : 0 < a + b) (x y : ℕ) : ℕ :=
  mex2 (if _hA : a ≤ x ∧ b ≤ y then some (sg a b h (x - a) (y - b)) else none)
       (if _hB : b ≤ x ∧ a ≤ y then some (sg a b h (x - b) (y - a)) else none)
termination_by x + y
decreasing_by all_goals omega

theorem sg_isSG (a b : ℕ) (h : 0 < a + b) : IsSG a b (sg a b h) := by
  intro x y
  have e : sg a b h x y =
      mex2 (if _hA : a ≤ x ∧ b ≤ y then some (sg a b h (x - a) (y - b)) else none)
           (if _hB : b ≤ x ∧ a ≤ y then some (sg a b h (x - b) (y - a)) else none) := by
    rw [sg]
  refine ⟨?_, ?_⟩
  · rintro u v (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · rw [e, dif_pos ⟨h1, h2⟩]; exact (mex2_ne_left _ _).symm
    · rw [e, dif_pos (show b ≤ x ∧ a ≤ y from ⟨h1, h2⟩)]; exact (mex2_ne_right _ _).symm
  · intro w hw
    rw [e] at hw
    rcases mex2_lt hw with h1 | h1
    · split_ifs at h1 with hA
      · exact ⟨_, _, Or.inl ⟨hA.1, hA.2, rfl, rfl⟩, Option.some.inj h1⟩
    · split_ifs at h1 with hB
      · exact ⟨_, _, Or.inr ⟨hB.1, hB.2, rfl, rfl⟩, Option.some.inj h1⟩

/-! ### The one-heap subtraction game `{a,b}` -/

/-- One-heap moves: remove `a` or `b` tokens. -/
def Move1 (a b n m : ℕ) : Prop := (a ≤ n ∧ m = n - a) ∨ (b ≤ n ∧ m = n - b)

/-- `g` is a Sprague–Grundy function of the one-heap subtraction game `{a,b}`. -/
def IsSG1 (a b : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ n, (∀ m, Move1 a b n m → g m ≠ g n) ∧ (∀ w, w < g n → ∃ m, Move1 a b n m ∧ g m = w)

/-- A computable SG function of the one-heap game `{a,b}`. -/
def sg1 (a b : ℕ) (h : 0 < a ∧ 0 < b) (n : ℕ) : ℕ :=
  mex2 (if _hA : a ≤ n then some (sg1 a b h (n - a)) else none)
       (if _hB : b ≤ n then some (sg1 a b h (n - b)) else none)
termination_by n
decreasing_by all_goals omega

theorem sg1_isSG1 (a b : ℕ) (h : 0 < a ∧ 0 < b) : IsSG1 a b (sg1 a b h) := by
  intro n
  have e : sg1 a b h n =
      mex2 (if _hA : a ≤ n then some (sg1 a b h (n - a)) else none)
           (if _hB : b ≤ n then some (sg1 a b h (n - b)) else none) := by
    rw [sg1]
  refine ⟨?_, ?_⟩
  · rintro m (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · rw [e, dif_pos h1]; exact (mex2_ne_left _ _).symm
    · rw [e, dif_pos h1]; exact (mex2_ne_right _ _).symm
  · intro w hw
    rw [e] at hw
    rcases mex2_lt hw with h1 | h1
    · split_ifs at h1 with hA
      · exact ⟨_, Or.inl ⟨hA, rfl⟩, Option.some.inj h1⟩
    · split_ifs at h1 with hB
      · exact ⟨_, Or.inr ⟨hB, rfl⟩, Option.some.inj h1⟩

/-! ### Local facts at a position, symmetry -/

variable {a b : ℕ} {G : ℕ → ℕ → ℕ}

/-- All mex facts at `(x,y)`, with the option coordinates given chosen syntactic names. -/
lemma IsSG.facts (hG : IsSG a b G) (x y xa ya xb yb : ℕ)
    (hxa : xa = x - a) (hya : ya = y - b) (hxb : xb = x - b) (hyb : yb = y - a) :
    (a ≤ x → b ≤ y → G xa ya ≠ G x y) ∧
    (b ≤ x → a ≤ y → G xb yb ≠ G x y) ∧
    (0 < G x y → (a ≤ x ∧ b ≤ y ∧ G xa ya = 0) ∨ (b ≤ x ∧ a ≤ y ∧ G xb yb = 0)) ∧
    (1 < G x y → (a ≤ x ∧ b ≤ y ∧ G xa ya = 1) ∨ (b ≤ x ∧ a ≤ y ∧ G xb yb = 1)) ∧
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

lemma IsSG.swap (hG : IsSG a b G) : IsSG a b (fun x y => G y x) := by
  intro x y
  refine ⟨fun u v hm => (hG y x).1 v u (Move_symm hm), fun w hw => ?_⟩
  obtain ⟨u, v, hm, hv⟩ := (hG y x).2 w hw
  exact ⟨v, u, Move_symm hm, hv⟩

lemma IsSG.symm (hab : 0 < a + b) (hG : IsSG a b G) (x y : ℕ) : G x y = G y x :=
  IsSG.unique hab hG.swap hG y x

/-! ### Step 1: two-move periodicity `G(x+p, y+p) = G(x,y)` -/

lemma per01 (hG : IsSG a b G) (x y : ℕ) (h : G x y ≤ 1) :
    G (x + (a + b)) (y + (a + b)) = G x y := by
  -- X = (x,y), U = X+(a,b), V = X+(b,a), P = X+(a+b,a+b), U' = U-(b,a), V' = V-(a,b)
  obtain ⟨-, -, fX0, -, -⟩ := hG.facts x y (x - a) (y - b) (x - b) (y - a) rfl rfl rfl rfl
  obtain ⟨fU1, -, fU0, fU1', fU2⟩ :=
    hG.facts (x + a) (y + b) x y (x + a - b) (y + b - a) (by omega) (by omega) rfl rfl
  obtain ⟨-, fV1, fV0, fV1', fV2⟩ :=
    hG.facts (x + b) (y + a) (x + b - a) (y + a - b) x y rfl rfl (by omega) (by omega)
  obtain ⟨fPA, fPB, fP0, fP1, -⟩ := hG.facts (x + (a + b)) (y + (a + b)) (x + b) (y + a)
    (x + a) (y + b) (by omega) (by omega) (by omega) (by omega)
  have hUX : G x y ≠ G (x + a) (y + b) := fU1 (by omega) (by omega)
  have hVX : G x y ≠ G (x + b) (y + a) := fV1 (by omega) (by omega)
  have hPV : G (x + b) (y + a) ≠ G (x + (a + b)) (y + (a + b)) := fPA (by omega) (by omega)
  have hPU : G (x + a) (y + b) ≠ G (x + (a + b)) (y + (a + b)) := fPB (by omega) (by omega)
  rcases Nat.eq_zero_or_pos (G x y) with h0 | h1
  · -- value 0: both U and V are nonzero, so P (whose options are exactly U and V) is 0
    have : ¬ 0 < G (x + (a + b)) (y + (a + b)) := by
      intro hpos
      rcases fP0 hpos with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega
    omega
  · -- value 1
    have hx1 : G x y = 1 := by omega
    have key : G (x + a) (y + b) = 0 ∨ G (x + b) (y + a) = 0 := by
      by_contra hc
      push_neg at hc
      have hU2 : G (x + a) (y + b) = 2 := by omega
      have hV2 : G (x + b) (y + a) = 2 := by omega
      have hU' : b ≤ x + a ∧ a ≤ y + b ∧ G (x + a - b) (y + b - a) = 0 := by
        rcases fU0 (by omega) with ⟨-, -, e⟩ | e
        · omega
        · exact e
      have hV' : a ≤ x + b ∧ b ≤ y + a ∧ G (x + b - a) (y + a - b) = 0 := by
        rcases fV0 (by omega) with e | ⟨-, -, e⟩
        · exact e
        · omega
      obtain ⟨fU'A, -, -, -, -⟩ := hG.facts (x + a - b) (y + b - a) (x - b) (y - a)
        (x + a - b - b) (y + b - a - a) (by omega) (by omega) rfl rfl
      obtain ⟨-, fV'B, -, -, -⟩ := hG.facts (x + b - a) (y + a - b) (x + b - a - a)
        (y + a - b - b) (x - a) (y - b) rfl rfl (by omega) (by omega)
      rcases fX0 (by omega) with ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩
      · exact fV'B (by omega) (by omega) (by omega)
      · exact fU'A (by omega) (by omega) (by omega)
    have hP1 : ¬ 1 < G (x + (a + b)) (y + (a + b)) := by
      intro hlt
      rcases fP1 hlt with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega
    omega

lemma per (hG : IsSG a b G) (x y : ℕ) : G (x + (a + b)) (y + (a + b)) = G x y := by
  have fX := hG.facts x y (x - a) (y - b) (x - b) (y - a) rfl rfl rfl rfl
  rcases Nat.lt_or_ge (G x y) 2 with h | h
  · exact per01 hG x y (by omega)
  · have hA : a ≤ x ∧ b ≤ y := by omega
    have hB : b ≤ x ∧ a ≤ y := by omega
    have pA := per01 hG (x - a) (y - b) (by omega)
    have pB := per01 hG (x - b) (y - a) (by omega)
    rw [show x - a + (a + b) = x + b by omega, show y - b + (a + b) = y + a by omega] at pA
    rw [show x - b + (a + b) = x + a by omega, show y - a + (a + b) = y + b by omega] at pB
    have fP := hG.facts (x + (a + b)) (y + (a + b)) (x + b) (y + a) (x + a) (y + b)
      (by omega) (by omega) (by omega) (by omega)
    omega

lemma per_iter (hG : IsSG a b G) (x y k : ℕ) :
    G (x + (a + b) * k) (y + (a + b) * k) = G x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x + (a + b) * (k + 1) = (x + (a + b) * k) + (a + b) by ring,
      show y + (a + b) * (k + 1) = (y + (a + b) * k) + (a + b) by ring, per hG, ih]

/-! ### Steps 2–3: the boundary strip `x < a + b` -/

/-- For `x < b` only the `(-a,-b)` leap is ever available: a forced chain. -/
lemma strip (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) :
    ∀ x y, x < b → G x y = min (x / a) (y / b) % 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hx
    have fX := hG.facts x y (x - a) (y - b) (x - b) (y - a) rfl rfl rfl rfl
    by_cases hA : a ≤ x ∧ b ≤ y
    · have ih' := ih (x - a) (by omega) (y - b) (by omega)
      rw [Nat.div_eq_sub_div ha hA.1, Nat.div_eq_sub_div (by omega) hA.2]
      omega
    · have hmin : min (x / a) (y / b) = 0 := by
        rcases Nat.lt_or_ge x a with h | h
        · simp [Nat.div_eq_of_lt h]
        · have : y < b := by omega
          simp [Nat.div_eq_of_lt this]
      rw [hmin]; omega

/-- For `b ≤ x < a+b` (and `x ≤ y`) the `(-b,-a)` leap reaches a dead position. -/
lemma strip2 (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) (x y : ℕ)
    (hbx : b ≤ x) (hx : x < a + b) (hxy : x ≤ y) :
    G x y = 1 + min ((x - a) / a) ((y - b) / b) % 2 := by
  have fX := hG.facts x y (x - a) (y - b) (x - b) (y - a) rfl rfl rfl rfl
  have sA := strip ha hab hG (x - a) (y - b) (by omega)
  have sB := strip ha hab hG (x - b) (y - a) (by omega)
  rw [Nat.div_eq_of_lt (show x - b < a by omega), Nat.zero_min, Nat.zero_mod] at sB
  obtain ⟨fA, fB, -, f1, f2⟩ := fX
  have hA := fA (by omega) (by omega)
  have hB := fB hbx (by omega)
  have hv : min ((x - a) / a) ((y - b) / b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge 1 (G x y) with hlt | hge
  · rcases f1 hlt with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega
  · omega

/-! ### Step 4: the general closed form -/

theorem sg_general_le (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) (x y : ℕ) (hxy : x ≤ y) :
    G x y = if x % (a + b) < b then
              min (x % (a + b) / a) ((x % (a + b) + (y - x)) / b) % 2
            else
              1 + min ((x % (a + b) - a) / a) ((x % (a + b) + (y - x) - b) / b) % 2 := by
  have hp : 0 < a + b := by omega
  have hdiv := Nat.mod_add_div x (a + b)
  have hr := Nat.mod_lt x hp
  have key : G x y = G (x % (a + b)) (x % (a + b) + (y - x)) := by
    have := per_iter hG (x % (a + b)) (x % (a + b) + (y - x)) (x / (a + b))
    rw [show x % (a + b) + (a + b) * (x / (a + b)) = x by omega,
      show x % (a + b) + (y - x) + (a + b) * (x / (a + b)) = y by omega] at this
    exact this
  rw [key]
  split_ifs with h
  · exact strip ha hab hG _ _ h
  · exact strip2 ha hab hG _ _ (by omega) hr (by omega)

/-- The general closed form, symmetric version (`m = min x y`, `d = |x - y|`). -/
def Fgen (a b x y : ℕ) : ℕ :=
  if min x y % (a + b) < b then
    min (min x y % (a + b) / a) ((min x y % (a + b) + (max x y - min x y)) / b) % 2
  else
    1 + min ((min x y % (a + b) - a) / a) ((min x y % (a + b) + (max x y - min x y) - b) / b) % 2

theorem sg_eq_Fgen (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) (x y : ℕ) :
    G x y = Fgen a b x y := by
  rcases le_total x y with hxy | hxy
  · rw [sg_general_le ha hab hG x y hxy]; simp only [Fgen, min_eq_left hxy, max_eq_right hxy]
  · rw [hG.symm (by omega), sg_general_le ha hab hG y x hxy]
    simp only [Fgen, min_eq_right hxy, max_eq_left hxy]

/-- **Main theorem (general case).**  For all `1 ≤ a ≤ b`, the leaper game has a unique
Sprague–Grundy function, and it is the closed form `Fgen a b`. -/
theorem leaper_sg_general (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b G ∧ ∀ x y, G x y = Fgen a b x y := by
  have hp : 0 < a + b := by omega
  refine ⟨sg a b hp, ⟨sg_isSG a b hp, sg_eq_Fgen ha hab (sg_isSG a b hp)⟩, ?_⟩
  rintro G ⟨hG, -⟩
  funext x y
  exact IsSG.unique hp hG (sg_isSG a b hp) x y

theorem Fgen_isSG (ha : 0 < a) (hab : a ≤ b) : IsSG a b (Fgen a b) := by
  have hp : 0 < a + b := by omega
  have e : sg a b hp = Fgen a b := funext fun x => funext fun y =>
    sg_eq_Fgen ha hab (sg_isSG a b hp) x y
  rw [← e]; exact sg_isSG a b hp

/-- Consistency with the first file: for `b ≤ 2a` the two closed forms coincide. -/
theorem F_eq_Fgen (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (x y : ℕ) :
    F a b x y = Fgen a b x y :=
  sg_eq_Fgen ha hab (F_isSG a b ha hab hb) x y

/-! ### Step 5: the band-width law -/

/-- The band width `D₀ = (b - a) · ⌈b / a⌉` (with `⌈b/a⌉ = (b + a - 1) / a`). -/
def D0 (a b : ℕ) : ℕ := (b - a) * ((b + a - 1) / a)

/-- Beyond the band, the value depends only on `x mod (a+b)`. -/
lemma far_value (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) (x y : ℕ)
    (h : x + D0 a b ≤ y) :
    G x y = if x % (a + b) < b then x % (a + b) / a % 2
            else 1 + (x % (a + b) - a) / a % 2 := by
  have hp : 0 < a + b := by omega
  have hb : 0 < b := by omega
  have hr := Nat.mod_lt x hp
  rw [sg_general_le ha hab hG x y (by unfold D0 at h; omega)]
  set r := x % (a + b) with hrdef
  set K0 := (b + a - 1) / a with hK0
  have hKr : r / a ≤ K0 := Nat.div_le_div_right (by omega)
  have h1 : r / a * a ≤ r := Nat.div_mul_le_self r a
  have h2 : (b - a) * (r / a) ≤ (b - a) * K0 := Nat.mul_le_mul_left _ hKr
  have h3 : r / a * b = r / a * a + (b - a) * (r / a) := by
    rw [Nat.mul_comm (b - a), ← Nat.mul_add]; congr 1; omega
  have hD : D0 a b = (b - a) * K0 := rfl
  have hY : r / a ≤ (r + (y - x)) / b := (Nat.le_div_iff_mul_le hb).2 (by omega)
  split_ifs with hrb
  · congr 1; omega
  · have e1 : r / a = (r - a) / a + 1 := Nat.div_eq_sub_div ha (by omega)
    have e2 : (r + (y - x)) / b = (r + (y - x) - b) / b + 1 :=
      Nat.div_eq_sub_div hb (by omega)
    omega

/-- In the region `b·x + a·b ≤ a·y` the second coordinate never constrains play, so the
leaper value equals the one-heap value. -/
lemma large_y (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) {g : ℕ → ℕ} (hg : IsSG1 a b g) :
    ∀ x y, b * x + a * b ≤ a * y → G x y = g x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hR
    have hyb : b ≤ y := Nat.le_of_mul_le_mul_left (by omega : a * b ≤ a * y) ha
    have hya : a ≤ y := le_trans hab hyb
    -- options stay in the region
    have RA : a ≤ x → b * (x - a) + a * b ≤ a * (y - b) := by
      intro hx
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm b a]
      have : a * b ≤ b * x := by rw [Nat.mul_comm a b]; exact Nat.mul_le_mul_left _ hx
      have : a * b ≤ a * y := Nat.mul_le_mul_left _ hyb
      omega
    have RB : b ≤ x → b * (x - b) + a * b ≤ a * (y - a) := by
      intro hx
      rw [Nat.mul_sub, Nat.mul_sub]
      have h1 : a * a ≤ b * b := Nat.mul_le_mul hab hab
      have h2 : b * b ≤ b * x := Nat.mul_le_mul_left _ hx
      have h3 : a * a ≤ a * y := Nat.mul_le_mul_left _ hya
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨m, hm, hv⟩ := (hg x).2 _ hlt
      rcases hm with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have := ih (x - a) (by omega) (y - b) (RA h1)
        exact (hG x y).1 _ _ (Or.inl ⟨h1, hyb, rfl, rfl⟩) (by rw [this, hv])
      · have := ih (x - b) (by omega) (y - a) (RB h1)
        exact (hG x y).1 _ _ (Or.inr ⟨h1, hya, rfl, rfl⟩) (by rw [this, hv])
    · obtain ⟨u, v, hm, hv⟩ := (hG x y).2 _ hlt
      rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
      · have := ih (x - a) (by omega) (y - b) (RA h1)
        exact (hg x).1 _ (Or.inl ⟨h1, rfl⟩) (by rw [← this, hv])
      · have := ih (x - b) (by omega) (y - a) (RB h1)
        exact (hg x).1 _ (Or.inr ⟨h1, rfl⟩) (by rw [← this, hv])

/-- **Band-width law, stability half.**  If `|x - y| ≥ D₀`, the leaper value equals the
one-heap value of `min x y`. -/
theorem band_outside (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) {g : ℕ → ℕ}
    (hg : IsSG1 a b g) (x y : ℕ) (h : D0 a b ≤ max x y - min x y) :
    G x y = g (min x y) := by
  have hp : 0 < a + b := by omega
  -- reduce to `x ≤ y`
  wlog hxy : x ≤ y generalizing x y
  · rw [hG.symm hp, min_comm]
    exact this y x (by rwa [max_comm, min_comm]) (by omega)
  rw [min_eq_left hxy]
  rw [max_eq_right hxy, min_eq_left hxy] at h
  set T := b * x + a * b with hT
  have hfar : x + D0 a b ≤ y + T := by omega
  have hR : b * x + a * b ≤ a * (y + T) := by
    have : T ≤ a * T := Nat.le_mul_of_pos_left T ha
    have : 0 ≤ a * y := Nat.zero_le _
    rw [Nat.mul_add]; omega
  rw [far_value ha hab hG x y (by omega), ← far_value ha hab hG x (y + T) hfar]
  exact large_y ha hab hG hg x (y + T) hR

/-- **Band-width law, sharpness half.**  For `a < b` the band width `D₀` cannot be lowered:
the position `(x₀, x₀ + D₀ - 1)` with `x₀ = a·⌈b/a⌉` has a value different from the
one-heap value `g x₀`. -/
theorem band_sharp (ha : 0 < a) (hab : a < b) (hG : IsSG a b G) {g : ℕ → ℕ}
    (hg : IsSG1 a b g) :
    ∃ x y, max x y - min x y = D0 a b - 1 ∧ G x y ≠ g (min x y) := by
  have hp : 0 < a + b := by omega
  have hb : 0 < b := by omega
  set K0 := (b + a - 1) / a with hK0
  have hK2 : 2 ≤ K0 := (Nat.le_div_iff_mul_le ha).2 (by omega)
  have hK0a : K0 * a ≤ b + a - 1 := Nat.div_mul_le_self _ _
  have hK0b : b ≤ K0 * a := by
    have := Nat.lt_div_mul_add (a := b + a - 1) ha
    rw [← hK0] at this; omega
  have hD : D0 a b = (b - a) * K0 := rfl
  have hDK : (b - a) * K0 + K0 * a = K0 * b := by
    rw [Nat.mul_comm (b - a), ← Nat.mul_add]; congr 1; omega
  have hDpos : K0 ≤ D0 a b := by
    rw [hD]; exact Nat.le_mul_of_pos_left K0 (by omega)
  set x₀ := K0 * a with hx₀
  set y₀ := x₀ + (D0 a b - 1) with hy₀
  refine ⟨x₀, y₀, by rw [max_eq_right (by omega), min_eq_left (by omega)]; omega, ?_⟩
  rw [min_eq_left (by omega)]
  -- value at the far position equals `g x₀`
  set T := b * x₀ + a * b + y₀ with hT
  have hR : b * x₀ + a * b ≤ a * (y₀ + T) := by
    have : y₀ + T ≤ a * (y₀ + T) := Nat.le_mul_of_pos_left _ ha
    omega
  have hfarG := large_y ha (le_of_lt hab) hG hg x₀ (y₀ + T) hR
  rw [← hfarG, sg_general_le ha (le_of_lt hab) hG x₀ y₀ (by omega),
    sg_general_le ha (le_of_lt hab) hG x₀ (y₀ + T) (by omega)]
  have hmod : x₀ % (a + b) = x₀ := Nat.mod_eq_of_lt (by omega)
  rw [hmod, if_neg (by omega), if_neg (by omega)]
  have e1 : (x₀ - a) / a = K0 - 1 := by
    rw [hx₀, show K0 * a - a = (K0 - 1) * a by rw [Nat.sub_mul, Nat.one_mul]]
    exact Nat.mul_div_cancel _ ha
  have e2 : (x₀ + (y₀ - x₀) - b) / b = K0 - 2 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul]; omega
    · rw [show K0 - 2 + 1 = K0 - 1 by omega, Nat.sub_mul]; omega
  have e3 : K0 - 1 ≤ (x₀ + (y₀ + T - x₀) - b) / b := by
    apply (Nat.le_div_iff_mul_le hb).2
    rw [Nat.sub_mul]; omega
  rw [e1, e2]
  omega

end Leaper
