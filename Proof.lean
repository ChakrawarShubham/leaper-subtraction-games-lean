-- Proof.lean: standalone concatenation of GameProof/{Leaper,LeaperGeneral,TwoMove}.lean
-- Check with:  source env.sh && (cd lean/GameProof && lake env lean "$OLDPWD/Proof.lean")
import Mathlib

/-!
# A closed form for the Sprague–Grundy function of the two-move `(a,b)`-leaper game

**Game.**  A token sits on `(x, y) ∈ ℕ × ℕ`.  A move is a leap `(-a, -b)` or `(-b, -a)`;
coordinates must stay non-negative.  Players alternate; the player who cannot move loses
(normal play).  For `(a,b) = (1,2)` this is a chess knight restricted to its two
"towards the corner" moves; `(2,3)` is the fairy-chess zebra, etc.

**Theorem (discovered by computer search, proved here).**  Let `1 ≤ a ≤ b ≤ 2a`,
`p = a + b`, `c = b - a`, `m = min x y`, `d = |x - y|`, `r = m mod p`.  Then the
Sprague–Grundy value of `(x, y)` is

  `G(x,y) = [r + min(d, c) ≥ b] + [r + min((d - c)⁺, c) ≥ a + b]`.

In particular the SG value only "feels" the second coordinate inside the diagonal band
`|x - y| < 2(b - a)`; outside it, `G(x,y) = ⌊r / a⌋`, the SG value of the one-heap
subtraction game `{a, b}` at heap `min x y`.

We avoid defining the SG function by well-founded recursion: `IsSG a b G` states the
defining mex property at every position.  We prove (1) the closed form `F` satisfies it and
(2) any function satisfying it equals `F` (uniqueness), so `F` *is* the SG function.
-/

namespace Leaper

/-- `Move a b x y u v`: from `(x,y)` one may move to `(u,v)` by a leap `(-a,-b)` or `(-b,-a)`. -/
def Move (a b x y u v : ℕ) : Prop :=
  (a ≤ x ∧ b ≤ y ∧ u = x - a ∧ v = y - b) ∨ (b ≤ x ∧ a ≤ y ∧ u = x - b ∧ v = y - a)

/-- `G` is a Sprague–Grundy function of the `(a,b)`-leaper game: at every position, `G` differs
from the value of every option, and every smaller natural number is the value of some option
(i.e. `G x y = mex {G u v | (u,v) an option of (x,y)}`). -/
def IsSG (a b : ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, (∀ u v, Move a b x y u v → G u v ≠ G x y) ∧
         (∀ w, w < G x y → ∃ u v, Move a b x y u v ∧ G u v = w)

/-- Profile in terms of residue `r` and diagonal distance `d`. -/
def H (a b r d : ℕ) : ℕ :=
  (if b ≤ r + min d (b - a) then 1 else 0) +
  (if a + b ≤ r + min (d - (b - a)) (b - a) then 1 else 0)

/-- The closed form discovered by computation. -/
def F (a b x y : ℕ) : ℕ := H a b (min x y % (a + b)) (max x y - min x y)

/-! ### Arithmetic helper lemmas -/

lemma mod_cases (p x : ℕ) (hp : 0 < p) : x % p = x ∨ x % p + p ≤ x := by
  rcases Nat.lt_or_ge x p with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    have h1 := Nat.mod_add_div x p
    have h2 : 0 < x / p := Nat.div_pos h hp
    have h3 : p ≤ p * (x / p) := Nat.le_mul_of_pos_right p h2
    omega

lemma sub_mod_eq (p x s : ℕ) (hp : 0 < p) (hs : s ≤ p) (hsx : s ≤ x) :
    (x - s) % p = if s ≤ x % p then x % p - s else x % p + p - s := by
  have h1 := Nat.mod_add_div x p
  have hr := Nat.mod_lt x hp
  split_ifs with h
  · have e : x - s = (x % p - s) + p * (x / p) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hq : 0 < x / p := by
      rcases Nat.eq_zero_or_pos (x / p) with h0 | h0
      · rw [h0] at h1; omega
      · exact h0
    have h3 : p ≤ p * (x / p) := Nat.le_mul_of_pos_right p hq
    have h4 : p * (x / p - 1) = p * (x / p) - p := Nat.mul_sub_one p (x / p)
    have e : x - s = (x % p + p - s) + p * (x / p - 1) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma add_mod_eq (p x e : ℕ) (hp : 0 < p) (he : e ≤ p) :
    (x + e) % p = if x % p + e < p then x % p + e else x % p + e - p := by
  have h1 := Nat.mod_add_div x p
  have hr := Nat.mod_lt x hp
  split_ifs with h
  · have e' : x + e = (x % p + e) + p * (x / p) := by omega
    rw [e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · have h4 : p * (x / p + 1) = p * (x / p) + p := Nat.mul_add_one p (x / p)
    have e' : x + e = (x % p + e - p) + p * (x / p + 1) := by omega
    rw [e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### Symmetry -/

lemma F_symm (a b x y : ℕ) : F a b x y = F a b y x := by
  simp only [F, min_comm, max_comm]

lemma F_of_le {a b x y : ℕ} (h : x ≤ y) : F a b x y = H a b (x % (a + b)) (y - x) := by
  simp only [F, min_eq_left h, max_eq_right h]

lemma Move_symm {a b x y u v : ℕ} : Move a b x y u v → Move a b y x v u := by
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · exact Or.inr ⟨h2, h1, h4, h3⟩
  · exact Or.inl ⟨h2, h1, h4, h3⟩

/-! ### Pure arithmetic cores (each closed by case splitting + `omega`)

Notation inside the cores: `r` = residue of `min x y` mod `a+b`, `d` = `|x-y|`;
`rA, rB, s` = residues of the options' smaller coordinates. -/

section cores
variable (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
include ha hab hb

lemma coreB (r d rB : ℕ) (hr : r < a + b)
    (hB : (b ≤ r ∧ rB = r - b) ∨ (r < b ∧ rB = r + a)) :
    H a b rB (d + (b - a)) ≠ H a b r d := by
  unfold H; split_ifs <;> omega

lemma coreA1 (r d rA : ℕ) (hr : r < a + b) (hd : b - a ≤ d)
    (hA : (a ≤ r ∧ rA = r - a) ∨ (r < a ∧ rA = r + b)) :
    H a b rA (d - (b - a)) ≠ H a b r d := by
  unfold H; split_ifs <;> omega

lemma coreA2 (r d s : ℕ) (hr : r < a + b) (hd : d < b - a)
    (hs : (b ≤ r + d ∧ s = r + d - b) ∨ (r + d < b ∧ s = r + d + a)) :
    H a b s (b - a - d) ≠ H a b r d := by
  unfold H; split_ifs <;> omega

lemma zero1 (r d : ℕ) (h : r < a) : H a b r d = 0 := by
  unfold H; split_ifs <;> omega

lemma zero2 (r d : ℕ) (h : r + d < b) : H a b r d = 0 := by
  unfold H; split_ifs <;> omega

lemma exA1 (r d rA w : ℕ) (har : a ≤ r) (hrb : r < b) (hd : b - a ≤ d)
    (hA : (a ≤ r ∧ rA = r - a) ∨ (r < a ∧ rA = r + b)) (hw : w < H a b r d) :
    H a b rA (d - (b - a)) = w := by
  unfold H at *; split_ifs at * <;> omega

lemma exA2 (r d s w : ℕ) (har : a ≤ r) (hrb : r < b) (hrd : b ≤ r + d) (hd : d < b - a)
    (hs : (b ≤ r + d ∧ s = r + d - b) ∨ (r + d < b ∧ s = r + d + a)) (hw : w < H a b r d) :
    H a b s (b - a - d) = w := by
  unfold H at *; split_ifs at * <;> omega

lemma exBoth1 (r d rA rB w : ℕ) (hr : r < a + b) (hd : b - a ≤ d)
    (hA : (a ≤ r ∧ rA = r - a) ∨ (r < a ∧ rA = r + b))
    (hB : (b ≤ r ∧ rB = r - b) ∨ (r < b ∧ rB = r + a)) (hw : w < H a b r d) :
    H a b rA (d - (b - a)) = w ∨ H a b rB (d + (b - a)) = w := by
  unfold H at *; split_ifs at * <;> omega

lemma exBoth2 (r d s rB w : ℕ) (hr : r < a + b) (hd : d < b - a)
    (hs : (b ≤ r + d ∧ s = r + d - b) ∨ (r + d < b ∧ s = r + d + a))
    (hB : (b ≤ r ∧ rB = r - b) ∨ (r < b ∧ rB = r + a)) (hw : w < H a b r d) :
    H a b s (b - a - d) = w ∨ H a b rB (d + (b - a)) = w := by
  unfold H at *; split_ifs at * <;> omega

end cores

/-- residue of `x - s` as a linear disjunction -/
lemma sub_mod_cases (p x s : ℕ) (hp : 0 < p) (hs : s ≤ p) (hsx : s ≤ x) :
    (s ≤ x % p ∧ (x - s) % p = x % p - s) ∨ (x % p < s ∧ (x - s) % p = x % p + p - s) := by
  rw [sub_mod_eq p x s hp hs hsx]; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-! ### The main verification, for positions with `x ≤ y` -/

lemma main (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) (x y : ℕ) (hxy : x ≤ y) :
    (∀ u v, Move a b x y u v → F a b u v ≠ F a b x y) ∧
    (∀ w, w < F a b x y → ∃ u v, Move a b x y u v ∧ F a b u v = w) := by
  have hp : 0 < a + b := by omega
  have hr := Nat.mod_lt x hp
  have hxr := mod_cases (a + b) x hp
  have e0 : F a b x y = H a b (x % (a + b)) (y - x) := F_of_le hxy
  have eB : b ≤ x → F a b (x - b) (y - a) = H a b ((x - b) % (a + b)) (y - x + (b - a)) := by
    intro hbx; rw [F_of_le (by omega)]; congr 1; omega
  have eA1 : a ≤ x → b - a ≤ y - x →
      F a b (x - a) (y - b) = H a b ((x - a) % (a + b)) (y - x - (b - a)) := by
    intro hax hd; rw [F_of_le (by omega)]; congr 1; omega
  have eA2 : a ≤ x → b ≤ y → y - x < b - a →
      F a b (x - a) (y - b) = H a b ((y - b) % (a + b)) (b - a - (y - x)) := by
    intro hax hby hd; rw [F_symm, F_of_le (by omega)]; congr 1; omega
  have mB : b ≤ x → (b ≤ x % (a + b) ∧ (x - b) % (a + b) = x % (a + b) - b) ∨
      (x % (a + b) < b ∧ (x - b) % (a + b) = x % (a + b) + a) := by
    intro hbx; have := sub_mod_cases (a + b) x b hp (by omega) hbx; omega
  have mA : a ≤ x → (a ≤ x % (a + b) ∧ (x - a) % (a + b) = x % (a + b) - a) ∨
      (x % (a + b) < a ∧ (x - a) % (a + b) = x % (a + b) + b) := by
    intro hax; have := sub_mod_cases (a + b) x a hp (by omega) hax; omega
  have mS : b ≤ y → y - x < b - a →
      (b ≤ x % (a + b) + (y - x) ∧ (y - b) % (a + b) = x % (a + b) + (y - x) - b) ∨
      (x % (a + b) + (y - x) < b ∧ (y - b) % (a + b) = x % (a + b) + (y - x) + a) := by
    intro hby hd
    have h1 := sub_mod_cases (a + b) y b hp (by omega) hby
    have h2 := add_mod_eq (a + b) x (y - x) hp (by omega)
    rw [Nat.add_sub_cancel' hxy] at h2
    split_ifs at h2 <;> omega
  refine ⟨?_, ?_⟩
  · rintro u v (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · rcases le_or_gt (b - a) (y - x) with hd | hd
      · rw [eA1 h1 hd, e0]; exact coreA1 a b ha hab hb _ _ _ hr hd (mA h1)
      · rw [eA2 h1 h2 hd, e0]; exact coreA2 a b ha hab hb _ _ _ hr hd (mS h2 hd)
    · rw [eB h1, e0]; exact coreB a b ha hab hb _ _ _ hr (mB h1)
  · intro w hw
    rw [e0] at hw
    suffices hs : (a ≤ x ∧ b ≤ y ∧ F a b (x - a) (y - b) = w) ∨
        (b ≤ x ∧ a ≤ y ∧ F a b (x - b) (y - a) = w) by
      rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨_, _, Or.inl ⟨h1, h2, rfl, rfl⟩, h3⟩
      · exact ⟨_, _, Or.inr ⟨h1, h2, rfl, rfl⟩, h3⟩
    rcases Nat.lt_or_ge x a with hax | hax
    · -- no move available; the value is 0
      exfalso; rw [zero1 a b ha hab hb _ _ (by omega)] at hw; omega
    rcases Nat.lt_or_ge x b with hbx | hbx
    · -- only option A can be available
      rcases Nat.lt_or_ge y b with hby | hby
      · exfalso; rw [zero2 a b ha hab hb _ _ (by omega)] at hw; omega
      left
      refine ⟨hax, hby, ?_⟩
      rcases le_or_gt (b - a) (y - x) with hd | hd
      · rw [eA1 hax hd]
        exact exA1 a b ha hab hb _ _ _ _ (by omega) (by omega) hd (mA hax) hw
      · rw [eA2 hax hby hd]
        exact exA2 a b ha hab hb _ _ _ _ (by omega) (by omega) (by omega) hd (mS hby hd) hw
    · -- both options available
      have hby : b ≤ y := by omega
      rcases le_or_gt (b - a) (y - x) with hd | hd
      · rcases exBoth1 a b ha hab hb _ _ _ _ _ hr hd (mA hax) (mB hbx) hw with h | h
        · exact Or.inl ⟨hax, hby, by rw [eA1 hax hd]; exact h⟩
        · exact Or.inr ⟨hbx, by omega, by rw [eB hbx]; exact h⟩
      · rcases exBoth2 a b ha hab hb _ _ _ _ _ hr hd (mS hby hd) (mB hbx) hw with h | h
        · exact Or.inl ⟨hax, hby, by rw [eA2 hax hby hd]; exact h⟩
        · exact Or.inr ⟨hbx, by omega, by rw [eB hbx]; exact h⟩

/-! ### Main results -/

/-- The closed form satisfies the Sprague–Grundy (mex) recursion at every position. -/
theorem F_isSG (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) : IsSG a b (F a b) := by
  intro x y
  rcases le_total x y with hxy | hxy
  · exact main a b ha hab hb x y hxy
  · obtain ⟨h1, h2⟩ := main a b ha hab hb y x hxy
    refine ⟨fun u v hm => ?_, fun w hw => ?_⟩
    · rw [F_symm a b u v, F_symm a b x y]; exact h1 v u (Move_symm hm)
    · rw [F_symm] at hw
      obtain ⟨u, v, hm, hv⟩ := h2 w hw
      exact ⟨v, u, Move_symm hm, by rw [F_symm]; exact hv⟩

/-- Uniqueness: two functions satisfying the mex recursion agree everywhere
(strong induction on `x + y`; every move lowers `x + y` by `a + b > 0`). -/
theorem IsSG.unique {a b : ℕ} (hab : 0 < a + b) {G₁ G₂ : ℕ → ℕ → ℕ}
    (h₁ : IsSG a b G₁) (h₂ : IsSG a b G₂) : ∀ x y, G₁ x y = G₂ x y := by
  suffices H : ∀ n, ∀ x y, x + y = n → G₁ x y = G₂ x y from fun x y => H _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn
    have key : ∀ u v, Move a b x y u v → G₁ u v = G₂ u v := by
      intro u v hm
      refine ih (u + v) ?_ u v rfl
      rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ <;> omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨u, v, hm, hv⟩ := (h₂ x y).2 _ hlt
      exact (h₁ x y).1 u v hm (by rw [key u v hm]; exact hv)
    · obtain ⟨u, v, hm, hv⟩ := (h₁ x y).2 _ hlt
      exact (h₂ x y).1 u v hm (by rw [← key u v hm]; exact hv)

/-- **Main theorem.**  For `1 ≤ a ≤ b ≤ 2a`, the Sprague–Grundy function of the two-move
`(a,b)`-leaper game exists, is unique, and equals the closed form `F a b`. -/
theorem leaper_sg_closed_form (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a) :
    ∃! G : ℕ → ℕ → ℕ, IsSG a b G ∧ ∀ x y, G x y =
      (if b ≤ min x y % (a + b) + min (max x y - min x y) (b - a) then 1 else 0) +
      (if a + b ≤ min x y % (a + b) + min ((max x y - min x y) - (b - a)) (b - a)
        then 1 else 0) := by
  refine ⟨F a b, ⟨F_isSG a b ha hab hb, fun x y => rfl⟩, ?_⟩
  rintro G ⟨hG, -⟩
  funext x y
  exact IsSG.unique (by omega) hG (F_isSG a b ha hab hb) x y

/-- Any SG function of the game is given by the closed form. -/
theorem sg_eq_F {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
    {G : ℕ → ℕ → ℕ} (hG : IsSG a b G) (x y : ℕ) : G x y = F a b x y :=
  IsSG.unique (by omega) hG (F_isSG a b ha hab hb) x y

end Leaper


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

/-! ### Axiom audit (printed when this file is checked) -/
#print axioms Leaper.leaper_sg_closed_form
#print axioms Leaper.leaper_sg_general
#print axioms Leaper.Fgen_isSG
#print axioms Leaper.band_outside
#print axioms Leaper.band_sharp
#print axioms TwoMove.twoMove_sg
#print axioms TwoMove.Φ_isSG
#print axioms TwoMove.Φ_eq_Fgen
