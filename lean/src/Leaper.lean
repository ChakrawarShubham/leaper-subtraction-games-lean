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
