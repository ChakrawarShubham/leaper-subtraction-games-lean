import GameProof.ThreeReduce

/-!
# Certificates: checking the hypotheses of `ThreeMove.reduce` by finite computation

* `sat`: once `y ≥ b·⌊x/a⌋` the second coordinate no longer matters (`G(x,y) = G(x,y')`).
* `window`: a table satisfying the mex rule on a rectangle `[0,X) × [0,Y)` equals `G` there.
* `certifiedD` / `certified`: if a table (any function `D`, or one packed in base 4 into a natural number `T`) passes the decidable checks
  `hwin, hsat, h1, h2, h3`, then for every Sprague–Grundy function `G` of the game the translation
  statement `(A)` and the band statement `(B)` of `ThreeReduce.lean` hold for **all** positions.
-/

namespace ThreeMove

variable {a b : ℕ} {G : ℕ → ℕ → ℕ}

/-- Saturation in the second coordinate. -/
lemma sat (ha : 0 < a) (hab : a ≤ b) (hG : IsSG a b G) :
    ∀ x y y', b * (x / a) ≤ y → b * (x / a) ≤ y' → G x y = G x y' := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y y' hy hy'
    -- facts about quotients
    have ku : a ≤ x → b * ((x - a) / a) + b = b * (x / a) := by
      intro h
      rw [Nat.div_eq_sub_div ha h (a := x)]; ring
    have kv : b ≤ x → b * ((x - b) / a) + b ≤ b * (x / a) := by
      intro h
      have h1 : (x - b) / a ≤ (x - a) / a := Nat.div_le_div_right (by omega)
      have h2 := Nat.mul_le_mul_left b h1
      have h3 := ku (by omega)
      omega
    have ks : a + b ≤ x → b * ((x - (a + b)) / a) + 2 * b ≤ b * (x / a) := by
      intro h
      have h1 : (x - (a + b)) / a ≤ (x - a - a) / a := Nat.div_le_div_right (by omega)
      have h2 := Nat.mul_le_mul_left b h1
      have h3 := ku (by omega)
      have h4 : b * ((x - a - a) / a) + b = b * ((x - a) / a) := by
        rw [Nat.div_eq_sub_div ha (show a ≤ x - a by omega) (a := x - a)]; ring
      omega
    apply hG.eq_of
    · rintro u v (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
      · have := ku h1
        rw [ih (x - a) (by omega) (y - b) (y' - b) (by omega) (by omega)]
        exact (hG x y').1 _ _ (Or.inl ⟨h1, by omega, rfl, rfl⟩)
      · have := kv h1
        rw [ih (x - b) (by omega) (y - a) (y' - a) (by omega) (by omega)]
        exact (hG x y').1 _ _ (Or.inr (Or.inl ⟨h1, by omega, rfl, rfl⟩))
      · have := ks h1
        rw [ih (x - (a + b)) (by omega) (y - (a + b)) (y' - (a + b)) (by omega) (by omega)]
        exact (hG x y').1 _ _ (Or.inr (Or.inr ⟨h1, by omega, rfl, rfl⟩))
    · intro w hw
      obtain ⟨u, v, hm, e⟩ := (hG x y').2 w hw
      rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
      · have := ku h1
        exact ⟨x - a, y - b, Or.inl ⟨h1, by omega, rfl, rfl⟩,
          by rw [ih (x - a) (by omega) (y - b) (y' - b) (by omega) (by omega)]; exact e⟩
      · have := kv h1
        exact ⟨x - b, y - a, Or.inr (Or.inl ⟨h1, by omega, rfl, rfl⟩),
          by rw [ih (x - b) (by omega) (y - a) (y' - a) (by omega) (by omega)]; exact e⟩
      · have := ks h1
        exact ⟨x - (a + b), y - (a + b), Or.inr (Or.inr ⟨h1, by omega, rfl, rfl⟩),
          by rw [ih (x - (a + b)) (by omega) (y - (a + b)) (y' - (a + b)) (by omega) (by omega)]
             exact e⟩

/-- The mex rule at one cell of a table `D` (decidable). -/
def OK (a b : ℕ) (D : ℕ → ℕ → ℕ) (x y : ℕ) : Prop :=
  ((a ≤ x ∧ b ≤ y) → D (x - a) (y - b) ≠ D x y) ∧
  ((b ≤ x ∧ a ≤ y) → D (x - b) (y - a) ≠ D x y) ∧
  ((a + b ≤ x ∧ a + b ≤ y) → D (x - (a + b)) (y - (a + b)) ≠ D x y) ∧
  ∀ w, w < D x y →
    ((a ≤ x ∧ b ≤ y) ∧ D (x - a) (y - b) = w) ∨ ((b ≤ x ∧ a ≤ y) ∧ D (x - b) (y - a) = w) ∨
    ((a + b ≤ x ∧ a + b ≤ y) ∧ D (x - (a + b)) (y - (a + b)) = w)

instance (a b : ℕ) (D : ℕ → ℕ → ℕ) (x y : ℕ) : Decidable (OK a b D x y) := by
  unfold OK; infer_instance

/-- A table with the mex rule on a rectangle agrees with `G` on that rectangle. -/
lemma window (hG : IsSG a b G) (ha : 0 < a) {D : ℕ → ℕ → ℕ} {X Y : ℕ}
    (hw : ∀ x, x < X → ∀ y, y < Y → OK a b D x y) :
    ∀ x y, x < X → y < Y → G x y = D x y := by
  suffices H : ∀ n x y, x + y = n → x < X → y < Y → G x y = D x y from fun x y => H _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn hx hy
    obtain ⟨o1, o2, o3, o4⟩ := hw x hx y hy
    apply hG.eq_of
    · rintro u v (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
      · rw [ih _ (by omega) (x - a) (y - b) rfl (by omega) (by omega)]; exact o1 ⟨h1, h2⟩
      · rw [ih _ (by omega) (x - b) (y - a) rfl (by omega) (by omega)]; exact o2 ⟨h1, h2⟩
      · rw [ih _ (by omega) (x - (a + b)) (y - (a + b)) rfl (by omega) (by omega)]
        exact o3 ⟨h1, h2⟩
    · intro w hw'
      rcases o4 w hw' with ⟨⟨h1, h2⟩, e⟩ | ⟨⟨h1, h2⟩, e⟩ | ⟨⟨h1, h2⟩, e⟩
      · exact ⟨x - a, y - b, Or.inl ⟨h1, h2, rfl, rfl⟩,
          by rw [ih _ (by omega) (x - a) (y - b) rfl (by omega) (by omega)]; exact e⟩
      · exact ⟨x - b, y - a, Or.inr (Or.inl ⟨h1, h2, rfl, rfl⟩),
          by rw [ih _ (by omega) (x - b) (y - a) rfl (by omega) (by omega)]; exact e⟩
      · exact ⟨x - (a + b), y - (a + b), Or.inr (Or.inr ⟨h1, h2, rfl, rfl⟩),
          by rw [ih _ (by omega) (x - (a + b)) (y - (a + b)) rfl (by omega) (by omega)]; exact e⟩

/-- **Certified structure theorem**, for an arbitrary table function `D`.  All hypotheses are
decidable statements about `D`. -/
theorem certifiedD (a b p r X Y Y1 : ℕ) (D : ℕ → ℕ → ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hp : a + b ≤ p) (hr : p + 2 * (b - a) ≤ r)
    (hX : 3 * p + r + (a + b) ≤ X)
    (hY : Y1 + r + 1 ≤ Y ∧ 2 * p + 2 * r + (a + b) + (b - a) ≤ Y ∧ a + b ≤ Y1)
    (hwin : ∀ x, x < X → ∀ y, y < Y → OK a b D x y)
    (hsat : ∀ x, x < a + b → b * (x / a) ≤ Y1 ∧ b * ((x + p) / a) ≤ Y1 + r)
    (h1 : ∀ x, x < a + b → ∀ y, y < Y1 + 1 → x ≤ y → D (x + p) (y + r) = D x y)
    (h2 : ∀ x, x < 2 * p + r + (a + b) → ∀ y, y < 2 * p + r + (a + b) + (b - a) →
      a + b ≤ x → x ≤ y → y < x + (b - a) → D (x + p) (y + r) = D x y)
    (h3 : ∀ x, x < 2 * p + b → ∀ y, y < 2 * p + b + (r - p) →
      p ≤ x → x ≤ y → y < x + (r - p) → D (x + (p + r)) (y + (p + r)) = D x y)
    {G : ℕ → ℕ → ℕ} (hG : IsSG a b G) :
    (∀ x y, x ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x + (r - p) → G (x + (p + r)) (y + (p + r)) = G x y) := by
  have win := window hG ha hwin
  apply reduce ha hab p r hp hr hG
  · -- H1: walls
    intro x y hx hxy
    obtain ⟨s1, s2⟩ := hsat x hx
    by_cases hy : y ≤ Y1
    · rw [win (x + p) (y + r) (by omega) (by omega), win x y (by omega) (by omega)]
      exact h1 x hx y (by omega) hxy
    · rw [sat ha hab hG x y Y1 (by omega) s1, sat ha hab hG (x + p) (y + r) (Y1 + r) (by omega) s2,
        win (x + p) (Y1 + r) (by omega) (by omega), win x Y1 (by omega) (by omega)]
      exact h1 x hx Y1 (by omega) (by omega)
  · -- H2
    intro x y hx1 hx2 hxy hd
    rw [win (x + p) (y + r) (by omega) (by omega), win x y (by omega) (by omega)]
    exact h2 x hx2 y (by omega) hx1 hxy hd
  · -- H3
    intro x y hx1 hx2 hxy hd
    rw [win (x + (p + r)) (y + (p + r)) (by omega) (by omega), win x y (by omega) (by omega)]
    exact h3 x hx2 y (by omega) hx1 hxy hd

/-- Entry `(x,y)` of the table packed into `T` (base 4, row length `Y`). -/
def tab (T Y x y : ℕ) : ℕ := T / 4 ^ (x * Y + y) % 4

/-- `certifiedD` for a table packed into one natural number. -/
theorem certified (a b p r X Y Y1 T : ℕ) (ha : 0 < a) (hab : a ≤ b) (hp : a + b ≤ p)
    (hr : p + 2 * (b - a) ≤ r)
    (hX : 3 * p + r + (a + b) ≤ X)
    (hY : Y1 + r + 1 ≤ Y ∧ 2 * p + 2 * r + (a + b) + (b - a) ≤ Y ∧ a + b ≤ Y1)
    (hwin : ∀ x, x < X → ∀ y, y < Y → OK a b (tab T Y) x y)
    (hsat : ∀ x, x < a + b → b * (x / a) ≤ Y1 ∧ b * ((x + p) / a) ≤ Y1 + r)
    (h1 : ∀ x, x < a + b → ∀ y, y < Y1 + 1 → x ≤ y → tab T Y (x + p) (y + r) = tab T Y x y)
    (h2 : ∀ x, x < 2 * p + r + (a + b) → ∀ y, y < 2 * p + r + (a + b) + (b - a) →
      a + b ≤ x → x ≤ y → y < x + (b - a) → tab T Y (x + p) (y + r) = tab T Y x y)
    (h3 : ∀ x, x < 2 * p + b → ∀ y, y < 2 * p + b + (r - p) →
      p ≤ x → x ≤ y → y < x + (r - p) → tab T Y (x + (p + r)) (y + (p + r)) = tab T Y x y)
    {G : ℕ → ℕ → ℕ} (hG : IsSG a b G) :
    (∀ x y, x ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x + (r - p) → G (x + (p + r)) (y + (p + r)) = G x y) :=
  certifiedD a b p r X Y Y1 (tab T Y) ha hab hp hr hX hY hwin hsat h1 h2 h3 hG

end ThreeMove
