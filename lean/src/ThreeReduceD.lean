import GameProof.ThreeCert

/-!
# Reduction to a finite window, with a margin above the diagonal

Game `{(a,b), (b,a), (a+b,a+b)}` with `a ≤ b`.  This generalizes `ThreeMove.reduce` in two ways, which
are needed in the regimes `2ma < b < (2m+1)a`:

* the translation is only required at distance at least `D` above the diagonal;
* the diagonal period of the band is only required from `x ≥ X0` on.

Fix `w = (p, r)` with `p ≥ a + b`, `r - p ≥ 2(b - a)`, and put `q = p + r`, `W = r - p`.

* `(A_D)`  `G(x + p, y + r) = G(x, y)` for all `y ≥ x + D`
* `(B_D)`  `G(x + q, y + q) = G(x, y)` for `X0 ≤ x ≤ y < x + W + D`

`reduceD`: if `(A_D)` holds on the wall strip `x < a + b` and on the finite set
`a + b ≤ x < X0 + q + a + b`, `D ≤ y - x < D + (b - a)`, and `(B_D)` holds for `X0 ≤ x < X0 + p + b`,
then both hold everywhere.  For `D = 0`, `X0 = p` this is `reduce`.

`certifiedQ`: the hypotheses as decidable checks on a table.
-/

namespace ThreeMove

variable {a b : ℕ} {G : ℕ → ℕ → ℕ}

/-- **Reduction to a finite window, with margin `D` and band start `X0`.** -/
theorem reduceD (ha : 0 < a) (hab : a ≤ b) (p r D X0 : ℕ) (hp : a + b ≤ p)
    (hr : p + 2 * (b - a) ≤ r) (hG : IsSG a b G)
    (H1 : ∀ x y, x < a + b → x + D ≤ y → G (x + p) (y + r) = G x y)
    (H2 : ∀ x y, a + b ≤ x → x < X0 + (p + r) + (a + b) → x + D ≤ y → y < x + D + (b - a) →
      G (x + p) (y + r) = G x y)
    (H3 : ∀ x y, X0 ≤ x → x < X0 + p + b → x ≤ y → y < x + (r - p) + D →
      G (x + (p + r)) (y + (p + r)) = G x y) :
    (∀ x y, x + D ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, X0 ≤ x → x ≤ y → y < x + (r - p) + D →
      G (x + (p + r)) (y + (p + r)) = G x y) := by
  have sym := hG.symm ha
  suffices H : ∀ n,
      (∀ x y, x + y + (p + r) = n → x + D ≤ y → G (x + p) (y + r) = G x y) ∧
      (∀ x y, x + y + 2 * (p + r) = n → X0 ≤ x → x ≤ y → y < x + (r - p) + D →
        G (x + (p + r)) (y + (p + r)) = G x y) from
    ⟨fun x y h => (H _).1 x y rfl h, fun x y h1 h2 h3 => (H _).2 x y rfl h1 h2 h3⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have IA : ∀ x y, x + y + (p + r) < n → x + D ≤ y → G (x + p) (y + r) = G x y :=
      fun x y h1 h2 => (ih _ h1).1 x y rfl h2
    have IB : ∀ x y, x + y + 2 * (p + r) < n → X0 ≤ x → x ≤ y → y < x + (r - p) + D →
        G (x + (p + r)) (y + (p + r)) = G x y :=
      fun x y h1 h2 h3 h4 => (ih _ h1).2 x y rfl h2 h3 h4
    refine ⟨?_, ?_⟩
    · -- (A_D)
      intro x y hn hxy
      by_cases hw : x < a + b
      · exact H1 x y hw hxy
      by_cases hd : x + D + (b - a) ≤ y
      · -- options correspond
        apply eq_of_opts hG (by omega) (by omega) (by omega) (by omega)
        · rw [G_congr (G := G) (show x + p - a = x - a + p by omega) (show y + r - b = y - b + r by omega)]
          exact IA _ _ (by omega) (by omega)
        · rw [G_congr (G := G) (show x + p - b = x - b + p by omega) (show y + r - a = y - a + r by omega)]
          exact IA _ _ (by omega) (by omega)
        · rw [G_congr (G := G) (show x + p - (a + b) = x - (a + b) + p by omega)
            (show y + r - (a + b) = y - (a + b) + r by omega)]
          exact IA _ _ (by omega) (by omega)
      by_cases hx : x < X0 + (p + r) + (a + b)
      · exact H2 x y (by omega) hx hxy (by omega)
      -- compare with the point one diagonal period earlier
      have e1 : G (x + p) (y + r) = G (x - (p + r) + p) (y - (p + r) + r) := by
        apply eq_of_opts hG (by omega) (by omega) (by omega) (by omega)
        · -- `u`-options: both in the band, one diagonal period apart
          have := IB (x - (p + r) + p - a) (y - (p + r) + r - b) (by omega) (by omega) (by omega)
            (by omega)
          rw [← this]
          exact G_congr (by omega) (by omega)
        · -- `v`-options
          have h1 := IA (x - b) (y - a) (by omega) (by omega)
          have h2 := IA (x - (p + r) - b) (y - (p + r) - a) (by omega) (by omega)
          have h3 := IB (x - (p + r) - b) (y - (p + r) - a) (by omega) (by omega) (by omega)
            (by omega)
          rw [G_congr (G := G) (show x + p - b = x - b + p by omega) (show y + r - a = y - a + r by omega),
            h1,
            G_congr (G := G) (show x - (p + r) + p - b = x - (p + r) - b + p by omega)
              (show y - (p + r) + r - a = y - (p + r) - a + r by omega), h2, ← h3]
          exact G_congr (by omega) (by omega)
        · -- `s`-options
          have h1 := IA (x - (a + b)) (y - (a + b)) (by omega) (by omega)
          have h2 := IA (x - (p + r) - (a + b)) (y - (p + r) - (a + b)) (by omega) (by omega)
          have h3 := IB (x - (p + r) - (a + b)) (y - (p + r) - (a + b)) (by omega) (by omega)
            (by omega) (by omega)
          rw [G_congr (G := G) (show x + p - (a + b) = x - (a + b) + p by omega)
              (show y + r - (a + b) = y - (a + b) + r by omega), h1,
            G_congr (G := G) (show x - (p + r) + p - (a + b) = x - (p + r) - (a + b) + p by omega)
              (show y - (p + r) + r - (a + b) = y - (p + r) - (a + b) + r by omega), h2, ← h3]
          exact G_congr (by omega) (by omega)
      have e2 := IA (x - (p + r)) (y - (p + r)) (by omega) (by omega)
      have e3 := IB (x - (p + r)) (y - (p + r)) (by omega) (by omega) (by omega) (by omega)
      rw [e1, e2, ← e3]
      exact G_congr (by omega) (by omega)
    · -- (B_D)
      intro x y hn hpx hxy hW
      by_cases hx : x < X0 + p + b
      · exact H3 x y hpx hx hxy hW
      apply eq_of_opts hG (by omega) (by omega) (by omega) (by omega)
      · -- `u`-option
        by_cases hd : x + (b - a) ≤ y
        · have := IB (x - a) (y - b) (by omega) (by omega) (by omega) (by omega)
          rw [← this]
          exact G_congr (by omega) (by omega)
        · -- below the diagonal: mirror it
          have := IB (y - b) (x - a) (by omega) (by omega) (by omega) (by omega)
          rw [sym (x - a) (y - b), ← this, sym]
          exact G_congr (by omega) (by omega)
      · -- `v`-option
        by_cases hd : y - a < x - b + (r - p) + D
        · have := IB (x - b) (y - a) (by omega) (by omega) (by omega) hd
          rw [← this]
          exact G_congr (by omega) (by omega)
        · -- above the band: R = (x-b, y-a), R' = R - w
          have h1 := IA (x - b - p) (y - a - r) (by omega) (by omega)
          have h2 := IA (x - b + r) (y - a + p) (by omega) (by omega)
          have h3 := IB (x - b - p) (y - a - r) (by omega) (by omega) (by omega) (by omega)
          rw [G_congr (G := G) (show x + (p + r) - b = x - b + r + p by omega)
              (show y + (p + r) - a = y - a + p + r by omega), h2,
            G_congr (G := G) (show x - b + r = x - b - p + (p + r) by omega)
              (show y - a + p = y - a - r + (p + r) by omega), h3, ← h1]
          exact G_congr (by omega) (by omega)
      · -- `s`-option
        have := IB (x - (a + b)) (y - (a + b)) (by omega) (by omega) (by omega) (by omega)
        rw [← this]
        exact G_congr (by omega) (by omega)

/-- **Certified structure theorem with margin**, for an arbitrary table function `T`.  All hypotheses
are decidable statements about `T`. -/
theorem certifiedQ (a b p r D X0 X Y Y1 : ℕ) (T : ℕ → ℕ → ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hp : a + b ≤ p) (hr : p + 2 * (b - a) ≤ r)
    (hX : X0 + p + (p + r) + (a + b) ≤ X)
    (hY : Y1 + r + 1 ≤ Y ∧ X0 + (p + r) + (a + b) + D + (b - a) + r ≤ Y ∧
      X0 + p + b + (r - p) + D + (p + r) ≤ Y ∧ a + b + D ≤ Y1)
    (hwin : ∀ x, x < X → ∀ y, y < Y → OK a b T x y)
    (hsat : ∀ x, x < a + b → b * (x / a) ≤ Y1 ∧ b * ((x + p) / a) ≤ Y1 + r)
    (h1 : ∀ x, x < a + b → ∀ y, y < Y1 + 1 → x + D ≤ y → T (x + p) (y + r) = T x y)
    (h2 : ∀ x, x < X0 + (p + r) + (a + b) → ∀ y, y < X0 + (p + r) + (a + b) + D + (b - a) →
      a + b ≤ x → x + D ≤ y → y < x + D + (b - a) → T (x + p) (y + r) = T x y)
    (h3 : ∀ x, x < X0 + p + b → ∀ y, y < X0 + p + b + (r - p) + D →
      X0 ≤ x → x ≤ y → y < x + (r - p) + D → T (x + (p + r)) (y + (p + r)) = T x y)
    {G : ℕ → ℕ → ℕ} (hG : IsSG a b G) :
    (∀ x y, x + D ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, X0 ≤ x → x ≤ y → y < x + (r - p) + D →
      G (x + (p + r)) (y + (p + r)) = G x y) := by
  have win := window hG ha hwin
  apply reduceD ha hab p r D X0 hp hr hG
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

end ThreeMove
