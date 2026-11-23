import GameProof.ThreeDefs

/-!
# Reduction to a finite window for the additive three-move game

Game `{(a,b), (b,a), (a+b,a+b)}` with `a ≤ b` (no further restriction), `G` any Sprague–Grundy
function, `c = b - a`.  Fix a candidate translation vector `w = (p, r)` with `p ≥ a + b` and
`r - p ≥ 2c`, and put `q = p + r`, `W = r - p`.

Statements
* `(A)`  `G(x + p, y + r) = G(x, y)` for all `y ≥ x`                       (translation above the diagonal)
* `(B)`  `G(x + q, y + q) = G(x, y)` for `p ≤ x ≤ y < x + W`               (diagonal period in the band)

`reduce`: if `(A)` holds on the wall strip `x < a + b` (`H1`) and on the finite set
`a + b ≤ x < 2p + r + a + b`, `0 ≤ y - x < c` (`H2`), and `(B)` holds on the finite set
`p ≤ x < 2p + b` (`H3`), then `(A)` and `(B)` hold everywhere.

Proof: strong induction on the size of the larger point.  Away from the diagonal the options of the
two points correspond.  For `(A)` at `P` with `0 ≤ y - x < c` the `u`-option falls below the diagonal,
where the translation is false in general; instead one compares `P + w` with `P - (q,q) + w`, whose
options all lie in the band and agree by `(B)`.  For `(B)` near the top of the band the `v`-option
leaves the band and is brought back using `(A)` twice.
-/

namespace ThreeMove

variable {a b : ℕ} {G : ℕ → ℕ → ℕ}

/-- Two positions from which all three moves are available, with pairwise equal option values, have
equal values. -/
lemma eq_of_opts (hG : IsSG a b G) {x y x' y' : ℕ}
    (hx : a + b ≤ x) (hy : a + b ≤ y) (hx' : a + b ≤ x') (hy' : a + b ≤ y')
    (hu : G (x - a) (y - b) = G (x' - a) (y' - b))
    (hv : G (x - b) (y - a) = G (x' - b) (y' - a))
    (hs : G (x - (a + b)) (y - (a + b)) = G (x' - (a + b)) (y' - (a + b))) :
    G x y = G x' y' := by
  apply hG.eq_of
  · rintro u v (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
    · rw [hu]; exact (hG x' y').1 _ _ (Or.inl ⟨by omega, by omega, rfl, rfl⟩)
    · rw [hv]; exact (hG x' y').1 _ _ (Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩))
    · rw [hs]; exact (hG x' y').1 _ _ (Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩))
  · intro w hw
    obtain ⟨u, v, hm, e⟩ := (hG x' y').2 w hw
    rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
    · exact ⟨x - a, y - b, Or.inl ⟨by omega, by omega, rfl, rfl⟩, by rw [hu]; exact e⟩
    · exact ⟨x - b, y - a, Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl⟩), by rw [hv]; exact e⟩
    · exact ⟨x - (a + b), y - (a + b), Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl⟩),
        by rw [hs]; exact e⟩

/-- **Reduction to a finite window.** -/
theorem reduce (ha : 0 < a) (hab : a ≤ b) (p r : ℕ) (hp : a + b ≤ p) (hr : p + 2 * (b - a) ≤ r)
    (hG : IsSG a b G)
    (H1 : ∀ x y, x < a + b → x ≤ y → G (x + p) (y + r) = G x y)
    (H2 : ∀ x y, a + b ≤ x → x < 2 * p + r + (a + b) → x ≤ y → y < x + (b - a) →
      G (x + p) (y + r) = G x y)
    (H3 : ∀ x y, p ≤ x → x < 2 * p + b → x ≤ y → y < x + (r - p) →
      G (x + (p + r)) (y + (p + r)) = G x y) :
    (∀ x y, x ≤ y → G (x + p) (y + r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x + (r - p) → G (x + (p + r)) (y + (p + r)) = G x y) := by
  have sym := hG.symm ha
  suffices H : ∀ n,
      (∀ x y, x + y + (p + r) = n → x ≤ y → G (x + p) (y + r) = G x y) ∧
      (∀ x y, x + y + 2 * (p + r) = n → p ≤ x → x ≤ y → y < x + (r - p) →
        G (x + (p + r)) (y + (p + r)) = G x y) from
    ⟨fun x y h => (H _).1 x y rfl h, fun x y h1 h2 h3 => (H _).2 x y rfl h1 h2 h3⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- induction hypotheses in convenient form
    have IA : ∀ x y, x + y + (p + r) < n → x ≤ y → G (x + p) (y + r) = G x y :=
      fun x y h1 h2 => (ih _ h1).1 x y rfl h2
    have IB : ∀ x y, x + y + 2 * (p + r) < n → p ≤ x → x ≤ y → y < x + (r - p) →
        G (x + (p + r)) (y + (p + r)) = G x y :=
      fun x y h1 h2 h3 h4 => (ih _ h1).2 x y rfl h2 h3 h4
    refine ⟨?_, ?_⟩
    · -- (A)
      intro x y hn hxy
      by_cases hw : x < a + b
      · exact H1 x y hw hxy
      by_cases hd : x + (b - a) ≤ y
      · -- options correspond
        apply eq_of_opts hG (by omega) (by omega) (by omega) (by omega)
        · rw [G_congr (G := G) (show x + p - a = x - a + p by omega) (show y + r - b = y - b + r by omega)]
          exact IA _ _ (by omega) (by omega)
        · rw [G_congr (G := G) (show x + p - b = x - b + p by omega) (show y + r - a = y - a + r by omega)]
          exact IA _ _ (by omega) (by omega)
        · rw [G_congr (G := G) (show x + p - (a + b) = x - (a + b) + p by omega)
            (show y + r - (a + b) = y - (a + b) + r by omega)]
          exact IA _ _ (by omega) (by omega)
      by_cases hx : x < 2 * p + r + (a + b)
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
    · -- (B)
      intro x y hn hpx hxy hW
      by_cases hx : x < 2 * p + b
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
        by_cases hd : y - a < x - b + (r - p)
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

end ThreeMove
