import GameProof.ThreeDefs

/-!
# Positions matter only through which lattice combinations fit

For the game `{(a,b), (b,a), (a+b,a+b)}` the value `G(x,y)` depends on `x` only through the set
`{(I,J) : a·I + b·J ≤ x}` and on `y` only through `{(I,J) : a·I + b·J ≤ y}`.  Consequently two
different games `(a,b)` and `(a',b')` have equal values at positions that see the same sets
(`class_transfer`).  This is why, within a range of ratios `b/a` on which the relevant combinations
`a·I + b·J` keep their relative order, all boards share one combinatorial shape.
-/

namespace ThreeMove

/-- `x` (for the game `(a,b)`) and `x'` (for `(a',b')`) allow the same lattice combinations. -/
def SameClass (a b a' b' x x' : ℕ) : Prop := ∀ I J : ℕ, a * I + b * J ≤ x ↔ a' * I + b' * J ≤ x'

lemma SameClass.le_iff {a b a' b' x x' : ℕ} (h : SameClass a b a' b' x x') (I J : ℕ) :
    a * I + b * J ≤ x ↔ a' * I + b' * J ≤ x' := h I J

/-- Subtracting corresponding combinations preserves the relation. -/
lemma SameClass.sub {a b a' b' x x' : ℕ} (h : SameClass a b a' b' x x') (i j : ℕ)
    (hx : a * i + b * j ≤ x) : SameClass a b a' b' (x - (a * i + b * j)) (x' - (a' * i + b' * j)) := by
  have hx' : a' * i + b' * j ≤ x' := (h i j).1 hx
  intro I J
  have key := h (I + i) (J + j)
  have e1 : a * (I + i) + b * (J + j) = a * I + b * J + (a * i + b * j) := by ring
  have e2 : a' * (I + i) + b' * (J + j) = a' * I + b' * J + (a' * i + b' * j) := by ring
  rw [e1, e2] at key
  constructor
  · intro hh; have := key.1 (by omega); omega
  · intro hh; have := key.2 (by omega); omega

/-- **Class transfer.**  Positions of two games that allow the same lattice combinations in each
coordinate have the same Sprague–Grundy value. -/
theorem class_transfer {a b a' b' : ℕ} {G G' : ℕ → ℕ → ℕ} (hG : IsSG a b G) (hG' : IsSG a' b' G') :
    ∀ x y x' y', SameClass a b a' b' x x' → SameClass a b a' b' y y' → G x y = G' x' y' := by
  intro x
  suffices H : ∀ n x y x' y', x + y = n → SameClass a b a' b' x x' → SameClass a b a' b' y y' →
      G x y = G' x' y' from fun y x' y' => H _ x y x' y' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y x' y' hn hx hy
    -- availability of the three moves corresponds
    have xa : a ≤ x ↔ a' ≤ x' := by simpa using hx 1 0
    have xb : b ≤ x ↔ b' ≤ x' := by simpa using hx 0 1
    have xs : a + b ≤ x ↔ a' + b' ≤ x' := by simpa using hx 1 1
    have ya : a ≤ y ↔ a' ≤ y' := by simpa using hy 1 0
    have yb : b ≤ y ↔ b' ≤ y' := by simpa using hy 0 1
    have ys : a + b ≤ y ↔ a' + b' ≤ y' := by simpa using hy 1 1
    -- and the options are again in the same classes
    have su : a ≤ x → b ≤ y → 0 < a + b → G (x - a) (y - b) = G' (x' - a') (y' - b') := by
      intro h1 h2 h0
      have c1 := hx.sub 1 0 (by simpa using h1)
      have c2 := hy.sub 0 1 (by simpa using h2)
      simp only [mul_one, mul_zero, add_zero, zero_add] at c1 c2
      exact ih _ (by omega) _ _ _ _ rfl c1 c2
    have sv : b ≤ x → a ≤ y → 0 < a + b → G (x - b) (y - a) = G' (x' - b') (y' - a') := by
      intro h1 h2 h0
      have c1 := hx.sub 0 1 (by simpa using h1)
      have c2 := hy.sub 1 0 (by simpa using h2)
      simp only [mul_one, mul_zero, add_zero, zero_add] at c1 c2
      exact ih _ (by omega) _ _ _ _ rfl c1 c2
    have ss : a + b ≤ x → a + b ≤ y → 0 < a + b →
        G (x - (a + b)) (y - (a + b)) = G' (x' - (a' + b')) (y' - (a' + b')) := by
      intro h1 h2 h0
      have c1 := hx.sub 1 1 (by simpa using h1)
      have c2 := hy.sub 1 1 (by simpa using h2)
      simp only [mul_one] at c1 c2
      exact ih _ (by omega) _ _ _ _ rfl c1 c2
    by_cases h0 : 0 < a + b
    · apply hG.eq_of
      · rintro u v (⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩)
        · rw [su h1 h2 h0]
          exact (hG' x' y').1 _ _ (Or.inl ⟨xa.1 h1, yb.1 h2, rfl, rfl⟩)
        · rw [sv h1 h2 h0]
          exact (hG' x' y').1 _ _ (Or.inr (Or.inl ⟨xb.1 h1, ya.1 h2, rfl, rfl⟩))
        · rw [ss h1 h2 h0]
          exact (hG' x' y').1 _ _ (Or.inr (Or.inr ⟨xs.1 h1, ys.1 h2, rfl, rfl⟩))
      · intro w hw
        obtain ⟨u, v, hm, e⟩ := (hG' x' y').2 w hw
        rcases hm with ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
        · exact ⟨_, _, Or.inl ⟨xa.2 h1, yb.2 h2, rfl, rfl⟩, by rw [su (xa.2 h1) (yb.2 h2) h0]; exact e⟩
        · exact ⟨_, _, Or.inr (Or.inl ⟨xb.2 h1, ya.2 h2, rfl, rfl⟩),
            by rw [sv (xb.2 h1) (ya.2 h2) h0]; exact e⟩
        · exact ⟨_, _, Or.inr (Or.inr ⟨xs.2 h1, ys.2 h2, rfl, rfl⟩),
            by rw [ss (xs.2 h1) (ys.2 h2) h0]; exact e⟩
    · -- degenerate game a = b = 0: then every combination is 0 and the classes force a' = b' = 0 too
      exfalso
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0 hb0
      -- the move (0,0) → same position contradicts the mex rule
      exact (hG x y).1 x y (Or.inl ⟨Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩) rfl

end ThreeMove
