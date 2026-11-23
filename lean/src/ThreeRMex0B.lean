import GameProof.ThreeDefs

namespace ThreeMove

variable (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
include ha hab hb

set_option maxHeartbeats 0 in
lemma RM_ex_0B (x y : ℕ) (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y))
    (g0 : x ≤ y) (g1 : b ≤ x) (g2 : x < a + b) : 0 < Lr a b x y →
      (a ≤ x ∧ b ≤ y ∧ Lr a b (x - a) (y - b) = 0) ∨ (b ≤ x ∧ a ≤ y ∧ Lr a b (x - b) (y - a) = 0) ∨
      (a + b ≤ x ∧ a + b ≤ y ∧ Lr a b (x - (a + b)) (y - (a + b)) = 0) := by
  unfold Lr; ifs_omega

end ThreeMove
