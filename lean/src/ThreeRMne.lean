import GameProof.ThreeDefs

namespace ThreeMove

variable (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
include ha hab hb

set_option maxHeartbeats 0 in
lemma RM_u (x y : ℕ) (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y)) : a ≤ x → b ≤ y → Lr a b (x - a) (y - b) ≠ Lr a b x y := by
  unfold Lr; ifs_omega

set_option maxHeartbeats 0 in
lemma RM_v (x y : ℕ) (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y)) : b ≤ x → a ≤ y → Lr a b (x - b) (y - a) ≠ Lr a b x y := by
  unfold Lr; ifs_omega

set_option maxHeartbeats 0 in
lemma RM_s (x y : ℕ) (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y)) :
    a + b ≤ x → a + b ≤ y → Lr a b (x - (a + b)) (y - (a + b)) ≠ Lr a b x y := by
  unfold Lr; ifs_omega

set_option maxHeartbeats 0 in
/-- (C2) Just below the diagonal and near the wall, the two reductions give the same `Lr`. -/
lemma C2 (x y : ℕ) (h1 : y < x) (h2 : x ≤ y + (b - a)) (h3 : 2 * a + b ≤ x) (h4 : a + 2 * b ≤ y)
    (h5 : y < 3 * (a + b)) :
    Lr a b (x - (a + 2 * b)) (y - (2 * a + b)) = Lr a b (x - (2 * a + b)) (y - (a + 2 * b)) := by
  unfold Lr; ifs_omega

end ThreeMove
