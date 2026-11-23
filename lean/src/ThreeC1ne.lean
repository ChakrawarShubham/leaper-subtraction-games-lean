import GameProof.ThreeDefs

namespace ThreeMove

variable (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
include ha hab hb

set_option maxHeartbeats 0 in
lemma C1_A (q₁ q₂ : ℕ) (he : q₁ ≤ q₂ + (b - a)) (hs : ¬(a + b ≤ q₁ ∧ a + b ≤ q₂)) : VA a b q₁ q₂ ≠ Lr a b q₁ q₂ := by
  unfold VA Lr; ifs_omega

set_option maxHeartbeats 0 in
lemma C1_B (q₁ q₂ : ℕ) (he : q₁ ≤ q₂ + (b - a)) (hs : ¬(a + b ≤ q₁ ∧ a + b ≤ q₂)) : VB a b q₁ q₂ ≠ Lr a b q₁ q₂ := by
  unfold VB Lr; ifs_omega

set_option maxHeartbeats 0 in
lemma C1_C (q₁ q₂ : ℕ) (he : q₁ ≤ q₂ + (b - a)) (hs : ¬(a + b ≤ q₁ ∧ a + b ≤ q₂)) : Lr a b (q₁ + a) (q₂ + b) ≠ Lr a b q₁ q₂ := by
  unfold Lr; ifs_omega

end ThreeMove
