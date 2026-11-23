import GameProof.ThreeDefs

namespace ThreeMove

variable (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
include ha hab hb

set_option maxHeartbeats 0 in
lemma C1_ex (q₁ q₂ : ℕ) (he : q₁ ≤ q₂ + (b - a)) (hs : ¬(a + b ≤ q₁ ∧ a + b ≤ q₂)) : ∀ w, w < Lr a b q₁ q₂ →
      VA a b q₁ q₂ = w ∨ VB a b q₁ q₂ = w ∨ Lr a b (q₁ + a) (q₂ + b) = w := by
  unfold VA VB Lr; ifs_omega

end ThreeMove
