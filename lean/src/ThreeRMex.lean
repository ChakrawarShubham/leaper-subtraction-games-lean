import GameProof.ThreeRMex0A
import GameProof.ThreeRMex0B
import GameProof.ThreeRMex0C
import GameProof.ThreeRMex0D
import GameProof.ThreeRMex0E
import GameProof.ThreeRMex0F
import GameProof.ThreeRMex1A
import GameProof.ThreeRMex1B
import GameProof.ThreeRMex1C
import GameProof.ThreeRMex1D
import GameProof.ThreeRMex1E
import GameProof.ThreeRMex1F
import GameProof.ThreeRMex2A
import GameProof.ThreeRMex2B
import GameProof.ThreeRMex2C
import GameProof.ThreeRMex2D
import GameProof.ThreeRMex2E
import GameProof.ThreeRMex2F

namespace ThreeMove

lemma Lr_le (a b x y : ℕ) : Lr a b x y ≤ 3 := by
  unfold Lr; split_ifs <;> omega

variable (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2 * a)
include ha hab hb

/-- Every value below `Lr` is the `Lr` of some option (positions where neither `w₁` nor `w₂` fits). -/
lemma RM_ex (x y : ℕ) (h1 : ¬(2 * a + b ≤ x ∧ a + 2 * b ≤ y)) (h2 : ¬(a + 2 * b ≤ x ∧ 2 * a + b ≤ y)) : ∀ w, w < Lr a b x y →
      (a ≤ x ∧ b ≤ y ∧ Lr a b (x - a) (y - b) = w) ∨ (b ≤ x ∧ a ≤ y ∧ Lr a b (x - b) (y - a) = w) ∨
      (a + b ≤ x ∧ a + b ≤ y ∧ Lr a b (x - (a + b)) (y - (a + b)) = w) := by
  intro w hw
  have hL := Lr_le a b x y
  obtain rfl | rfl | rfl : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  ·
    by_cases hxy : x ≤ y
    · by_cases g1 : x < b
      · exact RM_ex_0A a b ha hab hb x y h1 h2 hxy g1 hw
      · by_cases g2 : x < a + b
        · exact RM_ex_0B a b ha hab hb x y h1 h2 hxy (by omega) g2 hw
        · exact RM_ex_0C a b ha hab hb x y h1 h2 hxy (by omega) hw
    · by_cases g1 : y < b
      · exact RM_ex_0D a b ha hab hb x y h1 h2 (by omega) g1 hw
      · by_cases g2 : y < a + b
        · exact RM_ex_0E a b ha hab hb x y h1 h2 (by omega) (by omega) g2 hw
        · exact RM_ex_0F a b ha hab hb x y h1 h2 (by omega) (by omega) hw
  ·
    by_cases hxy : x ≤ y
    · by_cases g1 : x < b
      · exact RM_ex_1A a b ha hab hb x y h1 h2 hxy g1 hw
      · by_cases g2 : x < a + b
        · exact RM_ex_1B a b ha hab hb x y h1 h2 hxy (by omega) g2 hw
        · exact RM_ex_1C a b ha hab hb x y h1 h2 hxy (by omega) hw
    · by_cases g1 : y < b
      · exact RM_ex_1D a b ha hab hb x y h1 h2 (by omega) g1 hw
      · by_cases g2 : y < a + b
        · exact RM_ex_1E a b ha hab hb x y h1 h2 (by omega) (by omega) g2 hw
        · exact RM_ex_1F a b ha hab hb x y h1 h2 (by omega) (by omega) hw
  ·
    by_cases hxy : x ≤ y
    · by_cases g1 : x < b
      · exact RM_ex_2A a b ha hab hb x y h1 h2 hxy g1 hw
      · by_cases g2 : x < a + b
        · exact RM_ex_2B a b ha hab hb x y h1 h2 hxy (by omega) g2 hw
        · exact RM_ex_2C a b ha hab hb x y h1 h2 hxy (by omega) hw
    · by_cases g1 : y < b
      · exact RM_ex_2D a b ha hab hb x y h1 h2 (by omega) g1 hw
      · by_cases g2 : y < a + b
        · exact RM_ex_2E a b ha hab hb x y h1 h2 (by omega) (by omega) g2 hw
        · exact RM_ex_2F a b ha hab hb x y h1 h2 (by omega) (by omega) hw

end ThreeMove
