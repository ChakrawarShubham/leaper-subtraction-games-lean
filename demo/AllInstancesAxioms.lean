import GameProof.ThreeInst_1_3
import GameProof.ThreeInst_1_4
import GameProof.ThreeInst_1_5
import GameProof.ThreeInst_1_6
import GameProof.ThreeInst_1_7
import GameProof.ThreeInst_1_8
import GameProof.ThreeInst_2_10
import GameProof.ThreeInst_2_11
import GameProof.ThreeInst_2_12
import GameProof.ThreeInst_2_14
import GameProof.ThreeInst_2_15
import GameProof.ThreeInst_2_16
import GameProof.ThreeInst_2_6
import GameProof.ThreeInst_2_7
import GameProof.ThreeInst_2_8
import GameProof.ThreeInst_3_10
import GameProof.ThreeInst_3_11
import GameProof.ThreeInst_3_12
import GameProof.ThreeInst_3_15
import GameProof.ThreeInst_3_16
import GameProof.ThreeInst_3_17
import GameProof.ThreeInst_3_18
import GameProof.ThreeInst_3_21
import GameProof.ThreeInst_3_22
import GameProof.ThreeInst_3_23
import GameProof.ThreeInst_3_24
import GameProof.ThreeInst_3_9
import GameProof.ThreeInst_4_12
import GameProof.ThreeInst_4_13
import GameProof.ThreeInst_4_14
import GameProof.ThreeInst_4_15
import GameProof.ThreeInst_4_16
import GameProof.ThreeInst_4_20
import GameProof.ThreeInst_4_21
import GameProof.ThreeInst_4_22
import GameProof.ThreeInst_4_23
import GameProof.ThreeInst_4_24
import GameProof.ThreeInst_4_28
import GameProof.ThreeInst_4_29
import GameProof.ThreeInst_4_30
import GameProof.ThreeInst_4_31
import GameProof.ThreeInst_4_32
import GameProof.ThreeInst_5_15
import GameProof.ThreeInst_5_16
import GameProof.ThreeInst_5_17
import GameProof.ThreeInst_5_18
import GameProof.ThreeInst_5_19
import GameProof.ThreeInst_5_20
import GameProof.ThreeInst_5_25
import GameProof.ThreeInst_5_26
import GameProof.ThreeInst_5_27
import GameProof.ThreeInst_5_28
import GameProof.ThreeInst_5_29
import GameProof.ThreeInst_5_30
import GameProof.ThreeInst_5_35
import GameProof.ThreeInst_5_36
import GameProof.ThreeInst_5_37
import GameProof.ThreeInst_5_38
import GameProof.ThreeInst_5_39
import GameProof.ThreeInst_5_40
import GameProof.ThreeQInst_2_13
import GameProof.ThreeQInst_2_5
import GameProof.ThreeQInst_2_9
import GameProof.ThreeQInst_3_13
import GameProof.ThreeQInst_3_14
import GameProof.ThreeQInst_3_7
import GameProof.ThreeQInst_3_8
import GameProof.ThreeQInst_4_11
import GameProof.ThreeQInst_4_9
import GameProof.ThreeQInst_5_11
import GameProof.ThreeQInst_5_12
import GameProof.ThreeQInst_5_13
/-! Axioms of every certified instance (Theorems on single games). Needs all instance modules built:
    see scripts/replay_leanchecker.sh. -/
#print axioms ThreeMove.three_1_3
#print axioms ThreeMove.three_1_4
#print axioms ThreeMove.three_1_5
#print axioms ThreeMove.three_1_6
#print axioms ThreeMove.three_1_7
#print axioms ThreeMove.three_1_8
#print axioms ThreeMove.three_2_10
#print axioms ThreeMove.three_2_11
#print axioms ThreeMove.three_2_12
#print axioms ThreeMove.three_2_14
#print axioms ThreeMove.three_2_15
#print axioms ThreeMove.three_2_16
#print axioms ThreeMove.three_2_6
#print axioms ThreeMove.three_2_7
#print axioms ThreeMove.three_2_8
#print axioms ThreeMove.three_3_10
#print axioms ThreeMove.three_3_11
#print axioms ThreeMove.three_3_12
#print axioms ThreeMove.three_3_15
#print axioms ThreeMove.three_3_16
#print axioms ThreeMove.three_3_17
#print axioms ThreeMove.three_3_18
#print axioms ThreeMove.three_3_21
#print axioms ThreeMove.three_3_22
#print axioms ThreeMove.three_3_23
#print axioms ThreeMove.three_3_24
#print axioms ThreeMove.three_3_9
#print axioms ThreeMove.three_4_12
#print axioms ThreeMove.three_4_13
#print axioms ThreeMove.three_4_14
#print axioms ThreeMove.three_4_15
#print axioms ThreeMove.three_4_16
#print axioms ThreeMove.three_4_20
#print axioms ThreeMove.three_4_21
#print axioms ThreeMove.three_4_22
#print axioms ThreeMove.three_4_23
#print axioms ThreeMove.three_4_24
#print axioms ThreeMove.three_4_28
#print axioms ThreeMove.three_4_29
#print axioms ThreeMove.three_4_30
#print axioms ThreeMove.three_4_31
#print axioms ThreeMove.three_4_32
#print axioms ThreeMove.three_5_15
#print axioms ThreeMove.three_5_16
#print axioms ThreeMove.three_5_17
#print axioms ThreeMove.three_5_18
#print axioms ThreeMove.three_5_19
#print axioms ThreeMove.three_5_20
#print axioms ThreeMove.three_5_25
#print axioms ThreeMove.three_5_26
#print axioms ThreeMove.three_5_27
#print axioms ThreeMove.three_5_28
#print axioms ThreeMove.three_5_29
#print axioms ThreeMove.three_5_30
#print axioms ThreeMove.three_5_35
#print axioms ThreeMove.three_5_36
#print axioms ThreeMove.three_5_37
#print axioms ThreeMove.three_5_38
#print axioms ThreeMove.three_5_39
#print axioms ThreeMove.three_5_40
#print axioms ThreeMove.threeQ_2_13
#print axioms ThreeMove.threeQ_2_5
#print axioms ThreeMove.threeQ_2_9
#print axioms ThreeMove.threeQ_3_13
#print axioms ThreeMove.threeQ_3_14
#print axioms ThreeMove.threeQ_3_7
#print axioms ThreeMove.threeQ_3_8
#print axioms ThreeMove.threeQ_4_11
#print axioms ThreeMove.threeQ_4_9
#print axioms ThreeMove.threeQ_5_11
#print axioms ThreeMove.threeQ_5_12
#print axioms ThreeMove.threeQ_5_13
