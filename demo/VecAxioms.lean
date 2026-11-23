import GameProof.VecTwoMove
open VecTwoMove
#check @vecTwoMove_sg
#print axioms vecTwoMove_sg
#print axioms Φ_isSG
-- non-vacuity, 3-D example u = (1,2,0), v = (2,0,1): recursive SG values vs. closed form on a 6×6×6 box
def u3 : Fin 3 → ℕ := ![1, 2, 0]
def v3 : Fin 3 → ℕ := ![2, 0, 1]
theorem hu3 : u3 ≠ 0 := fun h => by have := congrFun h 0; simp [u3] at this
theorem hv3 : v3 ≠ 0 := fun h => by have := congrFun h 0; simp [v3] at this
#eval (List.range 6).flatMap fun a => (List.range 6).flatMap fun b => (List.range 6).filterMap fun c =>
  let x : Fin 3 → ℕ := ![a, b, c]
  if sg u3 v3 hu3 hv3 x = Φ u3 v3 x then none else some (a, b, c)
#eval (List.range 6).map fun a => Φ u3 v3 ![a, 5, 2]
#check @Φ_fin2
#print axioms Φ_fin2
