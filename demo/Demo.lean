import GameProof.LeaperGeneral
open Leaper
-- 1. The statement Lean proved (general case) and the band-width law
#check @leaper_sg_general
#check @band_outside
#check @band_sharp
-- 2. What it rests on: only Lean's three standard axioms
#print axioms leaper_sg_general
#print axioms band_sharp
-- 3. Computed example, (a,b) = (2,5): the recursive SG function vs the closed form, row x = 9
#eval (List.range 16).map fun y => sg 2 5 (by norm_num) 9 y
#eval (List.range 16).map fun y => Fgen 2 5 9 y
-- 4. Band width for a few (a,b):  D0 = (b-a) * ceil(b/a)
#eval [(1,2),(2,5),(3,7),(3,10),(1,9)].map fun (a, b) => ((a, b), D0 a b)
