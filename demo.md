# 10-minute live demo

Setup once per shell: `cd /home/ubuntu/shubham/test_math && source env.sh`

## 0:00–1:30 — The problem
A token on a grid square `(x, y)`. A move jumps it to `(x−a, y−b)` or `(x−b, y−a)`, i.e. an `(a,b)`-leaper (chess knight
= `(1,2)`) restricted to its two "toward the corner" jumps. Whoever cannot move loses. By Sprague–Grundy theory every
position has a value `G(x,y) ∈ {0,1,2}` (0 = loss for the player to move), defined by the recursion
`G = mex{values of options}`. Question: is there a formula?

## 1:30–3:30 — The pattern (computed live)
```bash
python discovery.py show 2 5 23
```
Talking points:
- Far from the diagonal, rows repeat the 1-heap game "remove 2 or 5": the second coordinate is irrelevant.
- Near the diagonal there is a **band** (highlighted) where the wall `y ≥ 0` changes values.
- Surprise 1: the band has fixed width **`D₀ = (b−a)·⌈b/a⌉`** (here 3·3 = 9), independent of how far you are from the origin,
  even though long runs of `(−a,−b)` jumps cross the diagonal, so the wall really does change the game tree.
- Surprise 2: a closed form exists for every `a ≤ b`, using only `x mod (a+b)` and floors (see `results.md`).
Try another: `python discovery.py show 1 4 30` (band width 12), `python discovery.py show 3 4` (width 2).

## 3:30–5:00 — Counterexample search
```bash
python discovery.py search 30     # ~3 s on 236 cores
```
Expected: 1,755 parameter pairs, 667,597,889 positions; general formula 0 mismatches; the simpler `b ≤ 2a` formula fails for
**every** pair with `b > 2a` (its hypothesis is sharp); band law 1,725/1,725.
Point: the search is designed to *break* things, and it did break the first formula outside its regime.

## 5:00–8:00 — The Lean proof
```bash
bash scripts/verify_lean.sh                                                    # ~18 s
(cd lean/GameProof && lake env lean /home/ubuntu/shubham/test_math/demo/Demo.lean)  # ~3 s
```
Show:
- the token audit (no `sorry`, `admit`, custom `axiom`, `native_decide`);
- `#check leaper_sg_general : ∀ a b, 0 < a → a ≤ b → ∃! G, IsSG a b G ∧ ∀ x y, G x y = Fgen a b x y`;
- `#print axioms` → only `propext, Classical.choice, Quot.sound` (Lean's standard axioms);
- `#eval`: the recursive SG function `sg` and the closed form `Fgen` print identical rows.
Open `Proof.lean` and walk the proof structure (≈1 min):
1. `per`: two-move periodicity `G(x+a+b, y+a+b) = G(x,y)` (known: DET 2026 Lemma 3.2; re-proved here);
2. `strip`: for `x < b` only one jump is ever legal → a forced chain → `min(⌊x/a⌋, ⌊y/b⌋) mod 2`;
3. `strip2`: for `b ≤ x < a+b` the other jump hits a dead square → value `1 + chain`;
4. `sg_general_le`: iterate (1) to reduce any position to the strip;
5. `band_outside` / `band_sharp`: the band law, both directions.

## (optional, +1 min) The generalization
```bash
python discovery.py twomove     # every two-move game: 1,176 2-D pairs + 400 3-D pairs, 0 mismatches
```
In `Proof.lean`, `TwoMove.twoMove_sg`: for *any* non-zero moves `u, v`, strip copies of `u+v`; then the two moves can never
both be used, so the value is decided by the parities of two chain lengths. `Φ_eq_Fgen` shows the leaper is the case `v = swap u`.

## 8:00–9:30 — Is it new? (be direct)
- **Known**: which positions are losses (Larsson–Saha–Yokoo 2024 solve all two-move games' outcomes) and the diagonal
  periodicity (Danai–Ellis–Thanatipanonda 2026).
- **Not found** (full DET read + forward-citation search + arXiv full-text sweep): the nim-values of two-move games and the
  band-width law. But given the 2026 lemma the proof is short: a modest, potentially new result. See `novelty_report.md`.

## 9:30–10:00 — What this shows about the workflow
Exploration → conjecture → adversarial search → formal proof → literature check, in about 35 minutes of wall time, with every claim
- (Details of other services running on the machine are omitted from the public copy.)
`training/README.md`.

## (optional, +2 min) Three-move game
Add the move `(a+b, a+b)`. For `a ≤ b ≤ 2a` the values repeat under the shift `(2a+b, a+2b)` and equal an explicit threshold
count `Lr` near the origin; Lean-verified (`ThreeMove.threeMove_main`).
```bash
python experiments/three_reduce.py                                                   # 230 pairs, 0 failures
(cd lean/GameProof && lake env lean /home/ubuntu/shubham/test_math/demo/ThreeAxioms.lean)
```

## (optional, +2 min) Beyond `b ≤ 2a`: one game at a time, certified
For `b > 2a` there is no general formula yet, but `ThreeMove.reduce` turns the structure of each game into a finite check that
Lean's kernel runs itself.
```bash
python scripts/gen_three_cert.py 1 6 --rows          # writes lean/src/ThreeInst_1_6.lean (table + theorem)
bash scripts/verify_three_instances.sh 1 6           # "ok ThreeInst_1_6"
python experiments/three_linear_structure.py         # the three conjectured rules on 105 games, 0 failures (~1 min)
```
Talking point: `three_1_5` solves a game that the 2024 paper shows only as a picture.
