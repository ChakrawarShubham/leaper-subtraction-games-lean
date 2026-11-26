# Two-move vector subtraction games: computer-discovered, Lean-verified Sprague–Grundy values

**Game.** Fix two non-zero moves `u, v ∈ ℕ²`. From a position `x ∈ ℕ²` a player may move to `x − u` or `x − v` if the result
stays in `ℕ²`; the player who cannot move loses.

**Main result (Lean-verified, `TwoMove.twoMove_sg`).** Remove as many copies of `u+v` from `x` as possible, and let `m_u`,
`m_v` be the number of times `u`, resp. `v`, can still be subtracted. Then

```
G(x) = 0   if m_u and m_v are both even
G(x) = 2   if one of them is odd and the other is even and positive
G(x) = 1   otherwise
```

**Special case found first: the `(a,b)`-leaper** `u = (a,b)`, `v = (b,a)`. Explicit formula in `x mod (a+b)` and floors
(`Leaper.leaper_sg_general`), plus the **band-width law**: the value differs from the one-pile game "remove `a` or `b`" only within
distance `(b−a)⌈b/a⌉` of the diagonal, and that width is sharp (`band_outside`, `band_sharp`).

**Novelty (honest).** Which positions are losses is known for all two-move games (Larsson–Saha–Yokoo 2024), and so is the
periodicity along `u+v` (Danai–Ellis–Thanatipanonda 2026, Lemma 3.2). No paper found states the nim-values. The full DET
paper was read, and a forward-citation search of LSY (Semantic Scholar, OpenCitations, Crossref, and an arXiv full-text sweep of 21 game
papers) found nothing. But given DET's lemma the proof is short. Assessment: **potentially new, modest**. See `novelty_report.md`.

## What is proved (status 2026-11-23; items 1–7 are checked by Lean 4.36.0 + Mathlib v4.36.0, item 8 by an SMT solver)

| # | Result | Scope | Lean name | Where |
|---|---|---|---|---|
| 1 | Nim-values of two-move games | every pair of non-zero moves, `ℕ²` | `TwoMove.twoMove_sg` | `Proof.lean`, `lean/src/TwoMove.lean` |
| 2 | Same, any finite dimension | positions `ι → ℕ` | `VecTwoMove.vecTwoMove_sg`, `Φ_fin2` | `lean/src/VecTwoMove.lean` |
| 3 | Leaper formula and band-width law | all `1 ≤ a ≤ b` | `Leaper.leaper_sg_general`, `band_outside`, `band_sharp` | `Proof.lean` |
| 4 | Three-move game `{(a,b),(b,a),(a+b,a+b)}`: values, shift, diagonal period | all `a ≤ b ≤ 2a` | `ThreeMove.threeMove_main`, `translation`, `diag_period` | `lean/src/ThreeMove.lean` (+ `ThreeDefs`, `ThreeRM*`, `ThreeC1*`) |
| 5 | Three-move game: reduction of the shift and band statements to a finite window | all `a ≤ b` | `ThreeMove.reduce`, `sat`, `certifiedD` | `lean/src/ThreeReduce.lean`, `ThreeCert.lean` |
| 6 | Three-move game solved for individual games with `b > 2a` | 60 games: every `a ≤ 5` in the linear regimes `m = 2,3,4` (list in `results.md`) | `ThreeMove.three_a_b` | `lean/src/ThreeInst_a_b.lean` |
| 7 | Reduction with a margin above the diagonal; games solved in the quadratic regimes `2ma < b < (2m+1)a` | 12 coprime games incl. `(2,5)`: translation `2(b−ma)·u + a·v` | `ThreeMove.reduceD`, `certifiedQ`, `threeQ_a_b` | `lean/src/ThreeReduceD.lean`, `ThreeQInst_a_b.lean` |
| 8 | Three-move game, **all** `(2m−1)a ≤ b ≤ 2ma` for each `m = 2…10`: statements (A), (B) | every `a ≥ 1`; computer-assisted (Z3), **not Lean** | none (hypotheses of `certifiedD` verified symbolically) | `scripts/check_symbolic.py`, `experiments/three_symbolic_gen.py`, `data/three_symbolic_m{m}.json` |

**Not proved** (tested conjectures, `conjectures.md`): items 5–7 for all `a, b` at once (T2a–T2c and the local shift rule in the
linear regimes; T5 in the quadratic regimes `2ma < b < (2m+1)a`).

**Where each proof lives.** `Proof.lean` is a single self-contained file for items 1 and 3 only. Items 2, 4, 5, 6 are separate
modules in `lean/src/` and are checked by `lake build`; `demo/AllTheorems.lean` imports everything in the default build and
prints the statement and axioms of every main theorem. Certificates other than `(1,3)`, `(1,4)`, `(1,5)`, `(2,5)` are not in the default
build because the large ones need minutes and tens of GB each; re-check them with `scripts/verify_three_instances.sh`.

**Novelty.** Items 1–4 add full nim-values to outcome results already in the literature (LSY 2024, incl. their Prop. 47; DET
2026 Lemma 3.2). For items 5–6 no proved solution of any game with `b > 2a` was found. Not confirmed by a specialist. See
`novelty_report.md`.

**Added 2026-11-24.** The Z3 certificates now cover `m = 2..14` (ratios up to 28). In addition
`experiments/open_cases.py` verifies the hypotheses of the reduction theorem, outside Lean, for 870 more linear-range games
(`m` up to 100) and 862 quadratic-range games with the uniform parameters of conjecture T5: `logs/open_cases_*.log`,
0 failures. Details: `paper/what_we_proved.md`, section 5d.

**Added 2026-11-24 (night): all games `T(1,b)`.** Statements (A), (B) are proved for every `b ≥ 3` (computer-assisted with
Z3, not Lean): `python scripts/a1_uniform.py even mex_rest` etc.; details in `paper/what_we_proved.md`, section 5e. This is
the first result here that is uniform in `m`.

**Added 2026-11-26: all games `T(2,4m−1)`.** Statements (A), (B) are proved for every `m ≥ 2` by the same digit method
(computer-assisted with Z3, not Lean): `scripts/fam_uniform.py a2_near`, `paper/what_we_proved.md` §5f.

**Added 2026-11-26 (evening): `T(3,6m−2)`, `T(3,6m−1)` for every `m ≥ 2`**, same method. Together with class transfer:
statements (A), (B) hold in every linear range with `a ≤ 3`, for all `m` (`paper/what_we_proved.md` §5g).

## Files
| File | Contents |
|---|---|
| `Proof.lean` | standalone formal proof (1,079 lines) of items 1 and 3: leaper (`Leaper`), general two-move (`TwoMove`) |
| `lean/src/` | the full Lake library (all six items) + toolchain/lakefile/manifest |
| `demo/AllTheorems.lean` | statements and axioms of every main theorem in one file |
| `paper/paper.tex`, `paper/paper.pdf` | draft paper (10 pages); figures from `paper/make_figures.py`; plain statement list in `paper/what_we_proved.md` |
| `explainer.html` | plain-language explanation (published as an artifact) |
| `discovery.py` | reproducible exploration, counterexample searches, terminal visualization |
| `research_log.md` | chronological record, including failures |
| `conjectures.md` | all candidate statements, tests, status |
| `results.md` | exact theorem statements, verified numbers, success criteria |
| `novelty_report.md` | literature, citation search, classification, limitations |
| `demo.md`, `demo/Demo.lean` | 10-minute live demonstration |
| `experiments/`, `data/` | raw exploration scripts/outputs; `data/lit/` citation-search results |
| `scripts/` | `setup.sh`, `verify_lean.sh`, `verify_three_instances.sh`, `gen_three_cert.py` (certificate generator), `citation_search*.py` |
| `training/README.md` | fine-tuning status (deferred) and next steps |

## Reproduce

On a new machine (details in [RESUME.md](RESUME.md)):

```
git clone https://github.com/ChakrawarShubham/leaper-subtraction-games-lean.git /home/ubuntu/shubham/test_math
cd /home/ubuntu/shubham/test_math
bash scripts/setup.sh
```
```bash
cd /home/ubuntu/shubham/test_math
bash scripts/setup.sh              # only on a fresh machine (elan, uv venv, Lean project, Mathlib cache)
source env.sh
python discovery.py twomove        # all two-move games: 2-D 1,176 pairs + 3-D 400 pairs, 0 mismatches, <1 s
python discovery.py search 30      # leaper: 667.6M positions, ~3 s
python discovery.py show 2 5 23    # visual: the diagonal band
bash scripts/verify_lean.sh        # token audit + lake build + Proof.lean + axioms of all main theorems
python scripts/gen_three_cert.py 1 6 --rows && bash scripts/verify_three_instances.sh 1 6   # certify one more game
```
`lean/GameProof` is a symlink to `/mnt/gamedata2/test_math_work/lean/GameProof` (root disk had 9.5 GB free), so give
`lake env lean` **absolute** paths, e.g. `(cd lean/GameProof && lake env lean /home/ubuntu/shubham/test_math/Proof.lean)`.

Independent replay: `bash scripts/replay_leanchecker.sh` builds all 72 certificate modules and re-checks every module of
the project with `leanchecker` (result in `logs/leanchecker.log`: 104 OK, 0 FAIL on 2026-11-24). The axioms of all 72
single-game theorems are printed by `demo/AllInstancesAxioms.lean` (`logs/all_instances_axioms.log`: `propext`,
`Quot.sound` only).

## Environment (as verified)
- (Details of other services running on the machine are omitted from the public copy.)
`v4.36.0` · Python 3.12 via `uv`; numpy 2.5.5, sympy 1.14.0 · torch 2.13.0+rocm7.2 (installed; GPU smoke test only).
