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

## Update (2026-11-23): three-move game
Adding the move `(a+b, a+b)` gives the game `T(a,b)`. For `a ≤ b ≤ 2a` its nim-values are now Lean-verified
(`ThreeMove.threeMove_main` in `lean/src/Three*.lean`): they equal an explicit threshold count `Lr` near the origin and are
invariant under the shift `(2a+b, a+2b)` on and above the diagonal band, giving diagonal period `3(a+b)`. The two-move theorem is
also proved in every finite dimension (`VecTwoMove.vecTwoMove_sg`). See the addenda in
`results.md`, `conjectures.md`, `novelty_report.md`. `b > 2a` is conjectural. `scripts/verify_lean.sh` checks both parts.

## Files
| File | Contents |
|---|---|
| `Proof.lean` | standalone formal proof (1,079 lines): leaper (`Leaper`), general two-move (`TwoMove`) |
| `lean/src/` | the same as a Lake library (`Leaper.lean`, `LeaperGeneral.lean`, `TwoMove.lean`) + toolchain/lakefile/manifest |
| `discovery.py` | reproducible exploration, counterexample searches, terminal visualization |
| `research_log.md` | chronological record, including failures |
| `conjectures.md` | all candidate statements, tests, status |
| `results.md` | exact theorem statements, verified numbers, success criteria |
| `novelty_report.md` | literature, citation search, classification, limitations |
| `demo.md`, `demo/Demo.lean` | 10-minute live demonstration |
| `experiments/`, `data/` | raw exploration scripts/outputs; `data/lit/` citation-search results |
| `scripts/` | `setup.sh`, `verify_lean.sh`, `citation_search*.py` |
| `training/README.md` | fine-tuning status (deferred) and next steps |

## Reproduce
```bash
cd /home/ubuntu/shubham/test_math
bash scripts/setup.sh              # only on a fresh machine (elan, uv venv, Lean project, Mathlib cache)
source env.sh
python discovery.py twomove        # all two-move games: 2-D 1,176 pairs + 3-D 400 pairs, 0 mismatches, <1 s
python discovery.py search 30      # leaper: 667.6M positions, ~3 s
python discovery.py show 2 5 23    # visual: the diagonal band
bash scripts/verify_lean.sh        # token audit + lake build + Proof.lean + axioms, ~20 s
```
`lean/GameProof` is a symlink to `/mnt/gamedata2/test_math_work/lean/GameProof` (root disk had 9.5 GB free), so give
`lake env lean` **absolute** paths, e.g. `(cd lean/GameProof && lake env lean /home/ubuntu/shubham/test_math/Proof.lean)`.

## Environment (as verified)
- (Details of other services running on the machine are omitted from the public copy.)
`v4.36.0` · Python 3.12 via `uv`; numpy 2.5.5, sympy 1.14.0 · torch 2.13.0+rocm7.2 (installed; GPU smoke test only).
