# Research Log

All times UTC. Machine: Ubuntu 24.04.5, 236 CPU cores.

## 2026-11-23T05:55 — Phase 1: environment
- Root disk only 9.5 GB free -> heavy artifacts (elan, Mathlib cache, venv, HF models) live in `/mnt/gamedata2/test_math_work` (3.3 TB free). `env.sh` sets paths.
- No PyTorch preinstalled; docker socket not accessible; `python3-venv` missing -> installed `uv` (user-level) and built venv with it.
- Lean: installed elan; Lean project pinned to `leanprover/lean4:v4.36.0` + Mathlib tag `v4.36.0` (latest stable; master is on v4.37.0-rc1).
- PyTorch: installing `torch==2.13.0+rocm7.2` from download.pytorch.org/whl/rocm7.2 (background).

## 2026-11-23T05:55 — Phase 2: domain selection
Chosen domain: **impartial combinatorial games / Sprague-Grundy (SG) functions of parametric subtraction-type games.**
Rationale: (1) exhaustive computation is cheap, so thousands of parameter tuples can be swept; (2) closed forms are exactly checkable;
(3) proofs reduce to strong induction + arithmetic, which is Lean-friendly; (4) the 1-heap classics ({a,b}, intervals, {a,b,a+b})
are heavily studied, so the search deliberately includes less-standard variants to raise novelty odds.

## 05:55 — Sweep 1: 2D families (experiments/sweep_2d.py, data/sweep_2d.txt)
Families: W(S) = "Wythoff-ized subtraction" (subtract s∈S from x, y, or both); W_ind(S) (independent s,t from both);
L(a,b) = 2-move leaper (x,y)->(x-a,y-b),(x-b,y-a); "leap4" (intended Winning-Ways knight).
- Naive double-periodicity detector found almost nothing -> printed tables: the structure is *diagonal*, not doubly periodic.
- BUG noted: my leap4 filter `u+v < x+y` discarded the sideways moves (-b,+a),(+a,-b) for a<b, so leap4 == leap2 in this sweep. Not used further.

## 05:57 — Hypothesis H1: three-region block structure of W(S) (experiments/block_test.py)
G(x,y) depends only on (x mod p, y mod p, sign(floor(x/p)-floor(y/p))), p = 1-heap period.
- Holds for 70/164 purely periodic S (|S|<=3, max<=10). For |S|=2: holds iff b<3a (or S reduces by scaling / {1,odd}~{1});
  fails for (1,4),(1,6),(2,7),(2,8),(2,9),(3,10)...  Blocks have values up to 6 with irregular strips -> parked
  (a parametric Lean proof would be a very large case analysis).

## 05:59 — Leaper L(a,b): diagonal band (experiments/leap_band.py)
- Every diagonal x -> G(x,x+d) is periodic in x with period a+b from x=0 (all 66 pairs, a<b<=12).
- Far from the diagonal G(x,y) = g_{a,b}(min(x,y)) (1-heap subtraction game {a,b}) -- expected.
- Band width D0 data: (1,b)->b(b-1); (2,5)->9; (2,7)->20; (3,10)->28; ... fitted **D0 = (b-a)*ceil(b/a)**.
- For b<=2a, band tables are strikingly clean -> conjecture C1 (two-threshold closed form).

## 06:01 — Counterexample search (experiments/verify_leaper.py, data/verify_leaper.json)
- C1: 324 pairs (a<=24, a<=b<=2a), 23,260,800 positions: **0 mismatches**.
- C1 outside regime (b>2a): fails for **all 468** tested pairs -> hypothesis b<=2a is necessary (sharp).
- C2: D0=(b-a)ceil(b/a) matches **768/768** pairs (a<=24, a<b<=3a+7).
- Selected C1 for formal proof (complete closed form for an infinite 2-parameter family; values in {0,1,2}; 2 options/position).

## 06:03-06:09 — Lean proof of C1 (b <= 2a)
- Design: no SG definition by recursion; `IsSG a b G` = mex property at every position. Prove (1) closed form F satisfies it,
  (2) uniqueness by strong induction on x+y  =>  F *is* the SG function.
- Attempt 1: single big lemma with nested `if`s + `split_ifs <;> omega` -> **heartbeat timeout** (200000) in `main`.
- Attempt 2: residues of options expressed as *linear disjunctions*; 9 small "core" lemmas each closed by `unfold H; split_ifs <;> omega`
  -> one error: rewrite `(x-a)-(y-b) = c-d` needed `b <= y` (truncated subtraction). Fixed.
- **Result: compiles; `lake build` OK; axioms = [propext, Classical.choice, Quot.sound]; no sorry/admit/axiom/native_decide.**

## 06:09 — DeepSeek model downloaded (15 GB, HF cache on /mnt/gamedata2)

## 06:10-06:17 — Novelty investigation, round 1 (details: novelty_report.md)
- Found Larsson–Saha–Yokoo (arXiv 2307.12458, TCS 2024): complete *outcome* (P/N) solution of all two-move vector subtraction games.
  => our P-position set is covered in equivalent (algorithmic) form.
- Found Danai–Ellis–Thanatipanonda (arXiv 2602.14325, 2026), Lemma 3.2: SG of any two-move vector game is periodic in u+v.
  => our "diagonal periodicity" observation (K4) is **known**.
- Abuku et al. (arXiv 1902.02131): nim-values for generalized cyclic Nimhoff (h-stair structure) -- different setting.
- No source found giving nim-values (1 vs 2) for {(a,b),(b,a)}, nor the band-width law.

- User then deferred fine-tuning ("fine tuning for now [skip]"). Phase 5 NOT performed.

## 06:18 — General case b > 2a
- Insight: by two-move periodicity everything reduces to the strip x < a+b; for x < b only the (-a,-b) leap is ever legal
  (forced chain => G = min(x/a, y/b) mod 2); for b <= x < a+b the (-b,-a) leap reaches a dead position (=> G = 1 + chain value).
- General closed form checked: **0 mismatches, 1755 pairs (a<=30, a<=b<=4a+11), 667,597,889 positions**; agrees with C1 on all 495 b<=2a pairs.
- Band-width law D0=(b-a)ceil(b/a) becomes a corollary (max over residues r=Ka of b*K - r - 1).

## 06:19-06:27 — Lean proof of the general case (GameProof/LeaperGeneral.lean)
- Computable `sg` (well-founded recursion on x+y, mex of <=2 options) proved to satisfy IsSG -> existence/non-vacuity.
- Errors fixed in sequence: dif_pos unified with wrong dite; reversed .symm (x2); `per01` heartbeat timeout (one omega over
  6 positions' facts) -> rewrote DET's argument step by step; `strip2` omega -> explicit case split; `large_y` wrong auxiliary
  inequality (omega counterexample b*x < a*b showed it); `set K0` atom mismatch in omega.
- **Result: compiles; all main theorems depend only on [propext, Classical.choice, Quot.sound].**
- Side experiment: `decide +kernel` finite check on 30x30 board for (3,7) -- inconclusive (well-founded `sg` reduction in the
  elaborator gets stuck; a false claim was rejected but with a "stuck" diagnostic). NOT counted as evidence.
- A compiled `#eval` cross-check over 60x60 boards was started and stopped: the un-memoized recursive `sg` is exponential.

## 06:28 — Novelty round 2
- Semantic Scholar + OpenAlex forward-citation queries: blocked (HTTP 429 / daily keyless budget exhausted).
- 2 extended web searches: nothing on this ruleset. Larsson–Saha survey (arXiv 2405.20054, 2024) §6: literature on nim-values of
  finite 2-D subtraction is thin (only the cyclic-Nimhoff paper).

## 06:41 — Deliverables: discovery.py, Proof.lean (standalone, 745 lines, re-verified), scripts/{setup,verify_lean}.sh, docs.

## 06:58-06:54 — Follow-up requested by the user: (1) read rest of DET, (2) Lean for all two-move games, (3) citation search
- (1) DET v2 fully scanned (all numbered statements + open questions): only Lemma 3.2 concerns general two-move games; no value formula.
- Candidate C4 (from a side session) re-checked independently: 2-D 1,176 pairs / 5.76M positions, 3-D 400 pairs / 1.64M, 0 mismatches.
- (2) `GameProof/TwoMove.lean`: general moves u=(a,b), v=(c,d) incl. zero coordinates. Compiled after ONE fix (rw direction).
  `twoMove_sg`, `Φ_isSG`, `Φ_eq_Fgen` (leaper = special case): axioms [propext, Classical.choice, Quot.sound].
- (3) Citation search: S2 now answered (2 citing papers, both irrelevant on full-text scan; S2 misses DET, so incomplete);
  Crossref DOI 10.1016/j.tcs.2024.114775 cited-by 0; OpenCitations 0; arXiv sweep of 21 game papers: only survey + DET cite LSY.
  Mistake: first arXiv sweep used too-broad queries (downloaded unrelated physics PDFs); stopped and narrowed. A `pkill -f`
  pattern also matched my own shell (exit 144); rewrote the script with the file tool.
- Proof.lean regenerated (1,079 lines, all three files), re-verified (~18 s). Docs updated.

## 06:59 — Phase 7 start: three-move game T(a,b) = {(a,b),(b,a),(a+b,a+b)}  (model switched to Fable 5.2)
- State saved first: git commit b4a6fbb, tag v1-two-move.
- experiments/three_move.py: no short pure diagonal period except a=b (period 1.5p) -> needed larger tables.
- experiments/three_fast.py (row-vectorised DP, N=6000, 85 pairs a<=7): every diagonal x -> G(x,x+d), d<4p, is eventually periodic.
  Observed period (p=a+b, g=gcd(a,b)); HYPOTHESIS from these 85 pairs only, not yet stress-tested:
    (2k-2)a <= b <= (2k-1)... precisely: b<=2a -> 3p;  3a<=b<=4a -> 5p;  5a<=b<=6a -> 7p;  (1,7) -> 9p   ("linear" regimes)
    2a<b<3a -> p(2b-a)/g;  4a<b<5a -> p(2b-3a)/g                                  ("quadratic" regimes)
  Some diagonals have half that period when it is even. Pre-periods are long (e.g. 1254 for (7,8)), growing roughly quadratically.
- Mirrors the linear/quadratic dichotomy known/conjectured for the 1-pile additive game {a,b,a+b}; LSY Prop 47 covers 2-D outcomes for b<=2a only.

## 07:07 — Three-move game: period law tested, exact translation symmetry found
- Period law (experiments/three_periods.py, a<=12): quadratic regimes 134/134; linear 279/294, the 15 exceptions being a=b (period 3a,
  half the formula) and (1,8),(2,12),(7,50) which were detector artifacts -- all three match on 20000^2 tables.
- Pre-period on diagonal d is ~(2a+b)*floor((d-a)/c): boundary line in direction 2u+v.
- KEY: for linear regime m ((2m-1)a<=b<=2ma, m=1: a<=b<=2a): G(P + 2m*u + v) = G(P) for all P with y>=x: 171/171 pairs (a<=9).
  My first guess (m+1)u+mv was WRONG for m>=2; brute-force search over (i,j) gave (2m,1). No such translation in quadratic regimes.
- m=1: translation valid exactly for y-x >= -2c. Far above the diagonal G = g1(x) = floor((x mod (2a+b))/a).
- Strip values = L(P) := longest run of u/v leaps. Global guesses "L-3M" and "min over lattice reductions" both WRONG (12/90).
- Correct (experiments/three_reduce.py, 230 pairs a<=20, 600^2): (R) G=L wherever neither 2u+v nor u+2v fits (L<=3);
  (T) translation for y-x>=-2c; greedy reduction + L reproduces G on 20000 random positions/pair. 0 failures.

## 2026-11-23 07:10–07:40 and 15:29–15:50 UTC — Three-move game, a<=b<=2a: Lean proof
- Proof plan (joint strong induction: (R) small-region value = Lr; (T) translation by w1 for x <= y+(b-a)) validated by brute force
  (experiments/three_proofplan.py), then formalized: ThreeMove.lean + arithmetic lemmas RM_u/RM_v/RM_s/RM_ex/C1_A/C1_B/C1_C/C1_ex/C2.
- Arithmetic lemmas are `unfold Lr; ifs_omega` (DFS over if-conditions with omega). One omega call with Lr_spec: too slow (>10 min).
- RM_ex as one lemma: still running after 3+ min / 17 GB when the session ended (process died with it). Split into 18 cases
  (value 0/1/2 x six regions): 17 compiled in 3 s - 209 s; case 0D still running after 15 min. Cause: DFS splits the ifs in goal
  order, the witness (v-option) comes late. Fix: state the witness directly (RM_ex_0D_aux) -> 21 s.
- 15:46 UTC: lake build OK (18306 jobs); token audit clean; axioms [propext, Classical.choice, Quot.sound] for all six theorems.
  Commit d747dd8, tag v2-three-move.
- Lesson: long jobs must be launched detached (setsid nohup); background tasks die with the session.

## 2026-11-23 ~16:00–16:20 UTC — literature check (three-move) and ℕⁿ two-move proof (model: Opus 5.5)
- Read LSY Prop 47 in full (v3 = v4): P-positions of {(a,b),(b,a),(a+b,a+b)} for b<=2a via the SAME vectors w1, w2; proof written
  for (1,2) only. I had noted Prop 47 at 06:59 but had not read it before proving. User feedback: check prior work first.
  From now on: targeted prior-work read and a known/new statement BEFORE any proof effort.
- Other checks: DET games are transfer games (not a superset); 42 saved papers grep 0 hits; S2/Crossref citations unchanged;
  arXiv 2026 sweep found only 1-D papers (incl. Larsson–Manabe 2603.10414, 1-D additive quadratic regime).
- ℕⁿ: prior-work check first (DET Lemma 3.2, LSY Lemma 2 are dimension-free) -> routine. VecTwoMove.lean compiled first try.

## 2026-11-23 ≈15:55–16:05 UTC — literature check for the three-move game; ℕⁿ two-move theorem (model: Opus 5.5)
- LSY Prop. 47 already gives the P-positions of {(a,b),(b,a),(a+b,a+b)} for b <= 2a with the same update vectors
  (2a+b, 2b+a), (2b+a, 2a+b); proof written for (1,2) only. Nim-values not found (details in novelty_report.md).
- VecTwoMove.lean: two-move theorem for positions ι → ℕ, any finite ι. Compiled after two small fixes (findGreatest_spec
  needed an explicit predicate; one rewrite direction). Φ_fin2 recovers TwoMove.Φ. verify_lean.sh passes.
- A side agent resumed by the user edited GameProof.lean, setup.sh, verify_lean.sh and demo/VecAxioms.lean in parallel; its
  changes were consistent and were kept.

## 2026-11-23 ≈16:15 UTC — Step 1 of the b > 2a plan: Larsson–Manabe 2026 read; 2-D vs 1-D comparison (Opus 5.5)
- Read arXiv:2603.10414 (Larsson–Manabe, *Additive subtraction games*, v2) in full. Theorem 1: for the 1-D game {a,b,a+b}
  with a < δ=b−a < 2a, gcd(a,δ)=1 (i.e. 2a<b<3a), P-positions W0 = {n + a⌊n/a⌋ + b⌊n/δ⌋}, and values 1,2,3 on
  W0+a, W0−b, (W0−δ)∖W0; heap period a(3δ+a). Proof: anti-collision + reachability + a collision-counting argument
  (Section 4, the hard part). Section 7 asks only 1-D questions; no 2-D content.
- experiments/three_vs_1d.py: their formula re-checked against 1-D brute force on every primitive pair with a ≤ 8: 0 mismatches.
- 2-D vs 1-D (/tmp wedge scripts, N=1500): in linear regimes m=2,3 the 2-D values equal the 1-D values g1(min(x,y))
  outside a wedge around the diagonal whose edges run in the direction of the translation 2m·u+v (all mismatches lie
  within a bounded offset, ≤ 95 rows for the pairs tested, of the line through the origin along 2m·u+v). So the 2-D game
  = the 1-D additive game in the outer segments, plus a genuinely 2-D wedge (LSY's "middle segment").
- Consequences: (i) any solution of a 2-D quadratic regime contains Larsson–Manabe's theorem (the outer segments), so a
  Lean proof there would first have to formalize their collision counting: keep quadratic regimes as conjectures.
  (ii) For linear regimes the outer segments are 1-D linear-regime games (Winning Ways' complete case), and the wedge is
  governed by 2m·u+v, the same structure as the proved m=1 case. Step 2 (discovery for 3a ≤ b ≤ 4a) is a go.

## 2026-11-23 ≈16:30–17:00 UTC — Step 2: discovery for linear regimes m>=2 (Fable 5.2)
- G != L (longest u/v run) on the small region for m=2; values stay <= 3. The m=1 corner formula does not generalize.
- Translation by w1=2m*u+v is exact on y>=x and fails right below the diagonal (m=1: valid down to -2c). Hence the two mirror
  translations do not overlap for m>=2 and the m=1 proof trick (G(P-w1)=G(P-w1-w2)=G(P-w2)) is unavailable.
- Band |y-x| < (2m-1)c: periodic along the diagonal with period (2m+1)(a+b) from x >= 2ma+b; no other translation found there.
- Option-matching at P with 0<=d<c fails for the u-option, but only via 1<->3 swaps in two specific configurations.
- Lattice reformulation: position (x,y) = king-step game on {(I,J): aI+bJ<=x, bI+aJ<=y}; strip x<2ma+b has 3 rows.
- All three rules (T2a, T2b, T2c) hold on 105 pairs (m=2,3,4; a<=7), 1500^2 tables. Recorded as conjectures.
- Stop-or-go: a proof needs an explicit description of the band (a 2-parameter periodic pattern), not just a corner formula.
  That is a larger project than m=1 and its success is uncertain.
- (later) Local rule found: below the diagonal the effect of the shift w1 is a function of the option pattern only (4 patterns
  change, by a 1<->3 swap); uniform in a, b, m. Reflect-and-shift map rho(B) = B^T + w1 preserves 0 and 2 on the band.
- Proof analysis: the band's first period is irreducible data (its area equals the fundamental domain of <w1,w2>), so a fully
  parametric proof needs a closed form for it (not found). But (A) translation and (B) band period propagate by induction from a
  finite window: (A) at P with 0<=d<c follows from (A) at P-(q,q) plus (B); (B) follows by option matching from (A),(B).
  Plan: prove this reduction parametrically in Lean, then certify instances by finite computation.

## 2026-11-23 ≈17:10–17:35 UTC — reduction theorem and certified instances (Fable 5.2)
- ThreeReduce.lean: `reduce` compiled after one fix (explicit G in G_congr rewrites). Strong induction on the size of the larger
  point; (A) near the diagonal is transferred from one diagonal period earlier using (B); (B) near the top of the band uses (A) twice.
- ThreeCert.lean: `sat`, `window`, `certified` compiled first try. Table packed base 4 into one Nat; checks via `decide +kernel`.
- (1,3): certificate accepted in 3.6 s; corrupted table rejected. Axioms [propext, Quot.sound].
- Batch of 60 games (a<=5, m=2,3,4), detached. First launch failed for 56 (Python int->str digit limit); fixed by emitting hex.
  46 passed within ~10 min, 0 failed, 14 large ones still running at the time of writing (60-80 GB RSS each).
- 18:06 UTC: 54/60 certified, 0 failed. (5,35)-(5,40) stopped by hand after 46 min at ~200 GB RSS each (machine memory pressure); not verified.
- 18:50 UTC: (5,35)-(5,40) certified with row-packed tables (certifiedD): 544 s, ~80 GB each. Total 60/60.

## 2026-11-23 ≈19:15 UTC — time-boxed attempt at a general proof (Fable 5.2); no proof found
- Family a=1 (b=3..8): inside the band the only translation of any kind (all (dx,dy) up to the period) is the diagonal period;
  57-70 of every 72-81 columns are breakpoints at b=7,8. So a=1 is not an easier family: the band pattern grows with b.
- Every band point reduces, by the reflect-and-shift map, in at most two steps to the "small region" where neither shift fits:
  the strip x < 2ma+b plus a bounded triangle 2ma+b <= x <= y < 2mb+a. On that region the value depends only on which of the
  lattice points (I,J), I,J <= 2m, are feasible (the analogue of Lr for m=1); no closed form extracted.
- Local shift rule as a purely local statement (experiments/three_local_identity.py): of the 4096 logically possible depth-2
  neighbourhoods the identity tau(Q) = mex{tau(options)} fails on 375, so the rule does not prove itself. But only 20 depth-2
  neighbourhoods occur in the interior of the band (12 games), and the identity holds on all 20.
- What a general proof would need: either a closed form for the band, or a proof that only those 20 neighbourhoods occur.
  Neither is in hand.

## 2026-11-23 ≈19:40–20:15 UTC — second general-proof attempt (Fable 5.2): structure found, proof not completed
- Parity-bit decomposition as in the king game: tested 7 candidate features, none predicts either bit. Dropped.
- Key observation: G(x,y) depends only on the lattice sets {(I,J): aI+bJ <= x}, {.. <= y}. Formalized as
  ThreeMove.class_transfer (compiled first try).
- experiments/three_types.py: for 3a<b<4a the certificate window has exactly 5 distinct cell tables over 166 coprime pairs,
  separated at b/a = 13/4, 10/3, 7/2, 11/3. Breakpoints fit common forms i*alpha + j*beta within a range.
- Rigorous route via class_transfer + Farey cells: needs sign agreement for coefficient differences up to ~36, i.e. ~400 cells
  with representatives of size a~70, b~250 (10M-cell windows each): infeasible. Also a strict/weak inequality subtlety at the
  band edge (needs the closed band and the diagonal from x >= 0).
- Feasible route: symbolic certificates for the five tables. Needs a symbolic checker (new Lean framework). Not built.
- 20:25 UTC: experiments/three_symbolic.py. For each of the five ranges, every breakpoint has a unique common form
  i*alpha + j*beta across the training games (7 <= a <= 19) and the cell tables coincide; the resulting symbolic tables
  (data/three_symbolic_m2.json) reproduce the full window tables of 33 fresh games (24 <= a <= 29) exactly. Step 1 of the
  symbolic certificate is done; the Lean checker for symbolic tables is not built.

## 2026-11-23, 21:10–21:40 UTC: the quadratic regimes `2ma < b < (2m+1)a`
- User asked why nothing was attempted for the remaining hard games. Until now only the diagonal period had been measured there.
- `experiments/three_quad_search.py`: exhaustive search over all vectors `w = (p, r)` (p up to ~2 periods) for the smallest `D`
  with `G(P+w) = G(P)` whenever `y − x ≥ D`. No vector works with `D = 0` (this is why the earlier check found nothing), but in
  every game one family of vectors works with a small `D`: `(2,5)`: `(22,34)`, `D = 2`; `(3,7)`: `(45,65)`, `D = 6`; ...
- Fitted formula: `w = 2(b − ma)·u + a·v`. At `b = 2ma` and `b = (2m+1)a` this is `a` times the linear-regime vector
  `2m·u + v` resp. `2(m+1)·u + v`, so it interpolates between the linear regimes. `p + r` equals the conjectured period.
- `experiments/three_quad_rule.py`: 95 coprime pairs (`a ≤ 12`, `m ≤ 4`): translation holds for `y − x ≥ D` with
  `D ≤ a((2m+1)a − b)` in all 95 (equality in 48); band `0 ≤ y − x < W + D` has diagonal period `p + r` from some `X0`
  (`X0 = p` in 61, never later than `p + 0.35(p+r)`). Output `data/three_quad_rule_big.json`.
- Lean: `lean/src/ThreeReduceD.lean`, `reduceD` and `certifiedQ` (reduction with margin `D` and band start `X0`; `reduce` is
  the case `D = 0`, `X0 = p`). Compiled first time, ~6 s. Axioms `[propext, Quot.sound]`.
- `scripts/gen_three_cert_quad.py`; `threeQ_2_5` checked by Lean in 10 s (table 107 × 124). Negative test: one corrupted digit
  makes the check fail. `(2,5)` is the second game pictured in LSY Fig. 16/18.
- Batch of 11 more games started (`scratch/run_three_quad.sh`, log `logs/three_quad.log`).

## 2026-11-23, ~22:30 UTC: general proof for the whole regime `3a ≤ b ≤ 4a`
- Idea: the hypotheses of `certifiedD` for the symbolic tables are statements of linear integer arithmetic in
  `(α, β, x, y)`, so an SMT solver can decide them for all parameters at once.
- `scripts/check_symbolic_m2.py` (Z3 5.4.1): per cell and shift, reachable target cells by feasibility queries; every
  violating combination must be infeasible. Result: all five ranges verified, open and closed (end points included), ~3 s.
  0 infeasibility queries needed. `--corrupt` (one flipped entry): 8–32 failures reported, as it should.
- Independent check: tables instantiated for 43 games (end-point games in both adjacent ranges) equal sg_fast on the window.
- Status: Theorem for all `a`, `3a ≤ b ≤ 4a`, computer-assisted, not Lean. Earlier estimate "multi-day" was for a Lean checker.

## 2026-11-23/24, ~23:00–00:10 UTC: second novelty search; symbolic proofs for m = 2..10
- Novelty: 5 web searches, 8 arXiv queries, OpenAlex/S2 forward citations. Nothing on T(a,b), b > 2a. New related work:
  Gottlieb–Krnc–Muršič (king on Young diagrams); T(a,b) is a king game on a two-slope diagram (checked). One-heap period
  equals our p for 140 pairs. Details in novelty_report.md.
- Generalized the symbolic pipeline to any m (`three_symbolic_gen.py`, `check_symbolic.py`). m = 4,5,6 first failed in one
  cell, only at beta = 0 (b = 2ma): the window top has a constant term there. Fix: separate table for the end point, last
  regular piece half-open. Then m = 2..10 all verified (m = 10: 10.1M cells, 143 s).
- Independent instantiation check for m <= 6: 170 games, 188 table instantiations, 0 mismatches.
- Quadratic regimes: not accessible to this method (non-linear parameters).


## 2026-11-24 evening — "could there be a third type?" (user question)
- Wrote `experiments/open_cases.py`: per game, compute the reduction window and check the hypotheses of `certifiedQ`.
  Validated on (1,3), (1,5), (2,5), (3,7), then (1,21), (1,22).
- Linear ranges: 870/870 games with m = 11..100 pass (m ≤ 40: a ≤ 8; m ≤ 100: a ≤ 2). First data above ratio 20.
- Quadratic ranges: 862/862 games pass with the uniform T5 parameters (a ≤ 25, m ≤ 10, q ≤ 30000).
- Z3 certificates: m = 11 (299 s) and m = 12 (380 s) verified for all a. m = 13, 14 started.
- No violation anywhere; no uniform proof. Paper: new Proposition (computer-assisted), Theorem t:m2 now m ≤ 12.

## 2026-11-24 late — attempt at a proof uniform in m (user request: "prove the last thing left as tested")
- Target: Conjecture C-AB for all m, starting with the one-parameter family T(1,b).
- Idea tested (`experiments/digits_a1.py`): write x, y in base b; if G on the reduction window were ONE piecewise-linear
  function of the digits (kx, jx, ky, jy) and b, the window hypotheses would be a single linear-arithmetic statement for
  all b, checkable by Z3.
- Result: NEGATIVE with the feature set tried. A decision tree fitted exactly on b = 8..20 (2,260 leaves) scores only
  96–98% on b = 24, 30, 40. So there is no small description of that form with those features; the window spans several
  translation periods and the diagonal band, whose structure is not captured by digit comparisons alone.
- Not attempted: a description that first reduces by the translation and treats the band by its diagonal period; a
  "pumping" description of the Z3 tables in m. Either is a multi-day project. No proof obtained; the statement stays a
  conjecture (now with 870 + 862 single-game proofs and Z3 certificates up to m = 13).

- 2026-11-24, later: Z3 certificates also verified for `m = 13` and `m = 14` (all `a`, ratios 25–26 and 27–28; `logs/symbolic.log`). The symbolic theorem now covers `m = 2..14`; the linear statement is open for `m ≥ 15`.


## 2026-11-24 night — uniform-in-m proof for a = 1 (after the user asked to keep trying)
- First digit test (base b only): 96–98% on unseen b, 2,260 leaves. Not a description.
- Key change: coordinates adapted to the game. For even b the diagonal period is (b+1)^2 and the band width (b-1)^2, and
  the moves change y−x by multiples of b−1; so add digits of x in base b+1 and of y−x in base b−1, plus sums/differences of
  up to three digits and parities. Then: band region EXACT on unseen b (0 errors), walls exact once fitted on whole regions.
- The region above the band never fitted exactly (0.15–0.26% wrong). Resolved by not fitting it: define F there by the
  translation F(x,y) = F(x−p, y−r) (at most twice inside the window). The mex rule at those points is then the real content.
- Z3 (linear integer arithmetic, b free): mex rule on the whole window + H1–H3: unsat for even b ≥ 8 and odd b ≥ 9.
  Bug found and fixed on the way: a region constraint referred to an unconstrained variable (`kd_1`), which made H3 report a
  bogus counterexample outside the band; the mex queries were unaffected (they then covered a superset).
- Validation: conversions always solvable; candidate = true table for 16 values of b up to 67; corrupted leaves caught.
- `scripts/a1_uniform.py` supersedes the exploratory `experiments/digits_a1*.py` and the removed `scripts/check_a1*.py`.
- NOT done: Lean version; a ≥ 2; quadratic ranges.

## 2026-11-25 — fixed a = 2 (scripts/fam_uniform.py), status
- Near family b = 4m−1: walls tree (52 leaves) and band tree (264 leaves, after 3 refinement rounds) exact on unseen b up
  to 91 (1.07·10^8 squares). Z3, all m ≥ 4: conversions, mex rule on walls, H1, H2, H3 all unsat. The mex rule on band +
  above was still running after 2.5 CPU hours (no result yet) — NOT proved until it returns unsat.
- Far family b = 4m+1: walls tree (229 leaves) exact on unseen b, and its mex rule verified by Z3 for all m ≥ 6 (1,460 s).
  Band tree does NOT converge: 8 refinement rounds, ~1,300 leaves, still thousands of wrong squares on b = 53, 57.
  The feature set is missing something for the far band. `data/fam_a2_far_tree_band.json` is NOT a valid candidate.

## 2026-11-26
- a2_near finished: band+above 32/32 unsat (2026-11-25), walls 32/32 unsat (split run, 6 minutes; the single-query run had been going for a day without a saved log). With conv, H1–H3 this proves T(2,4m−1) for all m ≥ 4; m = 2, 3 from Lean. Written into paper (Theorem t:a2, 17 pages), explainer, what_we_proved §5f.
- Added FAM_CORRUPT sanity switch (in-memory leaf change): walls leaf 7 -> 8 of 32 cases sat.
- Started fits for a3_near1 (b = 6m−2) and a3_near2 (b = 6m−1), m ≥ 4, via scripts/run_fit_bg.sh. Candidates only.
- 2026-11-26, evening: **T(3,6m−2), T(3,6m−1) proved for ALL m ≥ 2** (Z3; `fam_uniform.py a3_near1/2`; `what_we_proved.md` §5g). Corollary: every linear range with a ≤ 3, all m. Paper Theorem `t:a3`, Corollary `c:a3`.
