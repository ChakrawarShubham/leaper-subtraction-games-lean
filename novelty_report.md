# Novelty report

**Bottom line.** Classification **C**: potentially original, with no equivalent found after a deeper but still non-exhaustive search.
This covers (i) the nim-value formula for **every** two-move vector subtraction game on `ℕ²` (`TwoMove.twoMove_sg`), (ii) its
leaper special case, and (iii) the band-width law. **Caveat:** given Danai–Ellis–Thanatipanonda's Lemma 3.2, the proof of (i) takes
only a few lines: after stripping copies of `u+v` you can never use both moves, so play is a choice between two forced chains.
Specialists would likely regard it as an easy remark. It is modest even if unpublished. A Lean proof says nothing about novelty.

## Known (class A, reproduced)

| Our item | Prior work | Relation |
|---|---|---|
| P-positions (value 0) of all two-move games | Larsson, Saha, Yokoo, *Subtraction games in more than one dimension*, Theor. Comput. Sci. (2024), DOI 10.1016/j.tcs.2024.114775, arXiv:2307.12458 | Complete **outcome** solution via the P-to-P principle `x ∈ P ⇔ x+u+v ∈ P` and translation sets. Our zero set is implied. |
| Periodicity `G(x+u+v) = G(x)` | Danai, Ellis, Thanatipanonda, *Two dimensional subtraction-transfer games*, arXiv:2602.14325 (v2, May 2026), Lemma 3.2 | Exactly this, for nim-values. Re-proved in Lean (`TwoMove.per`, `Leaper.per`). |
| 1-pile SG of `{a,b}` | classical | Recovered as a corollary in the leaper file. |

## Not found (class C candidates)
1. **Nim-values of all two-move vector subtraction games** (`TwoMove.twoMove_sg`): `G = 0` iff `m_u, m_v` both even; `2` iff
   one is odd and the other even and positive; else `1` (`m_w` = repetitions of `w` after stripping `u+v`).
2. The leaper formula (`v = swap u`) and the **band-width law** `D₀ = (b−a)⌈b/a⌉` with sharpness.

## Search performed

**Step 1: full reading of DET (arXiv:2602.14325 v2).** All numbered statements were listed (Lemmas 1.6–3.10, Props 3.5–9.2,
Conjecture 8.3, Questions 1–6). The only result about general two-move vector games is Lemma 3.2 (periodicity). Everything else
concerns Lengyel subtraction-*transfer* games (three moves). The open-questions section does not mention two-move values. **No nim-value
formula for two-move games is stated.** DET also remark that LSY "focus only on the outcome class … ignoring nim-values".

**Step 3: forward citations of LSY** (run with `scripts/citation_search.py`, `scripts/citation_search2.py`; outputs in `data/lit/`).
- Crossref: journal DOI 10.1016/j.tcs.2024.114775, `is-referenced-by-count` = 0.
- OpenCitations (journal DOI and arXiv DOIs of LSY and DET): 0 citing records.
- Semantic Scholar: 2 citing papers, arXiv:2606.01175 (*On the Complexity of Recurrence Evaluation*) and arXiv:2605.23213
  (*Generalizing OOOOOOB*). The full text of both was scanned: they cite LSY but contain no "two-move" and no nim-value/Grundy
  content. Semantic Scholar did **not** list DET, which does cite LSY, so its coverage is incomplete.
- arXiv full-text sweep: 21 combinatorial-game papers since 2023 (queries on vector subtraction, subtraction games, nim-values,
  impartial two-dimensional games). Only the Larsson–Saha survey (2405.20054) and DET cite LSY. Papers mentioning "two-move"
  (2609.05358 *Purely periodic three-move subtraction games*, 2601.18715, 2607.27989, 2610.25829, …) are 1-D or partizan, and
  none treats vector games.

**Earlier round:** 9 web searches (incl. 2 extended); papers read: LSY, DET, Abuku–Fukui–Sakai–Suetsugu (arXiv:1902.02131,
nim-values for generalized cyclic Nimhoff with h-stair structure, a different family), Bhagat–Larsson–Manabe–Yamashita
(arXiv:2601.18715, 1-D sink subtraction), Larsson–Saha survey (arXiv:2405.20054; §6 says the literature on finite 2-D
subtraction is thin).

**Mathlib (v4.36.0, local source):** no combinatorial game theory present (`Mathlib/SetTheory/` has no `Game` directory; grep
for "Sprague", "grundyValue", "subtraction game", "vector subtraction", "leaper": 0 files).

## Limitations
- Google Scholar was not queried (it blocks scripted access). Semantic Scholar's citation graph is visibly incomplete.
- *Winning Ways* and other books were not checked. Conference proceedings not on arXiv (e.g. *Games of No Chance*) might contain
  the remark.
- No specialist was consulted (step 4, skipped at the user's request). That would be the most reliable test.
- The general-dimension statement is proved in Lean (`VecTwoMove.vecTwoMove_sg`, 2026-11-23). Prior-work check first: DET
  Lemma 3.2 and LSY Lemma 2 are already stated for vector games in any dimension, so the extension adds no new idea.

Sources: [LSY arXiv:2307.12458](https://arxiv.org/abs/2307.12458) · [DET arXiv:2602.14325](https://www.arxiv.org/pdf/2602.14325) ·
[arXiv:1902.02131](https://arxiv.org/abs/1902.02131) · [arXiv:2601.18715](https://arxiv.org/pdf/2601.18715v2) ·
[arXiv:2405.20054](https://arxiv.org/html/2405.20054v2) · [arXiv:2606.01175](https://arxiv.org/abs/2606.01175) ·
[arXiv:2605.23213](https://arxiv.org/abs/2605.23213)

## Addendum (2026-11-23): three-move game `{(a,b),(b,a),(a+b,a+b)}`, `a ≤ b ≤ 2a`

**Bottom line.** Classification **C for the nim-values, A for the outcomes.** The P-positions (value 0) are already in
Larsson–Saha–Yokoo, **Proposition 47** ("symmetric additive", `a ≥ b/2`), described by update rules with the *same* vectors
`r₁ = (2a+b, 2b+a)` and `r₂ = (2b+a, 2a+b)` that we found. What we did not find anywhere is the nim-value statement
(values 0–3, `G = Lr` on the small region, translation of all values by `w₁` for `x ≤ y + 2(b−a)`, diagonal period `3(a+b)`).
So the three-move result is a **nim-value refinement of a known outcome result**, the same relation the two-move theorem
has to LSY's two-move solution.

| Our item | Prior work | Relation |
|---|---|---|
| P-positions for `b ≤ 2a`, via translations `w₁`, `w₂` | LSY Prop. 47 (arXiv:2307.12458 v3 and v4, identical text) | Known. LSY write the proof for `S = {(1,2),(2,1),(3,3)}` only and state that "one can check that the method of proof generalizes to `a < b ≤ 2a`". Our Lean proof covers all `a ≤ b ≤ 2a` and includes their statement as the case `G = 0`. |
| `b > 2a` is more complex | LSY Fig. 16, 18 and §10 | They observe periodic but more complex patterns; no statement. Our period conjecture T3 is not in LSY. |
| 1-D game `{a, b, a+b}` | Winning Ways vol. 3 p. 529; Larsson–Manabe arXiv:2603.10414 (2026, full nim-values in the primitive quadratic regime) | 1-D only. Our 2-D linear/quadratic period dichotomy (T3) mirrors this; relating the two is open. |

**Search performed (2026-11-23).**
- Read LSY v3 and v4: §9 (outcome segmentation), Prop. 47 and its proof, Def. 48, §10 open problems, Conjectures 49–50. LSY
  study outcomes only; Prop. 47 says nothing about nim-values.
- DET (arXiv:2602.14325): their games always contain a transfer move with a positive coordinate, so `T(a,b)` is not a special case.
- Full-text grep of the 42 previously downloaded combinatorial-game papers for "symmetric additive" and the move set: 0 hits.
  The 1-D three-move papers (2609.05358, 2603.10414, 2601.18715, 2510.24280, 2607.27989) never mention dimension two.
- Forward citations (Semantic Scholar): LSY still 2 (2606.01175, 2605.23213, both irrelevant, as before); Larsson–Saha survey 6, all 1-D;
  DET query rate-limited (429), not completed. Crossref cited-by count for the LSY journal DOI: 0.
- arXiv API sweep of 2026 submissions (7 queries: subtraction game(s), vector subtraction, impartial + two-dimensional,
  nim-values + dimension, additive + subtraction, Grundy + subtraction): new combinatorial-game papers 2605.14321, 2608.17654,
  2611.09157, all 1-D or unrelated to vector games.
- 3 web searches (1 extended): only LSY, DET, the survey and 1-D papers.

**Assessment.** Novelty of the nim-values is plausible but modest *relative to LSY*: the key structure (the translation vectors) is
theirs for outcomes. Our additions are (i) the full nim-values, (ii) the exact validity region of the translation, (iii) a complete
general proof, machine-checked, where LSY prove one instance and sketch the rest. A paper should present it this way, citing
Prop. 47 prominently. The open `b > 2a` regimes, which LSY flag as complex, remain the more substantial target.
Limitations as before: no Google Scholar, no books checked, no specialist consulted.

## Addendum (2026-11-23, evening): three-move game for `b > 2a`

Prior work: LSY show pictures of `(a,b) = (1,5)` and `(2,5)` (Fig. 16, 18), say these "have more complexity" and "settle in
periodic patterns" by visual inspection, and give no statement or proof; their Conjecture 49 only asserts that an outcome
segmentation exists. Larsson–Manabe 2026 solve the one-heap game `{a,b,a+b}` for `2a < b < 3a`, coprime case.
Not found in the papers read or in the searches listed above: the translation `2m·u+v` on and above the diagonal, the separate
diagonal period of the band, the 1↔3 swap rule, the reduction of these statements to a finite window, or a proved solution of
any single game with `b > 2a`. Classification **C** for the reduction theorem and the certified instances (including `(1,5)`,
one of LSY's two pictured games); the general statements T2a–T2c are conjectures. No search beyond the one of 2026-11-23 was run.
`(2,5)` lies in a quadratic regime and is **not** covered.
