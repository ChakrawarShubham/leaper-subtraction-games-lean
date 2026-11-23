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
- The general-dimension statement (`ℕⁿ`) is supported numerically (3-D) but proved in Lean only for `ℕ²`.

Sources: [LSY arXiv:2307.12458](https://arxiv.org/abs/2307.12458) · [DET arXiv:2602.14325](https://www.arxiv.org/pdf/2602.14325) ·
[arXiv:1902.02131](https://arxiv.org/abs/1902.02131) · [arXiv:2601.18715](https://arxiv.org/pdf/2601.18715v2) ·
[arXiv:2405.20054](https://arxiv.org/html/2405.20054v2) · [arXiv:2606.01175](https://arxiv.org/abs/2606.01175) ·
[arXiv:2605.23213](https://arxiv.org/abs/2605.23213)

## Addendum (2026-11-23): three-move game `{(a,b),(b,a),(a+b,a+b)}`, `a ≤ b ≤ 2a`

Classification **C** (potentially original; search limited). What is known to us: Larsson–Saha–Yokoo treat **outcomes** (P-positions)
of this additive family for `b ≤ 2a` (their Prop. 47, as read earlier); the one-pile additive game `{a,b,a+b}` is classical. In the
papers read and swept for the two-move work (list above) we found no statement of the nim-values, the translation by `2u+v`, or
the period `3(a+b)` for the two-dimensional game. **No new search dedicated to the three-move game was run**, so this is weaker
evidence than for the two-move result. Unlike the two-move theorem, the proof is not a few lines (wall cases need a real case
analysis), so if it is new it is a more substantial result. A specialist check remains the reliable test.
