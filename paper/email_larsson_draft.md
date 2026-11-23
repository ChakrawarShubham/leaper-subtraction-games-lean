# Draft email (not sent) — to Urban Larsson

**Subject:** Nim-values for two- and three-move vector subtraction games — is this known?

Dear Professor Larsson,

I have been working on nim-values of finite vector subtraction games on ℕ², starting from your paper with Saha and Yokoo
(*Subtraction games in more than one dimension*, TCS 2024). Before writing anything up, I would be grateful to know whether
the following is already known. All statements below are formally verified in Lean 4 with Mathlib.

1. **Two-move games, any dimension.** For non-zero moves u, v: strip the maximal multiple of u+v from the position, and let
   m_u, m_v be the number of times u, v can then be subtracted. The nim-value is 0 if both are even, 2 if one is odd and the
   other is even and positive, and 1 otherwise. (This uses the periodicity G(x+u+v) = G(x), Lemma 3.2 of
   Danai–Ellis–Thanatipanonda 2026; your P-positions are the case of value 0.)

2. **Symmetric additive three-move, a ≤ b ≤ 2a** (your Proposition 47). For S = {(a,b),(b,a),(a+b,a+b)} the full
   nim-values: G(P + (2a+b, a+2b)) = G(P) exactly when y − x ≥ −2(b−a), an explicit value (0–3) on the region where neither
   (2a+b, a+2b) nor (a+2b, 2a+b) fits, and diagonal period 3(a+b) near the diagonal. Proved for all a ≤ b ≤ 2a.

3. **The same game for b > 2a, linear regimes (2m−1)a ≤ b ≤ 2ma, m ≥ 2.** Conjecturally, with w = (2ma+b, 2mb+a):
   (A) G(P+w) = G(P) for all P on or above the diagonal (false just below it);
   (B) in the band 0 ≤ y−x < (2m−1)(b−a), x ≥ 2ma+b, the values have diagonal period (2m+1)(a+b);
   (C) just below the diagonal the translation by w acts as the identity or as the swap 1 ↔ 3.
   I can prove a reduction of (A) and (B) to a finite window for every a ≤ b, and I have machine-checked (A) and (B) for
   60 individual games (all a ≤ 5 with m = 2, 3, 4), including (a,b) = (1,5) from your Figure 16. I have no proof for
   general a, b, and nothing in the quadratic regimes.

My questions: is any of 1–3 known or in preparation, and is there related work I should cite beyond your 2024 paper, your
paper with Manabe on additive subtraction games, and Danai–Ellis–Thanatipanonda?

I would be glad to send the Lean sources and a short write-up.

With thanks and best regards,
[name]

---
Notes before sending: (i) replace "60" by the number actually verified (see `results.md`); (ii) the work was done with heavy
AI assistance — say so in whatever way you consider appropriate; (iii) attach nothing until asked.
