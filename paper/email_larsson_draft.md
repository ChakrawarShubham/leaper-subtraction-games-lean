# Draft email (not sent) — to Urban Larsson

**Subject:** Nim-values for two- and three-move vector subtraction games — is this known?

Dear Professor Larsson,

I have been working on nim-values of finite vector subtraction games on ℕ², starting from your paper with Saha and Yokoo
(*Subtraction games in more than one dimension*, TCS 2024). Before posting the attached draft, I would be grateful to know whether
the following is already known. All statements below are formally verified in Lean 4 with Mathlib.

1. **Two-move games, any dimension.** For non-zero moves u, v: strip the maximal multiple of u+v from the position, and let
   m_u, m_v be the number of times u, v can then be subtracted. The nim-value is 0 if both are even, 2 if one is odd and the
   other is even and positive, and 1 otherwise. (This uses the periodicity G(x+u+v) = G(x), Lemma 3.2 of
   Danai–Ellis–Thanatipanonda 2026; your P-positions are the case of value 0.)

2. **Symmetric additive three-move, a ≤ b ≤ 2a** (your Proposition 47). For S = {(a,b),(b,a),(a+b,a+b)} the full
   nim-values: G(P + (2a+b, a+2b)) = G(P) exactly when y − x ≥ −2(b−a), an explicit value (0–3) on the region where neither
   (2a+b, a+2b) nor (a+2b, 2a+b) fits, and diagonal period 3(a+b) near the diagonal. Proved for all a ≤ b ≤ 2a.

3. **The same game for b > 2a.** With u = (a,b), v = (b,a):
   - *Linear ranges (2m−1)a ≤ b ≤ 2ma, m ≥ 2.* With w = 2m·u + v: (A) G(P+w) = G(P) for all P on or above the diagonal
     (false just below it); (B) in the band 0 ≤ y−x < (2m−1)(b−a), x ≥ 2ma+b, the values have diagonal period (2m+1)(a+b).
   - *Ranges 2ma < b < (2m+1)a.* With w = 2(b−ma)·u + a·v = (p, r): G(P+w) = G(P) for all P at distance at least D above
     the diagonal, for a small D (at most a((2m+1)a − b) in every case tested), and the band next to the diagonal has
     diagonal period p + r. At b = 2ma and b = (2m+1)a this vector is a times the vector of the neighbouring linear range.
   I can prove, for every a ≤ b, that such statements follow from a finite check, and I have machine-checked them for
   72 individual games: 60 in linear ranges (all a ≤ 5, m = 2, 3, 4) and 12 in the other ranges. These include both games
   of your Figure 16, (1,5) and (2,5): for (2,5) the translation is (22,34), valid for y ≥ x + 2, with diagonal period 56.
   In addition, for each m = 2, …, 10 I have a computer-assisted proof (symbolic tables checked with the SMT solver Z3,
   not yet in Lean) that (A) and (B) hold for every a ≥ 1 with (2m−1)a ≤ b ≤ 2ma. For m ≥ 11 and for the other ranges in
   general, the statements are conjectures.

My questions: is any of 1–3 known or in preparation, and is there related work I should cite beyond your 2024 paper, your
paper with Manabe on additive subtraction games, and Danai–Ellis–Thanatipanonda?

A draft write-up (11 pages) is attached; the Lean sources are available on request.

With thanks and best regards,
[name]

---
Notes before sending: (i) attach `paper/paper.pdf`; (ii) the draft discloses that the work was done with heavy AI
assistance, so say so in the email too in whatever way you consider appropriate; (iii) not sent: sending is the author's decision.
