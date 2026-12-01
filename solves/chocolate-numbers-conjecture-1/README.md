# Chocolate numbers mod p: Conjecture 1 is true

**Source.** Ji, Khovanova, Park and Song, *Chocolate Numbers*, [arXiv:1509.06093](https://arxiv.org/abs/1509.06093) (J. Integer Sequences 19 (2016), Article 16.1.7), Conjecture 1. OEIS [A261747](https://oeis.org/A261747).

B_n is the number of ways to break a 2 × n chocolate bar into unit squares:
B_1 = 1 and B_n = (2n−2)! + Σ_{m=1}^{n−1} C(2n−2, 2m−1) B_m B_{n−m}.

> **Conjecture 1.** B_n mod p is eventually 0 if and only if p = 2, p = 5 or p ≡ ±1 (mod 5).

The paper proved the cases p = 2, 5 and 11.

## Result
**Conjecture 1 holds for every prime p.**
- **"If" (Part I):** for p = 5 and every p ≡ ±1 (mod 5), B_n ≡ 0 (mod p) as soon as n > i₀·p, where i₀ is any root of 4i² − 2i − 1 ≡ 0 (mod p).
- **"Only if" (Part II):** for every p ≡ ±2 (mod 5) with p ≠ 2, B_n ≢ 0 (mod p) for infinitely many n.
- The case p = 2 is proved in the paper.

**Method.**
1. The exponential generating function satisfies the Riccati equation g′ = g² + 1/(1−x²).
2. The substitution g = −u′/u linearizes it to (1−x²)u″ + u = 0, which has an explicit integer solution u.
3. The rest of the argument works in the divided-power (Hurwitz) series ring mod p:
   - for p ≡ ±1 mod 5, u mod p is a polynomial, and therefore so is g;
   - for p ≡ ±2 mod 5, u splits into two "exponentials", and their independence rules out a polynomial g.

## Verification status

| Check | Status |
|---|---|
| Lean 4 (`Proof.lean`) | **Both parts verified**: `partI` (eventual vanishing when 4i²−2i−1 has a root mod p), `partII` (for p ≠ 2 with no root, B_n is not eventually 0), and `partII_hyp_two_needed` (p = 2 must be excluded there: the paper's p = 2 case). Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`. The step "a root exists iff p = 5 or p ≡ ±1 mod 5" is standard quadratic reciprocity and is not formalized. |
| Referee 1 (Claude, independent instance) | Part I: all steps CONFIRMED ([report](review_claude_1/REVIEW.md)) |
| Referee 2 (Claude, independent instance) | Part II: all steps CONFIRMED ([report](review_claude_2/REVIEW.md)) |
| Second model family referee | Pending |
| Computation | `verify.py` checks the Part I bound for p ≤ 89. `onlyif.py` checks the Part II obstruction for 24 primes up to 197. Each referee wrote its own check code. |
| Prior work | No earlier proof of Conjectures 1–3 found (arXiv, Semantic Scholar, OEIS history, Zenodo, GitHub, web). |

Conjectures 2 and 3 of the paper (eventual periodicity and the period length) remain open here.

AI-assisted; not peer-reviewed by humans.
