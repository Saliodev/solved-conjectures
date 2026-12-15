# OEIS A111773 (Sloane–Schroeppel 2005): a(p) ≡ 1 (mod p) for every odd prime, proved

**Source:** [A111773](https://oeis.org/A111773), Nov. 2005. It counts the binary operation tables on n labelled elements that satisfy the "average system" axioms of R. C. Schroeppel:
- x∗x = x;
- x∗y = y∗x;
- (x∗y)∗(z∗w) = (x∗z)∗(y∗w).

The entry has said "Empirically satisfies the relation a(P)=1 (mod P) for primes odd P" since 2005.

**Result:** a(p) ≡ 1 (mod p) for every odd prime p. The condition is needed, since a(2) = 2. On ℤ/p, the midpoint (x+y)/2 is the only average system that is invariant under translation.

**Method:** a pure proof, with no enumeration.
1. Translation by 1 permutes the valid tables with period p, so a(p) ≡ #(translation-invariant tables) (mod p).
2. A translation-invariant average system is cancellative.
3. It is then the midpoint of an abelian group structure, which must be ordinary addition.

**Lean 4:** [lean/Main.lean](lean/Main.lean) proves `theorem A111773 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : a p % p = 1`. Here `a n` is the honest count over all n^(n²) tables on `Fin n`. Axioms: propext, Classical.choice, Quot.sound only. There is no sorry and no native_decide.

**Docs:** [PROOF.md](PROOF.md), [paper.pdf](paper.pdf), [check.py](check.py) ([output](check.out)).

**Credit:** proof by an OpenAI GPT model; independent check and Lean formalization (with a shorter uniqueness argument) by Claude.
