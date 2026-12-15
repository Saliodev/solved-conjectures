# OEIS A111773: a(p) ≡ 1 (mod p) for odd primes p

**Source.** OEIS [A111773](https://oeis.org/A111773) (N. J. A. Sloane, Nov. 2005, after R. C. Schroeppel). a(n) is the number of operations ∗ on an n-element labelled set that satisfy:
- x∗x = x;
- x∗y = y∗x;
- (x∗y)∗(z∗w) = (x∗z)∗(y∗w).

The sequence begins 1, 2, 10, 92, 1321, 27882, 819330. The entry states: "Empirically satisfies the relation a(P)=1 (mod P) for primes odd P."

**Theorem.** For every odd prime p, a(p) ≡ 1 (mod p). Moreover, the midpoint x∗y = (x+y)/2 is the only translation-invariant average system on ℤ/p.

## Proof
1. **Reduction.** Label the elements by ℤ/p. The map T(∗)(x,y) = ((x−1)∗(y−1)) + 1 permutes the valid tables, and Tᵖ = id. Every orbit therefore has size 1 or p, so a(p) ≡ N (mod p). Here N is the number of tables fixed by T, the translation-invariant ones, which satisfy (x+t)∗(y+t) = x∗y + t.
2. **Cancellation.** Let ∗ be a translation-invariant average system. Then y ↦ a∗y is injective.

   (GPT's argument.) Suppose a∗b = a∗c with d = c−b ≠ 0. Translation gives (a+y−b)∗y = (a+y−b)∗(y+d) for every y.
   - Balanced products of 2ᵏ inputs are symmetric in all inputs: commutativity and mediality generate S₄, and induction does the rest.
   - Take such a product whose inputs contain two complete copies of ℤ/p. Each input y can be moved to y+d, and hence to y+1, as long as the other inputs contain every element.
   - Shift every input by 1 in two stages, using one copy as the partners while the other copy moves. The product does not change, yet translation invariance says it increases by 1. This is a contradiction.

   (Lean route, shorter.)
   - Mediality, idempotence and commutativity give: if a∗y = a∗y′, then (a∗b)∗y = (a∗y)∗(b∗y) = (a∗y′)∗(b∗y) = (a∗b)∗(y∗y′) = (a∗y)∗(b∗y′) = (a∗y′)∗(b∗y′) = (a∗b)∗y′.
   - Choose b with s = 0∗b ≠ 0. Translation gives a∗(a+b) = a+s, so every identification made by a∗_ is also made by (a+s)∗_.
   - Iterating, every c∗_ identifies y and y′. Then y = y∗y = y∗y′ = y′∗y = y′∗y′ = y′.
3. **Group structure.**
   - h(x) = 0∗x is a bijection, and h(x∗y) = (0∗0)∗(x∗y) = (0∗x)∗(0∗y), so h respects ∗.
   - x⊕y = h⁻¹(x∗y) is commutative and medial, with identity 0. Hence it is associative: (x⊕y)⊕z = (x⊕y)⊕(0⊕z) = (x⊕0)⊕(y⊕z).
   - Finally h(x)⊕h(x) = x, so ∗ is the midpoint for ⊕.
4. **⊕ is ordinary addition.**
   - (GPT) (ℤ/p,⊕) is cyclic of order p. Translation becomes a midpoint-preserving, fixed-point-free permutation, hence x ↦ x+β, and so the isomorphism is x ↦ βx.
   - (Lean) ρ(x) = σ₁⁻¹(x+1) is a ⊕-additive permutation with ρ(0) = 0 and ρᵖ = id. The same fixed-point count mod p forces ρ = id, so ⊕ = +.

   Either way, x∗y = (x+y)/2.
5. **Conclusion.** The midpoint is valid and translation-invariant, so N = 1 and a(p) ≡ 1 (mod p). ∎

## Verification
- `check.py` (our own code):
  - a brute-force count gives a(1..5) = 1, 2, 10, 92, 1321, matching OEIS, so the definition is read correctly;
  - for p = 3, 5, 7, 11, 13, the midpoint is the only translation-invariant medial table.
- **Lean 4** (`lean/Main.lean`):
  - `A111773 : ∀ p prime, p ≠ 2 → a p % p = 1`, where `a n` is the Finset card over all tables `Fin n → Fin n → Fin n`;
  - also `a_one`, `a_two`;
  - axioms: propext, Classical.choice, Quot.sound only (`lean/Axioms.lean`).

## Credit and novelty
- The proof was found by an OpenAI GPT model. Claude checked it and wrote the Lean formalization, which uses a shorter cancellation argument.
- **Literature check:**
  - the OEIS entry and its history still say "Empirically";
  - a web search found no proof;
  - the closest work, Howroyd (1973) on cancellative medial groupoids, does not address this congruence;
  - GitHub code search was not done.
