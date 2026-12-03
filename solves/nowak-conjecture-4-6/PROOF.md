# Nowak's Conjecture 4.6: proof

**Source.** A. W. Nowak, *Distributive Mendelsohn triple systems and the Eisenstein integers*, arXiv:1908.04966 (2019), Conjecture 4.6 (p. 19):
for k ≥ 3, Lin(Z[ζ]/(1+ζ)^{2k+1}, R) ≅ Lin(M, T^ψ), where M = Z/3^k ⊕ Z/3^{k+1}; moreover l(3^n) = P(n).
The paper checks k ≤ 2 (Prop. 4.5).

Notation: E = Z[ζ] = Z[X]/(X²−X+1), π = 1+ζ, T = [[2,−1],[3,−1]], and Lin(G,R) is the quasigroup x*y = Rx + (I−R)y.

## Theorem
For every k ≥ 1:
- every additive endomorphism R of G_k = Z/3^k ⊕ Z/3^{k+1} with R² − R + I = 0 is conjugate by an additive automorphism to T;
- (G_k, R) ≅ E/(π^{2k+1}) as E-modules.

Hence Conjecture 4.6 holds. Linear MTS of order 3^n are counted by p(n).

## Proof
1. **Module summands.** Letting ζ act as R makes G_k an E-module. E is Euclidean, π² = 3ζ with ζ a unit, and E/(π) ≅ F_3. The structure theorem gives G_k ≅ ⊕ E/(π^{r_i}) with Σ r_i = 2k+1.
2. **Only one summand.** dim_{F_3} G_k/3G_k = 2, and each E/(π^r) contributes min(r,2). So either there is one summand, or two summands with r = 1, of order 9 < 3^{2k+1}. Hence G_k ≅ E/(π^{2k+1}).
3. **The matrix.** In E/(π^{2k+1}), the elements e = −π and f = 1 give cyclic coordinates of orders 3^k and 3^{k+1}. Since ζ² = ζ − 1, ζe = 2e + 3f and ζf = −e − f, which is exactly T.
4. **Count.** Let h be a quasigroup isomorphism Lin(G,R) → Lin(G',S). After a translation, h(0) = 0. Then h(Rx) = S h(x) and h((I−R)y) = (I−S)h(y). Both R and I−R are invertible, so h is additive and E-linear. Thus quasigroup classes are E-module classes of order 3^n, i.e. partitions of n. ∎

## Verification
- **Lean 4** (`Proof.lean`): `Nowak.nowak_matrix` and `Nowak.nowak_quasigroup` prove, for every k ≥ 1, the conjugacy to T and the quasigroup isomorphism. Axioms: propext, Classical.choice, Quot.sound only, with no sorry and no native_decide. The Lean proof is elementary, with no PID theory: it uses the basis f = (0,1), e = −(f + Rf).
- **Not formalized in Lean:** the identification of the additive group of E/(π^{2k+1}) with G_k (step 3), and the p(n) count (step 4).
- **verify.py:** brute force for k = 1, 2. There are 6 and 54 such R, all conjugate to T; the 6 for k = 1 match the paper's Example 4.10.

## Credit and novelty
- The proof was found by an OpenAI GPT model and checked independently by Claude (proof review, brute force, Lean).
- **Literature check:**
  - Matrix part: no prior resolution found. arXiv has v1 only, and the one citing paper does not address it.
  - p(n) count: follows from known theory, but we found no source that states it.
