# Referee report: claimed proof of the Brent-Glasser-Guttmann conjecture (arXiv:1812.00316, Conj. 11)

Files reviewed: `STATEMENT.md` and `PROOF.md`, checked against `src/rpb271v3.tex`. The author's scripts were not reused.
Independent code: `referee/ref_check.py`, with output in `referee/ref_check_output.txt` (ALL PASS, about 2.5 min).

## 1. Statement audit: CONFIRMED
- In the tex, rho_n := a_n b_n (Sec. 5). Cor. `cor:product` gives rho_n ~ -(1/(2n^{3/2})) sum d_k n^{-k} with
  d_k = sum_{j=0}^{2k} (-1)^j c_j c_{2k-j}, where c_m comes from Thm `thm:ckdirect`. r_k := 2^{6k} d_k, and
  Conj. `conj:rkinteger` states "r_k in Z for all k >= 0". STATEMENT.md reproduces these faithfully, including
  (rho-rec1), (sigma-rec1), Lemma 15, Cor. 16/17 and Remark 12.
- Theorem 1 of PROOF.md is exactly Conjecture 11, plus evenness. Theorem 2 proves the mod-32 part of Remark 12.
  The sign part (r_k < 0) is explicitly not claimed.

## 2. Step-by-step audit

### (a) Ermakov-Pinney / Lemma A: CONFIRMED
- I re-derived the identity Pin_m(z^{1/2} m^{-3/2} V) = -m^{-2}(4V^2 - 1 - g_m E(V)) with sympy (PASS).
- Uniqueness: at order g^k, the term 4*sum V_iV_{k-i} contains 8V_0V_k = 4V_k. So V_k = (1/4)(...) is forced, and
  V_0 = 1/2 is fixed by the definition of C_m. The solution is purely algebraic, with no analytic input.
- The ring A = Q[z^{±1/2}]((h^{1/2})) and the shift tau (h^{1/2} -> h^{1/2}(1-h)^{-1/2}) are well defined. tau is an
  h-adically continuous ring endomorphism, commutes with d/dz, and ev_1 is a ring homomorphism that commutes with tau.
  The units claimed (z, m-i, elements of C_m) are units, because their leading coefficients are units of Q[z^{±1/2}].

### (b) W = 2V(z;64x), W^2 = 1 + 4xH(W), integrality: CONFIRMED
- H = 4E, so 4V^2 = 1 + hE(V) becomes W^2 = 1 + 16xE(W) = 1 + 4xH(W). I checked this by hand.
- Division by 2: 2W_k = 4[x^{k-1}]H(W) - sum_{0<i<k} W_iW_{k-i}. By induction, every product in the sum is
  individually in 4Z[z^{±1}], so the sum divided by 2 is in 2Z[z^{±1}]. [x^{k-1}]H only involves W_0..W_{k-1} and
  has integer coefficients, including the 3/z term. So W_k is in 2Z[z^{±1}]. The argument is correct; the pairing
  remark in PROOF.md is not even needed. Base case: W_1 = -6/z - 8z.
- Independently, I solved the rational recursion for V_k (not the integer W recursion) and checked that
  2*64^k V_k has even integer coefficients for 1 <= k <= 60.

### (c) Identification 2V_k(1) = d_k: CONFIRMED
- Identity 1 (the ladder R_n maps Pinney_n zeros to Pinney_{n-1} zeros) and Identity 2 (the (rho-rec1)
  combination of P, S1, S2, S3 has numerator vanishing at z = 1) were re-implemented in exact QQ(z,n,P,D) field
  arithmetic, with delta D defined from Pinney. Both PASS. The denominators match those claimed (4Pn^2(n-1)^2...).
  The numerator is nonzero for general z, so z = 1 is essential, as claimed.
- Specialisation phi: L_0 -> A is legitimate. L_0 is a localised polynomial ring, all inverted elements map to
  units, and phi∘delta = '∘phi holds on generators (on D this uses Pin_m(Y) = 0). Lemma B: I re-derived
  B = 2V + g((z-1/2)V - zV') and the factor (1+g_{m-1})^{1/2}, which is consistent with the tau definition of the
  half powers. Its constant term is 1/2, so R_m(Y) is in C_{m-1}, and uniqueness gives tau^{j+1}P^F.
  Prop. C: cancelling the unit phi(S1) and the nonzero factor 2h^{-7/2}+... in the field Q((h^{1/2})) is valid.
- Uniqueness via 8k: I derived it directly from (rho-rec1). h^3 n^{a} Op[n^{-a}] (a = j+1/2) has vanishing
  h^0 and h^1 coefficients and h^2-coefficient exactly 8j, checked for j <= 400. So a formal solution in
  n^{-1/2}Q[[1/n]] is unique once e_0 is fixed. The half-integer powers and n -> n-1 are handled formally by tau,
  and on the paper's side by the convergent re-expansion (n-i)^{-a} = n^{-a}(1-ih)^{-a} inside an asymptotic
  expansion. Both are rigorous.
- Direct check: d_k computed from Thm 3 + Cor 10 (Bernoulli numbers -> exp(mu) -> c_m -> convolution) equals the
  formal solution of (rho-rec1) and equals W_k(1)/64^k, exactly, for all k <= 60.

### (d) Dependence on the paper: CONFIRMED (with a stated caveat)
- (rho-rec1) is only *stated* in the paper ("In fact, rho_n satisfies..."), not proved. This is harmless. I proved
  it as a generic-n rational identity for products of two solutions of n u_n = (2n-1)u_{n-1} - (n-2)u_{n-2}
  (valid for n >= 4). I also checked it exactly, with G symbolic, for 3 <= n < 40. Only large n matters.
- Cor. 10 is needed so that the conjecture's d_k (defined by the c_m formula) are the true asymptotic coefficients
  of rho_n. Cor. 10 follows from Thm 3, which rests on Temme (2013) for U and M. The b_n half is written out; the
  a_n half is only sketched ("similar"). This is an external dependency on a published, refereed result, not a gap
  in PROOF.md. Numerically, -2n^{3/2}rho_n computed from mpmath hyp1f1/hyperu agrees with sum_{k<8} d_k n^{-k}.
  The remainder is d_8 n^{-8} (ratio 1.095 at n = 200 and 1.009 at n = 2000, with 25 digits agreeing at n = 2000).

## 3. Mod-32 theorem (Section 5): CONFIRMED
I checked every step: (i) H = 8U' - gW^2 (mod 16), so W^2 = S^2 + 32xU' (mod 64); (ii) the square-root lemma, which
uses 2-torsion-freeness and the unit (X+Y)/2; (iii) the lift T = S(1+16xU'); (iv) k*C(2k,k)/2 is odd only for k = 1;
and the 2-adic valuations of 7^k ± 1. Numerically, r_k = (-7)^k C(2k,k) + 16[k=2] (mod 32) for k <= 60 (from W), and
r_k = C(2k,k) (mod 32) for 3 <= k <= 400 (from the formal recurrence). r_k is an integer, and r_k < 0, for all
k <= 400. The sign is an observation only, not proved.

## Minor remarks (no effect on correctness)
- PROOF.md says it uses the paper's (rho-rec1) "proved" in the paper. In fact it is stated without proof there.
  A one-line symmetric-square verification should be added (see ref_check.py, part E).
- The paragraph about sum pairing in Sec. 4 is unnecessary.
- The proof uses computer-algebra identities (Identities 1 and 2). They are finite, exact rational-function
  checks and were reproduced independently.

## Overall verdict: CONFIRMED
The argument is correct and complete, given the paper's Cor. 10 / Thm 3 (Temme's asymptotics). Conjecture 11
(r_k in Z, indeed r_k in 2Z for k >= 1) follows, as does the mod-32 congruence of Remark 12. No errors were found.
