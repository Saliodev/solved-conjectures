# PROOF of the Brent-Glasser-Guttmann conjecture: r_k = 2^{6k} d_k is in Z

Notation and definitions are as in STATEMENT.md (arXiv:1812.00316). Throughout, h = 1/n.

**Theorem 1.** For every k >= 0, r_k = 2^{6k} d_k is in Z. Moreover r_k is in 2Z for k >= 1.

**Theorem 2 (part of Remark 12).** For every k >= 0,
r_k = (-7)^k binom(2k,k) + 16*[k=2] (mod 32).
In particular r_k = binom(2k,k) (mod 32) for all k >= 3, and v_2(r_k) = s_2(k) whenever s_2(k) <= 4.

The sign claim r_k < 0 for k >= 3 in Remark 12 is **not** proved here.

## 0. Idea (motivation only, not used in the proofs)
Write M_{kappa,mu} and W_{kappa,mu} for the Whittaker functions. By Lemmas 1-2 of the paper and Kummer's
transformation U(n,0,1) = U(n+1,2,1),
rho_n = -Gamma(n) M_{-n,1/2}(1) W_{-n,1/2}(1).
Here M_{-n,1/2} and W_{-n,1/2} solve y'' = Q_n y with Q_n = n/z + 1/4. The product P = Gamma(n) M W of two solutions
with Wronskian w = -1/n satisfies the Ermakov-Pinney equation 2PP'' - P'^2 - 4QP^2 + w^2 = 0. In the large-n regime
this equation determines P **algebraically**: the leading term is P ~ 1/(2 n sqrt Q), and the corrections come from
a square root. The paper's difference equation in n determines d_k only after division by 8k, which is where its
k! comes from. The square root of 1 + 4y has integer coefficients, and this gives integrality. Sections 1-3 turn
this into a purely formal argument. Only the paper's own Lemma 15 and recurrence (rho-rec1) are used, together with
two rational-function identities that are checked exactly by computer algebra.

## 1. The formal ring and the formal Pinney series

Let A = Q[z^{1/2}, z^{-1/2}]((h^{1/2})). This is the ring of formal Laurent series in h^{1/2} whose coefficients are
Laurent polynomials in z^{1/2}. Put n := h^{-1}. Let ' = d/dz act coefficientwise. It is a derivation of A with n' = 0.

**Shift.** Define tau: A -> A by tau(h^{1/2}) = h^{1/2}(1-h)^{-1/2} (binomial series) and tau = id on coefficients.
Each h^{a/2} maps to h^{a/2}(1-h)^{-a/2}, which has the same h-adic order, so tau extends h-adically. It is a ring
endomorphism, it commutes with ', and it satisfies tau(h) = h/(1-h), i.e. tau(n) = n-1. So tau^j is "n -> n-j" with
re-expansion in powers of h. This is exactly the substitution used in the paper's proof of Lemma 15. The evaluation
ev_1: A -> Q((h^{1/2})), z^{1/2} -> 1, is a ring homomorphism and commutes with tau.

For m = n - j (j >= 0) put g_m := tau^j(h) = 1/m, and m^{-3/2} := tau^j(h^{3/2}). Note that
Q[z,1/z][[g_m]] = Q[z,1/z][[h]] as subrings of A. Define

  C_m := { z^{1/2} m^{-3/2} V : V in Q[z,1/z][[g_m]], V has constant term 1/2 },
  Pin_m(Y) := 2 Y Y'' - (Y')^2 - 4 (m/z + 1/4) Y^2 + 1/m^2.

Every m - i (i an integer) is a unit of A, and so is every element of C_m.

**Lemma A.** For Y = z^{1/2} m^{-3/2} V,
  Pin_m(Y) = -m^{-2} ( 4V^2 - 1 - g_m E(V) ),  E(V) := 2zVV'' - zV'^2 + VV' - (3/(4z))V^2 - zV^2.
Consequently Pin_m has exactly one zero in C_m. Write P^F for the zero in C_n. Then tau^j P^F is the zero in C_{n-j}.

*Proof.* The identity is a direct computation (verify.py, check (1a)). It uses only (z^{1/2})' = z^{-1/2}/2 and
(m^{-3/2})^2 = m^{-3}. Write V = sum_k V_k g_m^k. The coefficient of g_m^k in 4V^2 - 1 - g_m E(V) is
4 sum_{i=0}^k V_i V_{k-i} - [k=0] - [g_m^{k-1}]E(V). For k = 0 this forces V_0^2 = 1/4, and V_0 = 1/2 by the
definition of C_m. For k >= 1 it reads 4V_k + (terms in V_0..V_{k-1}) = 0, so V_k is uniquely determined and lies in
Q[z,1/z]. This gives existence and uniqueness. Applying tau^j (a ring map commuting with ', with tau^j n = n-j) gives
Pin_{n-j}(tau^j P^F) = tau^j(Pin_n P^F) = 0, and tau^j P^F is in C_{n-j}. []

Write P^F = z^{1/2} h^{3/2} V(z;h) with V = sum_k V_k(z) h^k and V_0 = 1/2.

## 2. The ladder and the recurrence

Let L = Q(z,n)(P,D) be the rational function field, with the derivation delta given by
delta z = 1, delta n = 0, delta P = D, and
  delta D = (D^2 + 4(n/z+1/4)P^2 - 1/n^2)/(2P)
(this is "P'' from Pin_n(P) = 0"). Let L_0 = Q[z,n,P,D][1/z,1/n,1/(n-1),1/(n-2),1/(n-3),1/P]. Then L_0 is a
delta-stable subring. Define the down-ladder
  R_m(Y,Y') := [((z+2m)Y - zY')^2 - z^2/m^2] / (4 (m-1)^2 Y).
In L put S1 := R_n(P,D), S2 := R_{n-1}(S1, delta S1), S3 := R_{n-2}(S2, delta S2), and
  rec := n^2(n-1)(2n-3) P - (n-1)(2n-1)(3n^2-5n+1) S1 + (n-2)(2n-3)(3n^2-5n+1) S2 - (n-2)(n-3)^2(2n-1) S3.

**Identity 1** (exact; verify.py check (2)): 2 S1 delta^2 S1 - (delta S1)^2 - 4((n-1)/z+1/4) S1^2 + 1/(n-1)^2 = 0 in L.

**Identity 2** (exact; verify.py checks (3a) and (3b)): in reduced form, S1, S2, S3 and rec lie in L_0. Their
denominators are 4Pn^2(n-1)^2, 4Pn^2(n-1)^2(n-2)^2, 4Pn^2(n-1)^2(n-2)^2(n-3)^2 and 4Pn^2(n-1)^2(n-2). Writing
rec = N/(4Pn^2(n-1)^2(n-2)) with N in Q[z,n,P,D], the polynomial N(1,n,P,D) is identically 0.

The checks use exact arithmetic in sympy's sparse field QQ(z,n,P,D). They do not sample points.

(Conceptually, Identity 1 holds because L_m y = ((z/2+m)y - zy')/(m-1) is the Whittaker ladder: it maps solutions of
y'' = Q_m y to solutions of y'' = Q_{m-1} y, and R_m is the induced map on products with normalised Wronskian.
Identity 2 is the symmetric square of the three-term recurrence of a_n and b_n, at z = 1. The proof does not
depend on this interpretation.)

**Specialisation.** Let m = n-j and let Y be in C_m with Pin_m(Y) = 0. There is a unique ring homomorphism
phi: L_0 -> A with z -> z, n -> m, P -> Y, D -> Y'. It exists because z, m, m-1, m-2, m-3 and Y are units of A.
Moreover phi∘delta = '∘phi. Both sides are phi-derivations L_0 -> A that agree on the generators: on D, this is
phi(delta D) = (Y'^2 + 4Q_m Y^2 - 1/m^2)/(2Y) = Y'', since Pin_m(Y) = 0. A derivation of a localised polynomial ring is
determined by its values on generators.

**Lemma B.** If Y is in C_m and Pin_m(Y) = 0, then R_m(Y,Y') is in C_{m-1} and Pin_{m-1}(R_m(Y,Y')) = 0. Hence
R_{n-j}(tau^j P^F, (tau^j P^F)') = tau^{j+1} P^F for all j >= 0.

*Proof.* Applying phi to Identity 1 gives Pin_{m-1}(R_m(Y,Y')) = 0. For membership, write Y = z^{1/2} m^{-3/2} V.
Then (z+2m)Y - zY' = z^{1/2} m^{-1/2} B with B = 2V + g_m((z-1/2)V - zV'), and B has constant term 1. So
  R_m(Y,Y') = z^{1/2} m^{1/2} (B^2 - z g_m) / (4 (m-1)^2 V)
            = z^{1/2} (m-1)^{-3/2} * (1+g_{m-1})^{1/2} * (B^2 - z g_m)/(4V).
Here m^{1/2}(m-1)^{-1/2} = (1 + g_{m-1})^{1/2}, consistently with the definition of the half powers through tau.
The last two factors lie in Q[z,1/z][[g_{m-1}]], with constant terms 1 and 1/(4*(1/2)) = 1/2. So R_m(Y,Y') is in
C_{m-1}. The second statement follows from the uniqueness in Lemma A. []

**Proposition C.** Put rho^F := -ev_1(P^F) in Q((h^{1/2})), and let rho^F_{n-j} := -ev_1(tau^j P^F). Then rho^F
satisfies (rho-rec1) identically, as an identity in Q((h^{1/2})) with n = 1/h.

*Proof.* Take j = 0, Y = P^F, and phi as above. We have phi(S1) = R_n(P^F) = tau P^F by Lemma B. The relation
4(n-2)^2 S1 S2 = ((z+2(n-1))S1 - z delta S1)^2 - z^2/(n-1)^2 holds among elements of L_0. Applying phi, and
cancelling the unit phi(S1) = tau P^F, gives phi(S2) = R_{n-1}(tau P^F) = tau^2 P^F by Lemma B. In the same way
phi(S3) = tau^3 P^F. So phi(rec) = sum_j c_j(n) tau^j P^F =: Rec, where c_j(n) are the coefficients of (rho-rec1).
From rec * 4Pn^2(n-1)^2(n-2) = N in L_0 we get
  ev_1(Rec) * 4 ev_1(P^F) n^2(n-1)^2(n-2) = ev_1 phi(N) = N(1, n, ev_1 P^F, ev_1 P^F') = 0.
The factor 4 ev_1(P^F) n^2(n-1)^2(n-2) is nonzero, since its leading term is 2h^{-7/2}. The ring Q((h^{1/2})) is a
field, so ev_1(Rec) = 0, which is (rho-rec1) for -rho^F. The recurrence is linear, so it also holds for rho^F. []

## 3. Identification with the paper's d_k

By Prop. C, rho^F = -h^{3/2} sum_k V_k(1) h^k = -(1/(2 n^{3/2})) sum_k d^F_k n^{-k}, where d^F_k := 2V_k(1) and
d^F_0 = 1. This formal series satisfies (rho-rec1), equivalently (sigma-rec1) for sigma = n rho. The paper's Lemma 15
shows the following. Substitute a series -2 sigma_n = sum_j e_j n^{-j-1/2} into (sigma-rec1), with shifted terms
expanded in h; this is exactly tau^j. Then the e_j-term contributes 8j h^{j+2} + O(h^{j+3}) after division by h^{1/2}.
This is re-checked symbolically in verify.py check (4): applying (sigma-rec1) to n^{-1/2-k} gives leading coefficient
8k. Hence, by linearity, a formal solution with e_0 = 1 is unique. The paper's d_k form such a solution (Lemma 15,
from Corollary 10 and (rho-rec1)). So **d_k = d^F_k = 2 V_k(1)** for all k.
(As a cross-check, verify.py checks equality with Cor. 16 for k <= 200 and with Cor. 10 (the c_m convolution) for
k <= 40.)

## 4. Integrality (proof of Theorem 1)

Put W(z;x) := 2V(z; 64x) = sum_k W_k x^k, so W_k = 2*64^k V_k and W_0 = 1. Lemma A gives 4V^2 = 1 + hE(V). Since E is
homogeneous quadratic, E(V) = E(W)/4, and with h = 64x we have 16E(W) = 4H(W) (verify.py check (1b)), where
  H(W) := 8zWW'' - 4zW'^2 + 4WW' - (3/z)W^2 - 4zW^2.
So
  W^2 = 1 + 4x H(W).                                                   (*)
**Claim.** W_k is in 2Z[z,1/z] for every k >= 1.
Induction on k: [x^k] of (*) gives
  2W_k = 4 [x^{k-1}]H(W) - sum_{0<i<k} W_i W_{k-i}.
H has integer coefficients and d/dz preserves Z[z,1/z], so [x^{k-1}]H(W) is in Z[z,1/z] by induction (it involves
only W_0..W_{k-1}). The sum equals 2 sum_{0<i<k/2} W_i W_{k-i} + [k even] W_{k/2}^2, and every product in it is
divisible by 4. So the sum is divisible by 4, and W_k = 2[x^{k-1}]H - (sum)/2 is in 2Z[z,1/z]. For the base case
k = 1, W_1 = 2H(1) = -6/z - 8z. []

Finally r_k = 64^k d_k = 64^k * 2V_k(1) = W_k(1), which is in Z, and in 2Z for k >= 1. **This proves Conjecture 11.**
(For example, W_1(1) = -14 and W_2(1) = 86.)

## 5. Congruences mod 32 (proof of Theorem 2)

Congruences below are coefficientwise in Z[z,1/z][[x]]. Let g := 3/z + 4z and S := (1+4xg)^{-1/2} =
sum_k (-1)^k binom(2k,k) g^k x^k. Then S is in 1 + 2xZ[z,1/z][[x]] and S^2 = (1+4xg)^{-1}. Write W = 1 + 2U.

(i) We have 8zWW'' = 16zWU'' = 0, 4zW'^2 = 16zU'^2 = 0, and 4WW' = 8U' + 16UU' = 8U' (mod 16). So H = 8U' - gW^2
(mod 16). By (*), W^2 (1 + 4xg) = 1 + 32xU' (mod 64), hence W^2 = S^2 + 32xU' (mod 64), using S^2 = 1 (mod 2).

(ii) *Square-root lemma.* Let X, Y be in 1 + 2xZ[z,1/z][[x]] with X^2 = Y^2 (mod 2^{e+1}). Then
(X-Y) * 2(1+T) = 0 (mod 2^{e+1}), where 1+T = (X+Y)/2 is a unit of Z[z,1/z][[x]]. Hence X = Y (mod 2^e).

(iii) By (i), W^2 = S^2 (mod 32), so W = S (mod 16) by (ii). Put T := S(1+16xU'). Then
T^2 = S^2 + 32xU' = W^2 (mod 64), so W = T = S + 16xU' (mod 32) by (ii).

(iv) Since W = S + 16Y for some Y, U' = S'/2 + 8Y' = S'/2 (mod 8). Also
S'/2 = sum_k (-1)^k k (binom(2k,k)/2) g^{k-1} g' x^k. The number k*binom(2k,k)/2 is odd only for k = 1, because
binom(2k,k)/2 is odd exactly when k is a power of 2. So U' = -g'x = x z^{-2} (mod 2), using g' = 4 - 3z^{-2}.

Hence **W = S + 16 x^2 z^{-2} (mod 32)**. Evaluating at z = 1 (a ring map Z[z,1/z] -> Z), with g(1) = 7, gives
r_k = (-7)^k binom(2k,k) + 16[k=2] (mod 32).

For k >= 3, ((-7)^k - 1) binom(2k,k) = 0 (mod 32). Indeed v_2(binom(2k,k)) = s_2(k) (Kummer). If k is odd, then
v_2((-7)^k - 1) = v_2(7^k + 1) = 3 and s_2(k) >= 2. If k is even, then v_2(7^k - 1) = 3 + v_2(k) >= 4 and
s_2(k) >= 1. So r_k = binom(2k,k) (mod 32) for k >= 3, and then v_2(r_k) = s_2(k) whenever s_2(k) <= 4. Directly,
r_1 = -14 and r_2 = 86. []

## 6. What is verified, and how
`verify.py` (run as `python verify.py 200 40`, about 19 min; output in `verify_output.txt`, ALL CHECKS PASSED) checks the following:
- the algebraic identities of Lemma A and of (*);
- Identities 1 and 2, by exact rational-function arithmetic, together with the denominators used in Prop. C;
- the leading coefficient 8k used for uniqueness;
- the integer recursion (*): it asserts the evenness at every step, and r_k = W_k(1) agrees with the paper's
  Cor. 16 values for k <= 200 and with the Cor. 10 / Thm 3 values for k <= 40;
- the mod 16 and mod 32 statements of Section 5 for k <= 200.

Empirical observations, not proved here: v_2(r_k) = s_2(k) for all 1 <= k <= 200, and r_k < 0 for 3 <= k <= 200.

**Dependencies on the paper.** Only two of the paper's results are used: the existence of the asymptotic expansion
with coefficients d_k (Cor. 10, from Thm 3 / Temme), and the exact recurrence (rho-rec1), which give Lemma 15.
Everything else is self-contained.

## 7. Note on (rho-rec1) (added after referee review)
The paper states (rho-rec1) without proof. Independent referee check (review_claude_1/ref_check.py, part E):
for n >= 4 it is a symbolic identity for products u_n v_n of any two solutions of the 3-term recurrence
n y_n - (2n-1) y_{n-1} + (n-2) y_{n-2} = 0. This was checked exactly, with G left symbolic, for 3 <= n < 40;
the boundary case uses b_2's inhomogeneity, handled with the explicit values. So (rho-rec1) holds as used.
