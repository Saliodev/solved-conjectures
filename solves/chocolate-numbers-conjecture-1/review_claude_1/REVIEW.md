# Referee review of ../PROOF.md (if-direction of Conjecture 1, arXiv:1509.06093)

Overall verdict: **The proof is correct.** I found one wording imprecision and no gaps that affect the result.

| # | Item | Verdict |
|---|------|---------|
| 1 | Recurrence and statement match the paper | CONFIRMED |
| 2a | Step 1: Riccati identity g' = g^2 + Q | CONFIRMED |
| 2b | Step 2: linearization, h = -u'/u, uniqueness | CONFIRMED |
| 2c | c_j are integers | CONFIRMED |
| 2d | Root condition, including p = 5 | CONFIRMED |
| 2e | f^p = 0 over F_p when f(0) = 0 | CONFIRMED |
| 2f | Degree bound 2*i0*p - 1 | CONFIRMED (one wording fix) |
| 3 | Independent numerical check | CONFIRMED |

## 1. Recurrence and statement
- The paper (Thm 8) gives B_n = (2n-2)! + sum_{m=1}^{n-1} C(2n-2,2m-1) B_m B_{n-m}, with B_1 = 1.
- Its values start 1, 4, 56, 1712, 92800, 7918592. My exact computation reproduces them.
- Conjecture 1 says B_n mod p is eventually all zero iff p = 2, 5, or p = +-1 mod 5.
- The paper proves p = 2, 5 and 11 (Corollaries 6, 11 and 10).
- PROOF.md quotes all of this correctly.

## 2. Proof steps
- **Step 1.** In divided powers, x^[2m-1] x^[2k-1] = C(2m+2k-2, 2m-1) x^[2m+2k-2]. Also 1/(1-x^2) = sum (2k)! x^[2k]. So matching the coefficient of x^[2n-2] gives exactly the recurrence. The n = 1 case gives B_1 = 0! = 1.
- **Step 2.** I re-derived the identity: the coefficient of x^[2j] in x^2 u'' is 2j(2j-1) c_j. That gives c_{j+1} = (4j^2 - 2j - 1) c_j, so the c_j are integers.
  - From u'' = -Qu we get h' = Q + h^2. The quotient rule is valid because Hurwitz series over Z sit inside Q[[x]].
  - u is invertible over Z because its constant term is 1, so 1/u = sum (1-u)^k has integer coefficients.
  - The equation f' = f^2 + Q fixes a_{n+1} from a_0, ..., a_n, so the solution is unique and g = h.
  - Hence g u = -u' holds with integer coefficients, and it can be reduced mod p.
- **Step 3.** The discriminant of 4i^2 - 2i - 1 is 20, so for odd p a root exists iff p = 5 or (5|p) = 1, i.e. p = +-1 mod 5.
  - For p = 5 there is a double root, i0 = 4 (4*16 - 8 - 1 = 55).
  - For j > i0, c_j contains the factor (4 i0^2 - 2 i0 - 1), which is 0 mod p.
- **Step 4.** Frobenius applies in a commutative ring of characteristic p. The infinite sum is harmless because each coefficient involves only finitely many terms.
  - For the power of a single term: v_p((np)!) - p v_p(n!) = s_p(n) >= 1. This follows from Legendre's formula, and PROOF.md's middle expression n - (p-1) v_p(n!) equals s_p(n).
  - So 1/u-bar = sum_{k<p} (1 - u-bar)^k.
- **Degree bound.** The total is (2 i0 - 1) + 2 i0 (p - 1) = 2 i0 p - 1. This is correct.
  - **Wording fix:** PROOF.md says "degrees of D-polynomials add under products". Over F_p that is false; only deg(fg) <= deg f + deg g holds. For example, x^[1] x^[p-1] = p x^[p] = 0. The proof only uses the upper bound, so the result is unaffected. The sentence should say "<=".

## 3. Numerical check (referee_check.py, output in output.txt)
- My own code computes B_n mod p directly from the recurrence. It does not reuse verify.py.
- For p = 5, 11, 19, 29, 31, 41, 59, 61, 71, 79 and 89, I computed at least 60 terms past the bound (n up to bound/2 + 60).
- There are no violations. The last nonzero term is well inside the bound each time, e.g. p = 11 gives n = 5 and p = 5 gives n = 12.
- For p = 3, 7, 13, 17 and 23 (all +-2 mod 5), almost every B_n with n in [350, 400] is nonzero. This fits the open "only if" direction.

Note: p = 2 is outside the theorem and is cited from the paper, which is fine.
