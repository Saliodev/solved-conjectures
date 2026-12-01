# Referee report 2: Part II ("only if") of PROOF.md

Scope: Theorem 2 (p ≡ ±2 mod 5, p ≠ 2 ⇒ B_n ≢ 0 mod p infinitely often). Code: check2.py, output: output.txt.

| Step | Verdict | Notes |
|---|---|---|
| (a) Lucas decomposition D = R ⊗ k[[Y]]_div | CONFIRMED | x^[a]x^[pm] = C(a+pm,a)x^[a+pm], and C(a+pm,a) ≡ 1 for a<p (Lucas). For a+b ≥ p with a,b<p, C(a+b,a) ≡ 0. C(pm+pm',pm) ≡ C(m+m',m). |
| (b) derivative rule | CONFIRMED | d(x^[a]Y^[m]) = x^[a−1]Y^[m] for a ≥ 1. For a = 0, d x^[pm] = x^[pm−1] = x^[p−1]Y^[m−1]. Extend k-linearly. |
| (c) d^p is a derivation equal to d_Y | CONFIRMED | d^p x^[a+pm] = x^[a+p(m−1)]. Leibniz for d^p holds because C(p,k) ≡ 0 for 0<k<p. |
| Step 1 split u = AE + BF; c_{mp+r} = K^m c_r | CONFIRMED | c_j = Π_{i<j} q(i) and q is p-periodic. 2r = p cannot happen for odd p, and 2r − p ≤ p − 2. Checked numerically. |
| e_±, E, F, u = αe_+ + βe_− | CONFIRMED | d_Y e_± = ±κe_±. e_+e_− = Σ_n (κ−κ)^n Y^[n] = 1. E and F follow from κ^{2m} = K^m. Needs K ≠ 0 (true, no roots) and p odd. Checked numerically as an identity in F_p[κ]/(κ²−K) up to degree 700 for p = 3, 7, 13, 17, 23, 37, 43. |
| α₁ and d(αe_+) = α₁e_+ exactly | CONFIRMED | Apply (b) termwise to α = Σ α_a x^[a]. Only the a = 0 term uses d_Y, which gives κα₀x^[p−1]e_+. |
| Step 2 exponential independence | CONFIRMED | X = Z e_−², and (d_Y + 2κ)(W e_−²) = (d_Y W)e_−². d_Y is R-linear and nilpotent on Y-degree < N, so d_Y + 2κ is invertible there (κ ≠ 0). Hypotheses hold: Pα + α₁ and −(Pβ + β₁) are products and sums of finite-Y-degree elements. |
| Step 3 constant-term contradiction | CONFIRMED | Constant term is multiplicative, so [1](Pα) = P(0)α₀ = 0. [1]α₁ = α[1] (the x^[p−1]κα₀ term does not hit degree 0 since p > 1). A has only even indices, so α[1] = B[1]/(2κ) = c_{(p+1)/2}/(2κ). This is ≠ 0 because every q(i) is a unit. g·u = −u' holds over Z, hence mod p (and also checked numerically). |

## Computations
1. u = αe_+ + βe_− holds exactly to degree min(6p², 700) for all 7 primes tested. Periodicity c_{mp+r} = K^m c_r and g·u = −u' also hold.
2. B_n mod p (g computed from g' = g² + Q) has a nonzero coefficient in the top quarter of the computed range for every tested p, e.g. 84 nonzero entries in degrees 525–699 for p = 43. This is consistent with the theorem. (It is evidence only; no finite computation proves a statement about the tail.)
3. The argument on p ≡ ±1 mod 5 (11, 19, 29, 31, 41): K = 0 every time, so κ = 0. The splitting (division by κ) and the invertibility in Step 2 (needs 2κ ≠ 0) both fail, so the argument does not run. It cannot falsely "prove" non-vanishing. A secondary point: c_{(p+1)/2} is 0 for p = 11 and 29, but not for p = 19, 31, 41. So K = 0 is the real obstruction, which is correct. No red flag.

## Minor remarks (not gaps)
- k = F_{p²} only needs to contain √K. Any extension works.
- "X = Z e^{−2κY}" is notation for Z e_−². It would be better written that way.
- The claim K ≡ −5 (mod p) is observational only and is not used in the proof. Values found: p=7: K=2 ≡ −5, p=13: K=8 ≡ −5, and the same for the other primes tested.

## Overall verdict
**Part II CONFIRMED.** No errors or gaps found. Combined with Part I and the paper's p = 2 case, Conjecture 1 follows for all primes. (Caveat: this referee is from the same model family. An independent human or formal (Lean) check is still advisable.)
