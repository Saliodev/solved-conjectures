# STATEMENT: the Brent-Glasser-Guttmann integrality conjecture

Source: R. P. Brent, M. L. Glasser, A. J. Guttmann, "A Conjectured Integer Sequence Arising From the
Exponential Integral", arXiv:1812.00316 (v3, 27 May 2019; TeX source in `src/rpb271v3.tex`);
J. Integer Seq. 22 (2019), Article 19.4.7. OEIS A321941 (numerators of r_k).

## Definitions (verbatim content from the paper)
- f_0(z) = exp(z/(1-z)) = e^{-1} e^{1/(1-z)};  f_1(z) = e^x E_1(x), where x = 1/(1-z) and E_1(x) = int_x^oo e^{-t}/t dt.
- a_n = [z^n] f_0(z),  b_n = [z^n] f_1(z).  Then a_0 = a_1 = 1, a_n = sum_{k=1}^n binom(n-1,k-1)/k! (n >= 1),
  and n a_n - (2n-1) a_{n-1} + (n-2) a_{n-2} = 0. b_0 = G (Euler-Gompertz), b_1 = G-1, and the same recurrence
  holds for n >= 3 (it equals 1 at n = 2).
- Lemma 1, Lemma 2: for n >= 1, a_n = e^{-1} M(n+1,2,1) and b_n = -Gamma(n) U(n,0,1) (Kummer functions).
  Also b_n = -int_0^1 e^{-s/(1-s)} s^{n-1} ds.
- Theorem 3: a_n ~ e^{2 sqrt n}/(2 n^{3/4} sqrt(pi e)) sum_m c_m n^{-m/2} and
  b_n ~ -sqrt(pi e)/(n^{3/4} e^{2 sqrt n}) sum_m (-1)^m c_m n^{-m/2}, where
  c_m = (-1)^m sum_{j=0}^m [h^{m-j}] exp(mu(h)) (m-2j+3/2)_{2j}/(4^j j!),  mu(h) = 1/h - 1/(e^h-1) - 1/2.
  c = (1, -5/48, -479/4608, -15313/3317760, ...).
- rho_n := a_n b_n. Corollary 10: rho_n ~ -(1/(2 n^{3/2})) sum_{k>=0} d_k n^{-k}, where
  **d_k = sum_{j=0}^{2k} (-1)^j c_j c_{2k-j}**, d_0 = 1, so d = (1, -7/32, 43/2048, -915/65536, ...).
- r_k := 2^{6k} d_k = (1, -14, 86, -3660, -1042202, -247948260, -108448540420, ...).

## Conjecture 11 (the target)
For all k >= 0, r_k = 2^{6k} d_k is an integer.

Remark 12 (stronger, numerical): for 3 <= k <= 1000, r_k < 0 and r_k = binom(2k,k) (mod 32).
Theorem 18 (proved in the paper): k! r_k is in Z (in fact in 2Z for k > 0).

## Recurrences in the paper
- (rho-rec1), n >= 3:
  n^2(n-1)(2n-3) rho_n = (n-1)(2n-1)(3n^2-5n+1) rho_{n-1} - (n-2)(2n-3)(3n^2-5n+1) rho_{n-2}
                         + (n-2)(n-3)^2(2n-1) rho_{n-3}.
  For sigma_n = n rho_n:
  n(n-1)(2n-3) sigma_n = (2n-1)(3n^2-5n+1) sigma_{n-1} - (2n-3)(3n^2-5n+1) sigma_{n-2} + (n-2)(n-3)(2n-1) sigma_{n-3}.
- Lemma 15: substituting -2 sigma_n ~ sum d_j n^{-j-1/2} into (sigma-rec1), the d_j-terms begin with
  8j h^{j+2} (h = 1/n), which gives 8k d_k = (explicit combination of d_0..d_{k-1}). So the d_k are the unique
  formal solution with d_0 = 1.
- Corollaries 16 and 17: 8k d_k = sum_{j<k} alpha_{j,k} d_j, and k r_k = sum_{j<k} beta_{j,k} r_j with
  beta_{j,k} = 8^{2k-2j-1} alpha_{j,k}, where (m = k-j, tau = j+1/2)
  alpha_{j,k} = (-1+3*2^{m-1}-2*3^m)(tau)_{m-1}/(m-1)! + (7-17*2^m+17*3^m)(tau)_m/m!
              + (-13+38*2^m-33*3^m)(tau)_{m+1}/(m+1)! + 6(1-4*2^m+3*3^m)(tau)_{m+2}/(m+2)!.
- There is no generating function for d_k in the paper.
