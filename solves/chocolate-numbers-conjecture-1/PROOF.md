# Chocolate numbers mod p: a proof of Conjecture 1 (both directions)

**Source.** Ji, Khovanova, Park, Song, *Chocolate Numbers*, arXiv:1509.06093 (JIS 19 (2016), 16.1.7), Conjecture 1:
B_n mod p is eventually zero **iff** p = 2, 5 or p ≡ ±1 (mod 5). The paper proves p = 2, 5, 11.

**Theorem.** For every prime p = 5 or p ≡ ±1 (mod 5), B_n ≡ 0 (mod p) for all n with 2n − 1 > 2 i₀ p − 1,
where i₀ ∈ [0, p) is the least root of 4i² − 2i − 1 ≡ 0 (mod p). Together with the paper's p = 2, this proves the "if" direction for all primes.

## Proof
**Divided powers.** Write x^[n] = x^n/n!. Over any ring R, the R-span of the x^[n] is a ring (Hurwitz series),
since x^[a]x^[b] = C(a+b,a) x^[a+b]. Its derivative is d x^[n] = x^[n−1]. Call f a *D-polynomial* if only finitely many coefficients are nonzero;
deg(fg) ≤ deg f + deg g for D-polynomials (equality can fail mod p, e.g. x^[1]x^[p−1] = p x^[p]).

**Step 1 (Riccati equation).** Let g = Σ_{n≥1} B_n x^[2n−1]. Then g' = Σ B_n x^[2n−2], and the coefficient of x^[2n−2] in g² is
Σ_{m=1}^{n−1} C(2n−2, 2m−1) B_m B_{n−m}. Also Σ_{n≥1} (2n−2)! x^[2n−2] = 1/(1−x²) =: Q. The recurrence (with B_1 = 1) is exactly
  g' = g² + Q.

**Step 2 (linearization over Z).** Let u = Σ_{j≥0} c_j x^[2j] with c_0 = 1, c_{j+1} = (4j² − 2j − 1) c_j, so c_j ∈ Z.
Then u'' = Σ c_{j+1} x^[2j], and the identity (1 − x²) u'' + u = 0 holds coefficientwise. Indeed, x² x^[2j] = (2j+2)(2j+1) x^[2j+2], so the
coefficient of x^[2j] in (1−x²)u'' + u is c_{j+1} − 2j(2j−1) c_j + c_j = 0. Hence u'' = −Q u.
Put h = −u'/u, defined because u has constant term 1. Then h' = −u''/u + (u'/u)² = Q + h², and h(0) = 0 = g(0).
The equation f' = f² + Q with f(0) = 0 determines every coefficient of f recursively, so g = h. Hence
  g · u = −u'  in Z[[x]] (divided-power coordinates, all coefficients integers).

**Step 3 (reduction mod p).** Let p be an odd prime, and suppose 4i² − 2i − 1 ≡ 0 (mod p) has a root. The discriminant is 20, so a root
exists iff 5 is a square mod p, i.e. p = 5 or p ≡ ±1 (mod 5). Let i₀ be the least root in [0, p). Then c_j ≡ 0 for every j > i₀, so mod p,
ū := u mod p is a D-polynomial of degree ≤ 2i₀, and ū' has degree ≤ 2i₀ − 1.

**Step 4 (inverting ū).** Over F_p, every f with f(0) = 0 satisfies f^p = 0. Indeed, Frobenius gives
f^p = Σ a_n^p (x^[n])^p, and (x^[n])^p = ((np)!/(n!)^p) x^[np], where v_p((np)!) − p v_p(n!) = n − (p−1)v_p(n!) = s_p(n) ≥ 1 (Legendre).
So with f = 1 − ū, ū^{−1} = Σ_{k=0}^{p−1} f^k is a D-polynomial of degree ≤ 2i₀(p−1).

**Conclusion.** Mod p, g ≡ −ū' · ū^{−1}, a D-polynomial of degree ≤ (2i₀ − 1) + 2i₀(p − 1) = 2i₀p − 1.
Hence B_n ≡ 0 for 2n − 1 > 2i₀p − 1. ∎


# Part II: the "only if" direction

**Theorem 2.** If p is a prime with p ≡ ±2 (mod 5), p ≠ 2, then B_n ≢ 0 (mod p) for infinitely many n.
With Part I and the paper's p = 2 case, **Conjecture 1 holds for every prime.**

Work over k = F_{p²}, in the divided-power ring D = k[[x]]_div. Notation and facts:
- (a) Write Y^[m] := x^[pm] and R := span{x^[a] : a < p}. By Lucas' theorem, x^[a+pm] = x^[a]·Y^[m] for a < p, x^[a]x^[b] = 0 for a, b < p with a + b ≥ p, and Y^[m]Y^[m'] = C(m+m',m) Y^[m+m'].
  So D = R ⊗ k[[Y]]_div, where R ≅ k[x]/(x^p).
- (b) The derivative obeys d(f(x)h(Y)) = (∂f)h + f₀·x^[p−1]·(d_Y h), where ∂ is the derivative on R and f₀ is the constant term of f. This holds because d x^[pm] = x^[p−1]Y^[m−1].
- (c) The operator d_Y = d^p is a derivation (char p) and lowers the Y-degree. A D-polynomial of degree < pN has Y-degree < N.

**Step 1 (structure of u mod p).** Let q(i) = 4i² − 2i − 1. Since p ≡ ±2 mod 5 and p ≠ 2, q has no root mod p, so K := Π_{i<p} q(i) ≠ 0. By periodicity of q, c_{mp+r} = K^m c_r.
Split j = mp + r with 0 ≤ r < p:
- if 2r < p, then x^[2j] = x^[2r] Y^[2m];
- otherwise x^[2j] = x^[2r−p] Y^[2m+1].

Hence u = A·E + B·F, where:
- A = Σ_{2r<p} c_r x^[2r] ∈ R and B = Σ_{2r>p, r<p} c_r x^[2r−p] ∈ R;
- E = Σ K^m Y^[2m] and F = Σ K^m Y^[2m+1].

Choose κ ∈ k with κ² = K and put e_± = Σ (±κ)^m Y^[m]. Then d_Y e_± = ±κ e_±, e_+e_− = 1, E = (e_+ + e_−)/2 and F = (e_+ − e_−)/(2κ). So
  u = α e_+ + β e_−, with α = (A + B/κ)/2 and β = (A − B/κ)/2 in R.
By (b), d(α e_+) = α₁ e_+ with α₁ = ∂α + α₀ κ x^[p−1]; likewise d(β e_−) = β₁ e_−.

**Step 2 (exponential independence).** Suppose X e_+² = Z, where X and Z have Y-degree < N. Then X = Z e^{−2κY}, so
(d_Y + 2κ)^N X = (d_Y^N Z) e^{−2κY} = 0. On Y-degree < N, the operator d_Y + 2κ is 2κ plus a nilpotent operator, hence invertible. So X = 0, and then Z = 0.

**Step 3 (contradiction).** Suppose B_n ≡ 0 for all large n, i.e. g ≡ P, a D-polynomial. Then g u = −u' gives
(Pα + α₁) e_+ + (Pβ + β₁) e_− = 0. Multiplying by e_+ and applying Step 2 gives Pα + α₁ = 0.
Take the constant term (x^[0]Y^[0]):
- P has constant term g(0) = 0;
- α₁ has constant term α[1] = B[1]/(2κ) = c_{(p+1)/2}/(2κ), where 2r − p = 1, i.e. r = (p+1)/2;
- c_{(p+1)/2} is a product of the units q(i), so it is nonzero.
Contradiction. ∎

**Check.** onlyif.py tests the eliminated finite identity (BA' − AB' = K x^[p−1] in R) for 24 primes p ≡ ±2 mod 5 up to 197. It fails at coefficient 0 every time, as Step 3 predicts.
(Numerically, K ≡ −5 (mod p) in every case tested.)

## Remarks
- Example p = 11: i₀ = 2, so B_n ≡ 0 for n > 22 (the actual last nonzero term is n = 5).
- verify.py checks the bound for p ≤ 89 against B_n mod p computed directly from the recurrence.
- **Open:** Conjectures 2–3 (periodicity). The decomposition u = αe_+ + βe_− may help there.

## Status (2026-12-01)
- Referee (same model family): all steps CONFIRMED; wording fix applied (review_claude_1/REVIEW.md).
- G1: OPEN, no prior proof or method found (G1.md). Gaps: aiXiv, GitHub code search, Keigher-Pritchard / Katz p-curvature check.
- Part II referee (same model family): all steps CONFIRMED (review_claude_2/REVIEW.md).
- Lean (Proof.lean, 2026-12-01): Part I verified (riccati_int, partI_bound, partI; axioms propext, Classical.choice, Quot.sound; no sorry). Stated with the root hypothesis; the reciprocity link and Part II are not formalized.
- Not yet: GPT (other-family) referee, Lean Part II, Conj. 2-3.
