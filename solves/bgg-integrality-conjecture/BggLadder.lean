import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Identity 1 of PROOF.md: the down-ladder preserves Pinney solutions

In a differential field `(K, δ)` of characteristic zero with `δ z = 1`, `δ n = 0`, let `P ≠ 0`
satisfy the Pinney equation `Pin_n(P) = 2PP'' - P'^2 - 4(n/z+1/4)P^2 + 1/n^2 = 0`.
Then `S := R_n(P,P')` satisfies `Pin_{n-1}(S) = 0`.

This is the abstract (differential-algebraic) form of Identity 1, i.e. of "R_m maps zeros of
`Pin_m` to zeros of `Pin_{m-1}`" (first half of Lemma B), valid in any differential field,
in particular in the fraction field of the formal ring `A` of PROOF.md.

# Identity 2 of PROOF.md

`identity2`: with `S1 = R_n(P,P')`, `S2 = R_{n-1}(S1,S1')`, `S3 = R_{n-2}(S2,S2')`,
`4Pn^2(n-1)^2(n-2) · [n^2(n-1)(2n-3)P - (n-1)(2n-1)(3n^2-5n+1)S1 + (n-2)(2n-3)(3n^2-5n+1)S2
 - (n-2)(n-3)^2(2n-1)S3] = (z - 1) · G(z,n,P,P')` for an explicit integer polynomial `G`;
so the (rho-rec1) combination vanishes at `z = 1`.  The explicit polynomials (reduced numerators
and denominators of `S1, S1', S2, S2', S3`, and `G`) were produced by sympy and are verified here
by `ring` (`fact_S2`, `fact_T2`, `fact_S3`, and the final `linear_combination`).
Compilation of this file takes roughly 15 minutes and ~6 GB of memory (the `fact_*` lemmas).
-/

namespace Bgg

variable {K : Type*} [Field K] [CharZero K]

/-- The down-ladder `R_m(Y,Y') = [((z+2m)Y - zY')^2 - z^2/m^2] / (4 (m-1)^2 Y)`. -/
def R (z m Y Y1 : K) : K := (((z + 2 * m) * Y - z * Y1) ^ 2 - z ^ 2 / m ^ 2) / (4 * (m - 1) ^ 2 * Y)

/-- The Pinney expression `Pin_m(Y) = 2YY'' - Y'^2 - 4(m/z + 1/4)Y^2 + 1/m^2`. -/
def Pin (z m Y Y1 Y2 : K) : K := 2 * Y * Y2 - Y1 ^ 2 - 4 * (m / z + 1 / 4) * Y ^ 2 + 1 / m ^ 2

omit [CharZero K] in
lemma deriv_ofNat (δ : Derivation ℤ K K) (k : ℕ) [k.AtLeastTwo] : δ (OfNat.ofNat k : K) = 0 := by
  rw [← Nat.cast_ofNat (R := K) (n := k)]; exact δ.map_natCast k

omit [CharZero K] in
lemma deriv_two (δ : Derivation ℤ K K) : δ (2 : K) = 0 := by
  simpa using δ.map_natCast 2

omit [CharZero K] in
lemma deriv_four (δ : Derivation ℤ K K) : δ (4 : K) = 0 := by
  simpa using δ.map_natCast 4

/-- **Identity 1.** The down-ladder maps zeros of `Pin_n` to zeros of `Pin_{n-1}`. -/
theorem ladder_pinney (δ : Derivation ℤ K K) (z n P : K) (hz : δ z = 1) (hn : δ n = 0)
    (hz0 : z ≠ 0) (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) (hP0 : P ≠ 0)
    (hpin : Pin z n P (δ P) (δ (δ P)) = 0) :
    Pin z (n - 1) (R z n P (δ P)) (δ (R z n P (δ P))) (δ (δ (R z n P (δ P)))) = 0 := by
  set P1 := δ P with hP1
  set P2 := δ P1 with hP2
  set P3 := δ P2 with hP3
  -- the Pinney relation, solved for `P''`, and its derivative, solved for `P'''`
  have hpoly : 2 * z * n ^ 2 * P * P2 - z * n ^ 2 * P1 ^ 2 - n ^ 2 * (4 * n + z) * P ^ 2 + z = 0 := by
    rw [show 2 * z * n ^ 2 * P * P2 - z * n ^ 2 * P1 ^ 2 - n ^ 2 * (4 * n + z) * P ^ 2 + z
        = z * n ^ 2 * Pin z n P P1 P2 by simp only [Pin]; field_simp <;> ring, hpin, mul_zero]
  have e2 : P2 = (z * n ^ 2 * P1 ^ 2 + n ^ 2 * (4 * n + z) * P ^ 2 - z) / (2 * z * n ^ 2 * P) := by
    rw [eq_div_iff (by simp [hz0, hn0, hP0])]
    linear_combination hpoly
  have dh : 2 * n ^ 2 * P * P2 + 2 * z * n ^ 2 * P * P3 - n ^ 2 * P1 ^ 2
      - 2 * n ^ 2 * (4 * n + z) * P * P1 - n ^ 2 * P ^ 2 + 1 = 0 := by
    have h := congrArg δ hpoly
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_zero, deriv_two,
      deriv_four, Nat.cast_ofNat, hz, hn, smul_eq_mul, nsmul_eq_mul, ← hP1, ← hP2, ← hP3] at h
    linear_combination h
  have e3 : P3 = ((4 * n + z) * z * P1 - 2 * n * P) / z ^ 2 := by
    have key : (2 * n ^ 2 * P * z) * (z ^ 2 * P3 - ((4 * n + z) * z * P1 - 2 * n * P)) = 0 := by
      linear_combination z ^ 2 * dh - z * hpoly
    rcases mul_eq_zero.1 key with h0 | h0
    · exfalso; simp [hz0, hn0, hP0] at h0
    · rw [eq_div_iff (by simp [hz0])]; linear_combination h0
  -- flat formulas for `S`, `S'`, `S''`
  set A := (z + 2 * n) * P - z * P1 with hA
  set N := n ^ 2 * A ^ 2 - z ^ 2 with hN
  set den := 4 * n ^ 2 * (n - 1) ^ 2 * P with hden
  have hden0 : den ≠ 0 := by simp [hden, hn0, hn1, hP0]
  set A1 := P + (z + 2 * n) * P1 - P1 - z * P2 with hA1
  set A2 := 2 * P1 + (z + 2 * n - 2) * P2 - z * P3 with hA2
  set N1 := 2 * n ^ 2 * A * A1 - 2 * z with hN1
  set N2 := 2 * n ^ 2 * (A1 ^ 2 + A * A2) - 2 with hN2
  set d1 := 4 * n ^ 2 * (n - 1) ^ 2 * P1 with hd1
  set d2 := 4 * n ^ 2 * (n - 1) ^ 2 * P2 with hd2
  have dA : δ A = A1 := by
    simp only [hA, hA1, Derivation.leibniz, map_add, map_sub, map_mul, deriv_two, deriv_four, Nat.cast_ofNat, hz, hn,
      smul_eq_mul, ← hP1, ← hP2]; ring
  have dA1 : δ A1 = A2 := by
    simp only [hA1, hA2, Derivation.leibniz, map_add, map_sub, deriv_two, deriv_four, Nat.cast_ofNat, hz, hn,
      smul_eq_mul, ← hP1, ← hP2, ← hP3]; ring
  have dN : δ N = N1 := by
    simp only [hN, hN1, Derivation.leibniz, Derivation.leibniz_pow, map_sub, dA, hz, hn,
      smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have dN1 : δ N1 = N2 := by
    simp only [hN1, hN2, Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_mul, dA, dA1,
      deriv_two, deriv_four, Nat.cast_ofNat, hz, hn, smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have dden : δ den = d1 := by
    simp only [hden, hd1, Derivation.leibniz, Derivation.leibniz_pow, map_sub, deriv_two, deriv_four, Nat.cast_ofNat, hn,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, ← hP1]; ring
  have dd1 : δ d1 = d2 := by
    simp only [hd1, hd2, Derivation.leibniz, Derivation.leibniz_pow, map_sub, deriv_two, deriv_four, Nat.cast_ofNat, hn,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, ← hP2]; ring
  have hS : R z n P P1 = N / den := by
    simp only [R, hN, hden, hA]
    field_simp <;> ring
  have hS1 : δ (N / den) = (N1 * den - N * d1) / den ^ 2 := by
    rw [Derivation.leibniz_div, dN, dden]
    simp only [smul_eq_mul]
    field_simp
  have hS2 : δ ((N1 * den - N * d1) / den ^ 2)
      = ((N2 * den - N * d2) * den - 2 * d1 * (N1 * den - N * d1)) / den ^ 3 := by
    rw [Derivation.leibniz_div]
    simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, dN, dN1, dden, dd1,
      smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [hS, hS1, hS2]
  simp only [Pin]
  simp only [hN2, hN1, hN, hd2, hd1, hden, hA2, hA1, hA]
  rw [e3, e2] -- eliminate `P'''` and `P''`
  field_simp
  ring

/-- `R_m` as a single fraction. -/
lemma R_eq (z m Y Y1 : K) (hm0 : m ≠ 0) :
    R z m Y Y1 = (m ^ 2 * ((z + 2 * m) * Y - z * Y1) ^ 2 - z ^ 2) / (4 * m ^ 2 * (m - 1) ^ 2 * Y) := by
  unfold R
  rw [show m ^ 2 * ((z + 2 * m) * Y - z * Y1) ^ 2 - z ^ 2
        = m ^ 2 * (((z + 2 * m) * Y - z * Y1) ^ 2 - z ^ 2 / m ^ 2) by field_simp,
    show 4 * m ^ 2 * (m - 1) ^ 2 * Y = m ^ 2 * (4 * (m - 1) ^ 2 * Y) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hm0)]

/-- Explicit derivative of the ladder: `δ (R_m(Y,Y'))` in terms of `Y, Y', Y''`. -/
def Rd (z m Y Y1 Y2 : K) : K :=
  ((4 * m ^ 2 * (m - 1) ^ 2 * Y)⁻¹) ^ 2 *
    ((4 * m ^ 2 * (m - 1) ^ 2 * Y)
        * (2 * m ^ 2 * ((z + 2 * m) * Y - z * Y1) * (Y + (z + 2 * m) * Y1 - Y1 - z * Y2) - 2 * z)
      - (m ^ 2 * ((z + 2 * m) * Y - z * Y1) ^ 2 - z ^ 2) * (4 * m ^ 2 * (m - 1) ^ 2 * Y1))

lemma deriv_R (δ : Derivation ℤ K K) (z m Y : K) (hz : δ z = 1) (hm : δ m = 0) (hm0 : m ≠ 0) :
    δ (R z m Y (δ Y)) = Rd z m Y (δ Y) (δ (δ Y)) := by
  rw [R_eq z m Y (δ Y) hm0, Derivation.leibniz_div]
  simp only [Rd, Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_mul, deriv_two,
    deriv_four, Nat.cast_ofNat, hz, hm, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
  ring

/-- Solving the Pinney equation for `Y''`. -/
def PinSol (z m Y Y1 : K) : K := (Y1 ^ 2 + 4 * (m / z + 1 / 4) * Y ^ 2 - 1 / m ^ 2) / (2 * Y)

lemma pin_solve (z m Y Y1 Y2 : K) (hY : Y ≠ 0) (h : Pin z m Y Y1 Y2 = 0) :
    Y2 = PinSol z m Y Y1 := by
  unfold Pin at h
  unfold PinSol
  rw [eq_div_iff (by simp [hY])]
  linear_combination h

/-! Polynomial identities ("facts") behind Identity 2, checked by `ring`. -/
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
omit [CharZero K] in
theorem fact_S2 (z n P P1 : K) : ((n - 1) ^ 2 * ((z + 2 * (n - 1)) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) - z * (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z)) ^ 2 - z ^ 2 * (4*P*n^2*(n - 1)^2) ^ 2) * (4*P*n^2*(n - 2)^2*(n - 1)^2)
    = (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) * (4*P*n^2*(n - 1)^2) * (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) := by ring

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
omit [CharZero K] in
theorem fact_T2 (z n P P1 : K) : (((z + 2 * (n - 1)) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) - z * (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z)) * (2 * (n - 1) ^ 2 * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) ^ 2 + 2 * (n - 1) ^ 2 * (z + 2 * (n - 1) - 1) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) * (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z) - (z * (n - 1) ^ 2 * (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z) ^ 2 + (n - 1) ^ 2 * (4 * (n - 1) + z) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) ^ 2 - z * (4*P*n^2*(n - 1)^2) ^ 2)) - 2 * z * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) * (4*P*n^2*(n - 1)^2) ^ 2 - ((n - 1) ^ 2 * ((z + 2 * (n - 1)) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) - z * (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z)) ^ 2 - z ^ 2 * (4*P*n^2*(n - 1)^2) ^ 2) * (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z)) * (4*P*n^2*(n - 2)^2*(n - 1)^2)
    = (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2) * (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) ^ 2 * (4*P*n^2*(n - 1)^2) * (-4*P1^2*n^5*z - 10*P1^2*n^4*z^2 + 16*P1^2*n^4*z - 6*P1^2*n^3*z^3 + 26*P1^2*n^3*z^2 - 20*P1^2*n^3*z - P1^2*n^2*z^4 + 8*P1^2*n^2*z^3 - 16*P1^2*n^2*z^2 + 8*P1^2*n^2*z + 4*P1*P*n^6 + 32*P1*P*n^5*z - 16*P1*P*n^5 + 40*P1*P*n^4*z^2 - 96*P1*P*n^4*z + 20*P1*P*n^4 + 16*P1*P*n^3*z^3 - 80*P1*P*n^3*z^2 + 80*P1*P*n^3*z - 8*P1*P*n^3 + 2*P1*P*n^2*z^4 - 16*P1*P*n^2*z^3 + 32*P1*P*n^2*z^2 - 16*P1*P*n^2*z - 16*P^2*n^6 - 44*P^2*n^5*z + 48*P^2*n^5 - 34*P^2*n^4*z^2 + 104*P^2*n^4*z - 40*P^2*n^4 - 10*P^2*n^3*z^3 + 54*P^2*n^3*z^2 - 60*P^2*n^3*z + 8*P^2*n^3 - P^2*n^2*z^4 + 8*P^2*n^2*z^3 - 16*P^2*n^2*z^2 + 8*P^2*n^2*z + 4*n^3*z + 10*n^2*z^2 - 16*n^2*z + 6*n*z^3 - 26*n*z^2 + 20*n*z + z^4 - 8*z^3 + 16*z^2 - 8*z) := by ring

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
omit [CharZero K] in
theorem fact_S3 (z n P P1 : K) : ((n - 2) ^ 2 * ((z + 2 * (n - 2)) * (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) - z * (-4*P1^2*n^5*z - 10*P1^2*n^4*z^2 + 16*P1^2*n^4*z - 6*P1^2*n^3*z^3 + 26*P1^2*n^3*z^2 - 20*P1^2*n^3*z - P1^2*n^2*z^4 + 8*P1^2*n^2*z^3 - 16*P1^2*n^2*z^2 + 8*P1^2*n^2*z + 4*P1*P*n^6 + 32*P1*P*n^5*z - 16*P1*P*n^5 + 40*P1*P*n^4*z^2 - 96*P1*P*n^4*z + 20*P1*P*n^4 + 16*P1*P*n^3*z^3 - 80*P1*P*n^3*z^2 + 80*P1*P*n^3*z - 8*P1*P*n^3 + 2*P1*P*n^2*z^4 - 16*P1*P*n^2*z^3 + 32*P1*P*n^2*z^2 - 16*P1*P*n^2*z - 16*P^2*n^6 - 44*P^2*n^5*z + 48*P^2*n^5 - 34*P^2*n^4*z^2 + 104*P^2*n^4*z - 40*P^2*n^4 - 10*P^2*n^3*z^3 + 54*P^2*n^3*z^2 - 60*P^2*n^3*z + 8*P^2*n^3 - P^2*n^2*z^4 + 8*P^2*n^2*z^3 - 16*P^2*n^2*z^2 + 8*P^2*n^2*z + 4*n^3*z + 10*n^2*z^2 - 16*n^2*z + 6*n*z^3 - 26*n*z^2 + 20*n*z + z^4 - 8*z^3 + 16*z^2 - 8*z)) ^ 2 - z ^ 2 * (4*P*n^2*(n - 2)^2*(n - 1)^2) ^ 2) * (4*P*n^2*(n - 3)^2*(n - 2)^2*(n - 1)^2)
    = (4 * (n - 2) ^ 2 * (n - 2 - 1) ^ 2) * (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) * (4*P*n^2*(n - 2)^2*(n - 1)^2) * (9*P1^2*n^6*z^2 + 24*P1^2*n^5*z^3 - 54*P1^2*n^5*z^2 + 22*P1^2*n^4*z^4 - 108*P1^2*n^4*z^3 + 117*P1^2*n^4*z^2 + 8*P1^2*n^3*z^5 - 66*P1^2*n^3*z^4 + 156*P1^2*n^3*z^3 - 108*P1^2*n^3*z^2 + P1^2*n^2*z^6 - 12*P1^2*n^2*z^5 + 48*P1^2*n^2*z^4 - 72*P1^2*n^2*z^3 + 36*P1^2*n^2*z^2 - 12*P1*P*n^7*z - 70*P1*P*n^6*z^2 + 72*P1*P*n^6*z - 112*P1*P*n^5*z^3 + 348*P1*P*n^5*z^2 - 156*P1*P*n^5*z - 72*P1*P*n^4*z^4 + 416*P1*P*n^4*z^3 - 590*P1*P*n^4*z^2 + 144*P1*P*n^4*z - 20*P1*P*n^3*z^5 + 176*P1*P*n^3*z^4 - 464*P1*P*n^3*z^3 + 384*P1*P*n^3*z^2 - 48*P1*P*n^3*z - 2*P1*P*n^2*z^6 + 24*P1*P*n^2*z^5 - 96*P1*P*n^2*z^4 + 144*P1*P*n^2*z^3 - 72*P1*P*n^2*z^2 + 4*P^2*n^8 + 36*P^2*n^7*z - 24*P^2*n^7 + 105*P^2*n^6*z^2 - 184*P^2*n^6*z + 52*P^2*n^6 + 112*P^2*n^5*z^3 - 438*P^2*n^5*z^2 + 324*P^2*n^5*z - 48*P^2*n^5 + 54*P^2*n^4*z^4 - 348*P^2*n^4*z^3 + 589*P^2*n^4*z^2 - 224*P^2*n^4*z + 16*P^2*n^4 + 12*P^2*n^3*z^5 - 110*P^2*n^3*z^4 + 308*P^2*n^3*z^3 - 276*P^2*n^3*z^2 + 48*P^2*n^3*z + P^2*n^2*z^6 - 12*P^2*n^2*z^5 + 48*P^2*n^2*z^4 - 72*P^2*n^2*z^3 + 36*P^2*n^2*z^2 - 9*n^4*z^2 - 24*n^3*z^3 + 54*n^3*z^2 - 22*n^2*z^4 + 108*n^2*z^3 - 117*n^2*z^2 - 8*n*z^5 + 66*n*z^4 - 156*n*z^3 + 108*n*z^2 - z^6 + 12*z^5 - 48*z^4 + 72*z^3 - 36*z^2) := by ring


omit [CharZero K] in
/-- Clearing-denominators step for `R_m` (generic in the atoms). -/
lemma step_S (c d ns nt DX NX S T X z m : K)
    (raw : c * S ^ 1 * X = m ^ 2 * ((z + 2 * m) * S - z * T) ^ 2 - z ^ 2)
    (h1 : d * S = ns) (h2 : d * T = nt)
    (fact : (m ^ 2 * ((z + 2 * m) * ns - z * nt) ^ 2 - z ^ 2 * d ^ 2) * DX = c * ns * d * NX) :
    c * ns ^ 1 * d ^ 1 * (DX * X - NX) = 0 := by
  linear_combination (DX * d ^ 2) * raw + (DX * (4*(d * S - ns)*m^4 + 4*(d * S - ns)*m^3*z + (d * S - ns)*m^2*z^2 - 4*(d * T - nt)*m^3*z - 2*(d * T - nt)*m^2*z^2 - X*c*d + 8*m^4*ns + 8*m^3*ns*z - 4*m^3*nt*z + 2*m^2*ns*z^2 - 2*m^2*nt*z^2)) * h1 + (DX * ((d * T - nt)*m^2*z^2 - 4*m^3*ns*z - 2*m^2*ns*z^2 + 2*m^2*nt*z^2)) * h2 + fact

omit [CharZero K] in
/-- Clearing-denominators step for the derivative of `R_{n-1}` (generic in the atoms). -/
lemma step_T (c d ns nt DX NX S T X z m : K)
    (raw : c * S ^ 2 * X = ((z + 2 * (m)) * S - z * T) * (2 * (m) ^ 2 * S ^ 2 + 2 * (m) ^ 2 * (z + 2 * (m) - 1) * S * T - (z * (m) ^ 2 * T ^ 2 + (m) ^ 2 * (4 * (m) + z) * S ^ 2 - z)) - 2 * z * S - ((m) ^ 2 * ((z + 2 * (m)) * S - z * T) ^ 2 - z ^ 2) * T)
    (h1 : d * S = ns) (h2 : d * T = nt)
    (fact : (((z + 2 * (m)) * ns - z * nt) * (2 * (m) ^ 2 * ns ^ 2 + 2 * (m) ^ 2 * (z + 2 * (m) - 1) * ns * nt - (z * (m) ^ 2 * nt ^ 2 + (m) ^ 2 * (4 * (m) + z) * ns ^ 2 - z * d ^ 2)) - 2 * z * ns * d ^ 2 - ((m) ^ 2 * ((z + 2 * (m)) * ns - z * nt) ^ 2 - z ^ 2 * d ^ 2) * nt) * DX = c * ns ^ 2 * d * NX) :
    c * ns ^ 2 * d ^ 1 * (DX * X - NX) = 0 := by
  linear_combination (DX * d ^ 3) * raw + (DX * (-8*(d * S - ns)^2*m^4 - 6*(d * S - ns)^2*m^3*z + 4*(d * S - ns)^2*m^3 - (d * S - ns)^2*m^2*z^2 + 2*(d * S - ns)^2*m^2*z + 4*(d * S - ns)*(d * T - nt)*m^4 + 8*(d * S - ns)*(d * T - nt)*m^3*z - 4*(d * S - ns)*(d * T - nt)*m^3 + 2*(d * S - ns)*(d * T - nt)*m^2*z^2 - 4*(d * S - ns)*(d * T - nt)*m^2*z + (d * S - ns)*X*c*d - 24*(d * S - ns)*m^4*ns + 4*(d * S - ns)*m^4*nt - 18*(d * S - ns)*m^3*ns*z + 12*(d * S - ns)*m^3*ns + 8*(d * S - ns)*m^3*nt*z - 4*(d * S - ns)*m^3*nt - 3*(d * S - ns)*m^2*ns*z^2 + 6*(d * S - ns)*m^2*ns*z + 2*(d * S - ns)*m^2*nt*z^2 - 4*(d * S - ns)*m^2*nt*z - 2*(d * T - nt)^2*m^3*z - (d * T - nt)^2*m^2*z^2 + 2*(d * T - nt)^2*m^2*z + 8*(d * T - nt)*m^4*ns + 16*(d * T - nt)*m^3*ns*z - 8*(d * T - nt)*m^3*ns - 4*(d * T - nt)*m^3*nt*z + 4*(d * T - nt)*m^2*ns*z^2 - 8*(d * T - nt)*m^2*ns*z - 2*(d * T - nt)*m^2*nt*z^2 + 4*(d * T - nt)*m^2*nt*z - 2*S*X*c*d^2 + 2*d^2*m*z + d^2*z^2 - 2*d^2*z - 24*m^4*ns^2 + 8*m^4*ns*nt - 18*m^3*ns^2*z + 12*m^3*ns^2 + 16*m^3*ns*nt*z - 8*m^3*ns*nt - 2*m^3*nt^2*z - 3*m^2*ns^2*z^2 + 6*m^2*ns^2*z + 4*m^2*ns*nt*z^2 - 8*m^2*ns*nt*z - m^2*nt^2*z^2 + 2*m^2*nt^2*z)) * h1 + (DX * (-2*(d * T - nt)*m^3*ns*z - (d * T - nt)*m^2*ns*z^2 + 2*(d * T - nt)*m^2*ns*z + 4*m^4*ns^2 + 8*m^3*ns^2*z - 4*m^3*ns^2 - 4*m^3*ns*nt*z + 2*m^2*ns^2*z^2 - 4*m^2*ns^2*z - 2*m^2*ns*nt*z^2 + 4*m^2*ns*nt*z)) * h2 + fact

set_option maxHeartbeats 10000000 in
/-- **Identity 2.** With `S1 = R_n(P)`, `S2 = R_{n-1}(S1)`, `S3 = R_{n-2}(S2)`, the (rho-rec1)
combination of `P, S1, S2, S3`, times `4 P n^2 (n-1)^2 (n-2)`, equals `(z - 1) G(z,n,P,P')` for an
explicit polynomial `G`.  In particular it vanishes at `z = 1`. -/
theorem identity2 (δ : Derivation ℤ K K) (z n P S1 S2 S3 : K) (hz : δ z = 1) (hn : δ n = 0)
    (hz0 : z ≠ 0) (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) (hn2 : n - 2 ≠ 0) (hn3 : n - 3 ≠ 0)
    (hP0 : P ≠ 0) (hS10 : S1 ≠ 0) (hS20 : S2 ≠ 0)
    (hpin : Pin z n P (δ P) (δ (δ P)) = 0)
    (h1 : S1 = R z n P (δ P)) (h2 : S2 = R z (n - 1) S1 (δ S1)) (h3 : S3 = R z (n - 2) S2 (δ S2)) :
    4 * P * n ^ 2 * (n - 1) ^ 2 * (n - 2) *
      (n ^ 2 * (n - 1) * (2 * n - 3) * P - (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 5 * n + 1) * S1
        + (n - 2) * (2 * n - 3) * (3 * n ^ 2 - 5 * n + 1) * S2
        - (n - 2) * (n - 3) ^ 2 * (2 * n - 1) * S3)
      = (z - 1) * (-24*(δ P)^2*n^6*z^2 - 38*(δ P)^2*n^5*z^3 + 102*(δ P)^2*n^5*z^2 - 16*(δ P)^2*n^4*z^4 + 119*(δ P)^2*n^4*z^3 - 157*(δ P)^2*n^4*z^2 - 2*(δ P)^2*n^3*z^5 + 30*(δ P)^2*n^3*z^4 - 115*(δ P)^2*n^3*z^3 + 105*(δ P)^2*n^3*z^2 + (δ P)^2*n^2*z^5 - 11*(δ P)^2*n^2*z^4 + 34*(δ P)^2*n^2*z^3 - 26*(δ P)^2*n^2*z^2 + 32*(δ P)*P*n^7*z + 152*(δ P)*P*n^6*z^2 - 128*(δ P)*P*n^6*z + 132*(δ P)*P*n^5*z^3 - 536*(δ P)*P*n^5*z^2 + 188*(δ P)*P*n^5*z + 40*(δ P)*P*n^4*z^4 - 346*(δ P)*P*n^4*z^3 + 642*(δ P)*P*n^4*z^2 - 124*(δ P)*P*n^4*z + 4*(δ P)*P*n^3*z^5 - 64*(δ P)*P*n^3*z^4 + 270*(δ P)*P*n^3*z^3 - 310*(δ P)*P*n^3*z^2 + 32*(δ P)*P*n^3*z - 2*(δ P)*P*n^2*z^5 + 22*(δ P)*P*n^2*z^4 - 68*(δ P)*P*n^2*z^3 + 52*(δ P)*P*n^2*z^2 - 96*P^2*n^7*z - 16*P^2*n^7 - 176*P^2*n^6*z^2 + 336*P^2*n^6*z + 48*P^2*n^6 - 102*P^2*n^5*z^3 + 530*P^2*n^5*z^2 - 400*P^2*n^5*z - 44*P^2*n^5 - 24*P^2*n^4*z^4 + 231*P^2*n^4*z^3 - 521*P^2*n^4*z^2 + 192*P^2*n^4*z + 12*P^2*n^4 - 2*P^2*n^3*z^5 + 34*P^2*n^3*z^4 - 155*P^2*n^3*z^3 + 205*P^2*n^3*z^2 - 32*P^2*n^3*z + P^2*n^2*z^5 - 11*P^2*n^2*z^4 + 34*P^2*n^2*z^3 - 26*P^2*n^2*z^2 + 24*n^4*z^2 + 38*n^3*z^3 - 102*n^3*z^2 + 16*n^2*z^4 - 119*n^2*z^3 + 157*n^2*z^2 + 2*n*z^5 - 30*n*z^4 + 115*n*z^3 - 105*n*z^2 - z^5 + 11*z^4 - 34*z^3 + 26*z^2) := by
  have hn1' : n - 1 - 1 ≠ 0 := by rwa [sub_sub, show (1 : K) + 1 = 2 by norm_num]
  have hn2' : n - 2 - 1 ≠ 0 := by rwa [sub_sub, show (2 : K) + 1 = 3 by norm_num]
  have hdn1 : δ (n - 1) = 0 := by simp [hn]
  have hdn2 : δ (n - 2) = 0 := by simp [hn, deriv_two]
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = δ P := ⟨_, rfl⟩
  have e2 : δ (δ P) = PinSol z n P (δ P) := pin_solve z n P (δ P) _ hP0 hpin
  -- S1 and its derivative T1, as cleared fractions
  have cS1 : (4*P*n^2*(n - 1)^2) * S1 = (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) := by
    rw [h1, ← hP1, R_eq z n P P1 hn0]
    field_simp
    ring
  have cT1 : (4*P*n^2*(n - 1)^2) * δ S1 = (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z) := by
    rw [h1, deriv_R δ z n P hz hn hn0, e2, ← hP1]
    unfold Rd PinSol
    field_simp
    ring
  -- Identity 1 gives `S1'' = PinSol_{n-1}(S1, S1')`
  have hpin1 : Pin z (n - 1) S1 (δ S1) (δ (δ S1)) = 0 := by
    rw [h1]; exact ladder_pinney δ z n P hz hn hz0 hn0 hn1 hP0 hpin
  have eU1 : δ (δ S1) = PinSol z (n - 1) S1 (δ S1) := pin_solve _ _ _ _ _ hS10 hpin1
  have hD1 : (4*P*n^2*(n - 1)^2) ≠ 0 := by simp [hn0, hn1, hP0]
  have hD2 : (4*P*n^2*(n - 2)^2*(n - 1)^2) ≠ 0 := by simp [hn0, hn1, hn2, hP0]
  have hNS1 : (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) ≠ 0 := by rw [← cS1]; exact mul_ne_zero hD1 hS10
  have hc1 : (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2 : K) ≠ 0 := by simp [hn1, hn1']
  have hc2 : (4 * (n - 2) ^ 2 * (n - 2 - 1) ^ 2 : K) ≠ 0 := by simp [hn2, hn2']
  -- S2
  have rawS2 : (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2) * S1 ^ 1 * S2
      = (n - 1) ^ 2 * ((z + 2 * (n - 1)) * S1 - z * δ S1) ^ 2 - z ^ 2 := by
    rw [h2, R_eq z (n - 1) S1 (δ S1) hn1]
    field_simp
  have cS2 : (4*P*n^2*(n - 2)^2*(n - 1)^2) * S2 = (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) := by
    have key := step_S _ _ _ _ _ _ S1 (δ S1) S2 z (n - 1) rawS2 cS1 cT1 (fact_S2 z n P P1)
    rcases mul_eq_zero.1 key with h0 | h0
    · exfalso; exact mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero 1 hNS1)) (pow_ne_zero 1 hD1) h0
    · exact sub_eq_zero.1 h0
  have hNS2 : (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) ≠ 0 := by rw [← cS2]; exact mul_ne_zero hD2 hS20
  -- S2'
  have rawT2 : (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2) * S1 ^ 2 * δ S2 = ((z + 2 * (n - 1)) * S1 - z * (δ S1)) * (2 * (n - 1) ^ 2 * S1 ^ 2 + 2 * (n - 1) ^ 2 * (z + 2 * (n - 1) - 1) * S1 * (δ S1) - (z * (n - 1) ^ 2 * (δ S1) ^ 2 + (n - 1) ^ 2 * (4 * (n - 1) + z) * S1 ^ 2 - z)) - 2 * z * S1 - ((n - 1) ^ 2 * ((z + 2 * (n - 1)) * S1 - z * (δ S1)) ^ 2 - z ^ 2) * (δ S1) := by
    rw [h2, deriv_R δ z (n - 1) S1 hz hdn1 hn1, eU1]
    unfold Rd PinSol
    field_simp
    ring
  have cT2 : (4*P*n^2*(n - 2)^2*(n - 1)^2) * δ S2 = (-4*P1^2*n^5*z - 10*P1^2*n^4*z^2 + 16*P1^2*n^4*z - 6*P1^2*n^3*z^3 + 26*P1^2*n^3*z^2 - 20*P1^2*n^3*z - P1^2*n^2*z^4 + 8*P1^2*n^2*z^3 - 16*P1^2*n^2*z^2 + 8*P1^2*n^2*z + 4*P1*P*n^6 + 32*P1*P*n^5*z - 16*P1*P*n^5 + 40*P1*P*n^4*z^2 - 96*P1*P*n^4*z + 20*P1*P*n^4 + 16*P1*P*n^3*z^3 - 80*P1*P*n^3*z^2 + 80*P1*P*n^3*z - 8*P1*P*n^3 + 2*P1*P*n^2*z^4 - 16*P1*P*n^2*z^3 + 32*P1*P*n^2*z^2 - 16*P1*P*n^2*z - 16*P^2*n^6 - 44*P^2*n^5*z + 48*P^2*n^5 - 34*P^2*n^4*z^2 + 104*P^2*n^4*z - 40*P^2*n^4 - 10*P^2*n^3*z^3 + 54*P^2*n^3*z^2 - 60*P^2*n^3*z + 8*P^2*n^3 - P^2*n^2*z^4 + 8*P^2*n^2*z^3 - 16*P^2*n^2*z^2 + 8*P^2*n^2*z + 4*n^3*z + 10*n^2*z^2 - 16*n^2*z + 6*n*z^3 - 26*n*z^2 + 20*n*z + z^4 - 8*z^3 + 16*z^2 - 8*z) := by
    have key := step_T _ _ _ _ _ _ S1 (δ S1) (δ S2) z (n - 1) rawT2 cS1 cT1 (fact_T2 z n P P1)
    rcases mul_eq_zero.1 key with h0 | h0
    · exfalso; exact mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero 2 hNS1)) (pow_ne_zero 1 hD1) h0
    · exact sub_eq_zero.1 h0
  -- S3
  have rawS3 : (4 * (n - 2) ^ 2 * (n - 2 - 1) ^ 2) * S2 ^ 1 * S3
      = (n - 2) ^ 2 * ((z + 2 * (n - 2)) * S2 - z * δ S2) ^ 2 - z ^ 2 := by
    rw [h3, R_eq z (n - 2) S2 (δ S2) hn2]
    field_simp
  have cS3 : (4*P*n^2*(n - 3)^2*(n - 2)^2*(n - 1)^2) * S3 = (9*P1^2*n^6*z^2 + 24*P1^2*n^5*z^3 - 54*P1^2*n^5*z^2 + 22*P1^2*n^4*z^4 - 108*P1^2*n^4*z^3 + 117*P1^2*n^4*z^2 + 8*P1^2*n^3*z^5 - 66*P1^2*n^3*z^4 + 156*P1^2*n^3*z^3 - 108*P1^2*n^3*z^2 + P1^2*n^2*z^6 - 12*P1^2*n^2*z^5 + 48*P1^2*n^2*z^4 - 72*P1^2*n^2*z^3 + 36*P1^2*n^2*z^2 - 12*P1*P*n^7*z - 70*P1*P*n^6*z^2 + 72*P1*P*n^6*z - 112*P1*P*n^5*z^3 + 348*P1*P*n^5*z^2 - 156*P1*P*n^5*z - 72*P1*P*n^4*z^4 + 416*P1*P*n^4*z^3 - 590*P1*P*n^4*z^2 + 144*P1*P*n^4*z - 20*P1*P*n^3*z^5 + 176*P1*P*n^3*z^4 - 464*P1*P*n^3*z^3 + 384*P1*P*n^3*z^2 - 48*P1*P*n^3*z - 2*P1*P*n^2*z^6 + 24*P1*P*n^2*z^5 - 96*P1*P*n^2*z^4 + 144*P1*P*n^2*z^3 - 72*P1*P*n^2*z^2 + 4*P^2*n^8 + 36*P^2*n^7*z - 24*P^2*n^7 + 105*P^2*n^6*z^2 - 184*P^2*n^6*z + 52*P^2*n^6 + 112*P^2*n^5*z^3 - 438*P^2*n^5*z^2 + 324*P^2*n^5*z - 48*P^2*n^5 + 54*P^2*n^4*z^4 - 348*P^2*n^4*z^3 + 589*P^2*n^4*z^2 - 224*P^2*n^4*z + 16*P^2*n^4 + 12*P^2*n^3*z^5 - 110*P^2*n^3*z^4 + 308*P^2*n^3*z^3 - 276*P^2*n^3*z^2 + 48*P^2*n^3*z + P^2*n^2*z^6 - 12*P^2*n^2*z^5 + 48*P^2*n^2*z^4 - 72*P^2*n^2*z^3 + 36*P^2*n^2*z^2 - 9*n^4*z^2 - 24*n^3*z^3 + 54*n^3*z^2 - 22*n^2*z^4 + 108*n^2*z^3 - 117*n^2*z^2 - 8*n*z^5 + 66*n*z^4 - 156*n*z^3 + 108*n*z^2 - z^6 + 12*z^5 - 48*z^4 + 72*z^3 - 36*z^2) := by
    have key := step_S _ _ _ _ _ _ S2 (δ S2) S3 z (n - 2) rawS3 cS2 cT2 (fact_S3 z n P P1)
    rcases mul_eq_zero.1 key with h0 | h0
    · exfalso; exact mul_ne_zero (mul_ne_zero hc2 (pow_ne_zero 1 hNS2)) (pow_ne_zero 1 hD2) h0
    · exact sub_eq_zero.1 h0
  have key : ((n - 2) * (n - 3) ^ 2) * (4 * P * n ^ 2 * (n - 1) ^ 2 * (n - 2) *
      (n ^ 2 * (n - 1) * (2 * n - 3) * P - (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 5 * n + 1) * S1
        + (n - 2) * (2 * n - 3) * (3 * n ^ 2 - 5 * n + 1) * S2
        - (n - 2) * (n - 3) ^ 2 * (2 * n - 1) * S3)
      - (z - 1) * (-24*P1^2*n^6*z^2 - 38*P1^2*n^5*z^3 + 102*P1^2*n^5*z^2 - 16*P1^2*n^4*z^4 + 119*P1^2*n^4*z^3 - 157*P1^2*n^4*z^2 - 2*P1^2*n^3*z^5 + 30*P1^2*n^3*z^4 - 115*P1^2*n^3*z^3 + 105*P1^2*n^3*z^2 + P1^2*n^2*z^5 - 11*P1^2*n^2*z^4 + 34*P1^2*n^2*z^3 - 26*P1^2*n^2*z^2 + 32*P1*P*n^7*z + 152*P1*P*n^6*z^2 - 128*P1*P*n^6*z + 132*P1*P*n^5*z^3 - 536*P1*P*n^5*z^2 + 188*P1*P*n^5*z + 40*P1*P*n^4*z^4 - 346*P1*P*n^4*z^3 + 642*P1*P*n^4*z^2 - 124*P1*P*n^4*z + 4*P1*P*n^3*z^5 - 64*P1*P*n^3*z^4 + 270*P1*P*n^3*z^3 - 310*P1*P*n^3*z^2 + 32*P1*P*n^3*z - 2*P1*P*n^2*z^5 + 22*P1*P*n^2*z^4 - 68*P1*P*n^2*z^3 + 52*P1*P*n^2*z^2 - 96*P^2*n^7*z - 16*P^2*n^7 - 176*P^2*n^6*z^2 + 336*P^2*n^6*z + 48*P^2*n^6 - 102*P^2*n^5*z^3 + 530*P^2*n^5*z^2 - 400*P^2*n^5*z - 44*P^2*n^5 - 24*P^2*n^4*z^4 + 231*P^2*n^4*z^3 - 521*P^2*n^4*z^2 + 192*P^2*n^4*z + 12*P^2*n^4 - 2*P^2*n^3*z^5 + 34*P^2*n^3*z^4 - 155*P^2*n^3*z^3 + 205*P^2*n^3*z^2 - 32*P^2*n^3*z + P^2*n^2*z^5 - 11*P^2*n^2*z^4 + 34*P^2*n^2*z^3 - 26*P^2*n^2*z^2 + 24*n^4*z^2 + 38*n^3*z^3 - 102*n^3*z^2 + 16*n^2*z^4 - 119*n^2*z^3 + 157*n^2*z^2 + 2*n*z^5 - 30*n*z^4 + 115*n*z^3 - 105*n*z^2 - z^5 + 11*z^4 - 34*z^3 + 26*z^2)) = 0 := by
    linear_combination (-((n - 1) * (2 * n - 1) * (3 * n ^ 2 - 5 * n + 1)) * (n - 2) ^ 2 * (n - 3) ^ 2) * cS1
      + ((n - 2) * (2 * n - 3) * (3 * n ^ 2 - 5 * n + 1) * (n - 3) ^ 2) * cS2
      + (-((n - 2) * (n - 3) ^ 2 * (2 * n - 1))) * cS3
  rcases mul_eq_zero.1 key with h0 | h0
  · exfalso; exact mul_ne_zero hn2 (pow_ne_zero 2 hn3) h0
  · rw [← hP1]; exact sub_eq_zero.1 h0

end Bgg

#print axioms Bgg.ladder_pinney
#print axioms Bgg.identity2