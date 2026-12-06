import Leanproofs.Bgg.Core
import Leanproofs.Bgg.Ladder
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

open LaurentPolynomial

noncomputable section

namespace Bgg

/-! ## 1. Leibniz rule for `D = d/dz` on `ℚ[z,1/z]` -/

lemma theta_C_mul_T (a : ℚ) (n : ℤ) :
    theta (LaurentPolynomial.C a * T n : ℚ[T;T⁻¹]) = LaurentPolynomial.C ((n : ℚ) * a) * T n := by
  rw [theta_C_mul, theta_T, map_mul, map_intCast]; ring

lemma theta_mul (f g : ℚ[T;T⁻¹]) : theta (f * g) = theta f * g + f * theta g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, theta_add, theta_add, hp, hq]; ring
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, theta_add, theta_add, hp, hq]; ring
    | C_mul_T n b =>
      have e : LaurentPolynomial.C a * T m * (LaurentPolynomial.C b * T n)
          = LaurentPolynomial.C (a * b) * T (m + n) := by rw [map_mul, T_add]; ring
      rw [e, theta_C_mul_T, theta_C_mul_T, theta_C_mul_T, T_add]
      simp only [Int.cast_add, map_mul, map_add]; ring

lemma D_mul (f g : ℚ[T;T⁻¹]) : D (f * g) = D f * g + f * D g := by
  simp only [D, theta_mul]; ring

lemma D_C (q : ℚ) : D (LaurentPolynomial.C q : ℚ[T;T⁻¹]) = 0 := by
  rw [← mul_one (LaurentPolynomial.C q), ← T_zero, D_C_mul_T]; simp

/-- `D` as an additive map. -/
def Dhom : ℚ[T;T⁻¹] →+ ℚ[T;T⁻¹] where
  toFun := D
  map_zero' := D_zero
  map_add' := D_add

lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[T;T⁻¹]) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := map_sum Dhom f s

/-! ## 2. The differential ring `A = ℚ[z,1/z][[h]]` -/

/-- `A = ℚ[z,1/z][[h]]`, `h = X`. -/
abbrev A := PowerSeries ℚ[T;T⁻¹]

open PowerSeries

lemma coeff_Dser (F : A) (k : ℕ) : coeff k (Dser F) = D (coeff k F) := by
  simp [Dser]

lemma Dser_zero : Dser (0 : A) = 0 := by ext k; simp [coeff_Dser, D_zero]

lemma Dser_add (F G : A) : Dser (F + G) = Dser F + Dser G := by
  ext k; simp [coeff_Dser, D_add]

lemma Dser_mul (F G : A) : Dser (F * G) = Dser F * G + F * Dser G := by
  refine PowerSeries.ext fun k => ?_
  simp only [coeff_Dser, coeff_mul, map_add, D_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [D_mul]

/-- `d/dz` on `A`, as a derivation. -/
def δA : Derivation ℤ A A :=
  Derivation.mk' ({ toFun := Dser, map_zero' := Dser_zero, map_add' := Dser_add } : A →+ A).toIntLinearMap
    (fun F G => by
      change Dser (F * G) = F • Dser G + G • Dser F
      rw [Dser_mul, smul_eq_mul, smul_eq_mul]; ring)

lemma δA_apply (F : A) : δA F = Dser F := rfl

lemma coeff_δA (F : A) (k : ℕ) : coeff k (δA F) = D (coeff k F) := coeff_Dser F k

lemma δA_C (a : ℚ[T;T⁻¹]) : δA (PowerSeries.C a) = PowerSeries.C (D a) := by
  ext k; rw [coeff_δA, coeff_C, coeff_C]; split_ifs <;> simp [D_zero]

lemma δA_X : δA (X : A) = 0 := by
  ext k; rw [coeff_δA, coeff_X]; split_ifs <;> simp [D_zero, D_one]

/-- `z`, `1/z`, `3/4` as constants of `A`. -/
def zS : A := PowerSeries.C (T 1)
def ziS : A := PowerSeries.C (T (-1))
def qS (q : ℚ) : A := PowerSeries.C (LaurentPolynomial.C q)

lemma δA_z : δA zS = 1 := by
  rw [zS, δA_C, D_T]; simp

lemma δA_zi : δA ziS = -(ziS * ziS) := by
  rw [ziS, δA_C, D_T, ← map_mul, ← T_add, ← map_neg]; congr 1; simp

lemma δA_q (q : ℚ) : δA (qS q) = 0 := by rw [qS, δA_C, D_C, map_zero]

lemma z_mul_zi : zS * ziS = 1 := by rw [zS, ziS, ← map_mul, ← T_add]; simp

/-- Constant-in-`z` series: `ℚ[[h]] → A`. -/
def ιh : PowerSeries ℚ →+* A := PowerSeries.map (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹])

lemma δA_ιh (f : PowerSeries ℚ) : δA (ιh f) = 0 := by
  ext k; rw [coeff_δA, ιh, coeff_map, D_C, map_zero]

lemma δA_ιh_mul (f : PowerSeries ℚ) (G : A) : δA (ιh f * G) = ιh f * δA G := by
  rw [Derivation.leibniz, δA_ιh, smul_zero, add_zero, smul_eq_mul]

/-! ## 3. Lemma A in series form: `4V² = 1 + h E(V)` -/

/-- Polarised `E(F,G) = 2zFG'' - zF'G' + FG' - (3/(4z))FG - zFG` on `A`. -/
def Ebs (F G : A) : A :=
  PowerSeries.C (2 * T 1) * (F * δA (δA G)) - PowerSeries.C (T 1) * (δA F * δA G) + F * δA G
    - PowerSeries.C (LaurentPolynomial.C (3 / 4 : ℚ) * T (-1)) * (F * G)
    - PowerSeries.C (T 1) * (F * G)

lemma coeff_Ebs (F G : A) (k : ℕ) :
    coeff k (Ebs F G) = ∑ i : Fin (k + 1), Eb (coeff i F) (coeff (k - i) G) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Eb (coeff i F) (coeff (k - i) G))]
  simp only [Ebs, map_sub, map_add, coeff_C_mul]
  simp only [coeff_mul, coeff_δA, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Eb]

lemma Ebs_eq (F G : A) :
    Ebs F G = 2 * zS * (F * δA (δA G)) - zS * (δA F * δA G) + F * δA G
      - qS (3 / 4) * ziS * (F * G) - zS * (F * G) := by
  simp only [Ebs, zS, ziS, qS, map_mul, map_ofNat]

/-- The formal Pinney series `V = ∑ V_k h^k`. -/
def Vser : A := PowerSeries.mk V

lemma coeff_four_mul (F : A) (k : ℕ) : coeff k (4 * F) = 4 * coeff k F := by
  rw [show (4 : A) = PowerSeries.C 4 from (map_ofNat _ 4).symm, coeff_C_mul]

theorem Vser_spec : 4 * Vser ^ 2 = 1 + X * Ebs Vser Vser := by
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    rw [coeff_four_mul, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    simp only [map_pow, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero]
    rw [Vser, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, V.eq_1,
      show (4 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 4 from (map_ofNat _ 4).symm, ← map_pow, ← map_mul]
    norm_num
  | succ k =>
    rw [coeff_four_mul, coeff_sq_succ, map_add, coeff_succ_X_mul, coeff_Ebs, coeff_one,
      if_neg (Nat.succ_ne_zero k)]
    simp only [Vser, coeff_mk]
    rw [V.eq_1, V.eq_2 k]
    linear_combination
      (4 * LaurentPolynomial.C (1 / 4 : ℚ) * (∑ i : Fin (k + 1), Eb (V i) (V (k - i)))
        - 4 * ∑ i : Fin k, V (i + 1) * V (k - i)) * half_two
      + (∑ i : Fin (k + 1), Eb (V i) (V (k - i))) * quarter_four

/-! ## 4. Binomial series `(1 - j h)^{-a}` over `ℚ` -/

/-- `wser j a = (1 - j h)^{-a} = ∑_k j^k (a)_k / k! h^k`. -/
def wser (j a : ℚ) : PowerSeries ℚ := PowerSeries.mk fun k => j ^ k * poch a k / k.factorial

lemma coeff_wser (j a : ℚ) (k : ℕ) : coeff k (wser j a) = j ^ k * poch a k / k.factorial :=
  coeff_mk _ _

lemma constantCoeff_wser (j a : ℚ) : constantCoeff (wser j a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wser]; simp [poch]

/-- `d/dh` on `ℚ[[h]]`. -/
abbrev dh : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) := PowerSeries.derivative

lemma ode_coeff (j c : ℚ) (y : PowerSeries ℚ)
    (hy : (1 - PowerSeries.C j * X) * dh y = PowerSeries.C c * y) (k : ℕ) :
    coeff (k + 1) y * (k + 1) = (j * k + c) * coeff k y := by
  have h := congrArg (coeff k) hy
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul] at h
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, coeff_derivative] at h
    push_cast; linear_combination h
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative] at h
    push_cast at h ⊢; linear_combination h

lemma ode_unique (j c : ℚ) (y y' : PowerSeries ℚ)
    (hy : (1 - PowerSeries.C j * X) * dh y = PowerSeries.C c * y)
    (hy' : (1 - PowerSeries.C j * X) * dh y' = PowerSeries.C c * y')
    (h0 : coeff 0 y = coeff 0 y') : y = y' := by
  ext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have a := ode_coeff j c y hy k
    have b := ode_coeff j c y' hy' k
    rw [ih, ← b] at a
    exact mul_right_cancel₀ (by positivity) a

lemma wser_ode (j a : ℚ) :
    (1 - PowerSeries.C j * X) * dh (wser j a) = PowerSeries.C (a * j) * wser j a := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, coeff_derivative, coeff_wser, coeff_wser]
    simp [poch]; ring
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    simp only [coeff_wser, poch, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma wser_mul (j a b : ℚ) : wser j a * wser j b = wser j (a + b) := by
  refine ode_unique j ((a + b) * j) _ _ ?_ (wser_ode j (a + b)) ?_
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show PowerSeries.C ((a + b) * j) = PowerSeries.C (a * j) + PowerSeries.C (b * j) by
        rw [← map_add]; ring_nf]
    linear_combination wser j a * wser_ode j b + wser j b * wser_ode j a
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_wser, constantCoeff_wser, constantCoeff_wser, one_mul]

lemma wser_zero (j : ℚ) : wser j 0 = 1 := by
  refine ode_unique j (0 * j) _ _ (wser_ode j 0) ?_ ?_
  · simp
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_wser]; simp

lemma wser_neg_one (j : ℚ) : wser j (-1) = 1 - PowerSeries.C j * X := by
  refine ode_unique j (-1 * j) _ _ (wser_ode j (-1)) ?_ ?_
  · rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_X, derivative_C]
    simp only [map_mul, map_neg, map_one]; ring
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_wser]; simp

lemma wser_pow (j a : ℚ) (n : ℕ) : wser j a ^ n = wser j (n * a) := by
  induction n with
  | zero => simp [wser_zero]
  | succ n ih => rw [pow_succ, ih, wser_mul]; push_cast; ring_nf

/-! ## 5. The shift `τ^j`: substitution `h ↦ h/(1-jh)` on `A`, and `U_j = τ^j`-shifted `V` -/

/-- `g_j = h/(1 - j h) = h (1-jh)^{-1}`. -/
def gS (j : ℚ) : A := ιh (X * wser j 1)

lemma constantCoeff_gS (j : ℚ) : constantCoeff (gS j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gS, ιh, coeff_map, coeff_zero_X_mul, map_zero]

lemma hasSubst_gS (j : ℚ) : HasSubst (gS j) := HasSubst.of_constantCoeff_zero' (constantCoeff_gS j)

/-- The shift `τ^j` on `A` (an `ℚ[z,1/z]`-algebra map). -/
def σ (j : ℚ) : A →ₐ[ℚ[T;T⁻¹]] A := PowerSeries.substAlgHom (hasSubst_gS j)

lemma σ_apply (j : ℚ) (F : A) : σ j F = PowerSeries.subst (gS j) F := by
  rw [σ, coe_substAlgHom]

lemma σ_X (j : ℚ) : σ j X = gS j := by rw [σ_apply, subst_X (hasSubst_gS j)]

lemma σ_C (j : ℚ) (r : ℚ[T;T⁻¹]) : σ j (PowerSeries.C r) = PowerSeries.C r :=
  (σ j).commutes r

lemma coeff_gpow (j : ℚ) (d e : ℕ) :
    coeff e (gS j ^ d) = LaurentPolynomial.C (coeff e ((X * wser j 1) ^ d)) := by
  rw [gS, ← map_pow, ιh, coeff_map]

lemma coeff_gpow_eq_zero (j : ℚ) {d e : ℕ} (h : e < d) : coeff e ((X * wser j 1) ^ d) = 0 := by
  rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]

lemma coeff_σ (j : ℚ) (F : A) (e : ℕ) :
    coeff e (σ j F) = ∑ d ∈ Finset.range (e + 1),
      coeff d F * LaurentPolynomial.C (coeff e ((X * wser j 1) ^ d)) := by
  rw [σ_apply, coeff_subst' (hasSubst_gS j)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
  · simp only [smul_eq_mul, coeff_gpow]
  · intro d hd
    rw [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hd
    rw [coeff_gpow, coeff_gpow_eq_zero j (by omega), map_zero, smul_zero]

lemma δA_σ (j : ℚ) (F : A) : δA (σ j F) = σ j (δA F) := by
  refine PowerSeries.ext fun e => ?_
  rw [coeff_δA, coeff_σ, coeff_σ, D_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [D_mul, D_C, coeff_δA]; ring

/-- `U_j := (1-jh)^{-3/2} V(z; h/(1-jh))`, so that `τ^j P^F = z^{1/2} h^{3/2} U_j`. -/
def U (j : ℚ) : A := ιh (wser j (3 / 2)) * σ j Vser

/-- The Pinney equation at level `n - j` in `U`-form:
`Pin_{n-j}(z^{1/2} h^{3/2} F) = -(h²/(1-jh)²) · PinU j F`. -/
def PinU (j : ℚ) (F : A) : A :=
  4 * (1 - qS j * X) ^ 3 * F ^ 2 - 1 - X * (1 - qS j * X) ^ 2 * Ebs F F

lemma ιh_wneg (j : ℚ) : ιh (wser j (-1)) = 1 - qS j * X := by
  rw [wser_neg_one, map_sub, map_one, map_mul, ιh, map_C, map_X]; rfl

lemma Ebs_scale (c : PowerSeries ℚ) (j : ℚ) (F : A) :
    Ebs (ιh c * σ j F) (ιh c * σ j F) = ιh c ^ 2 * σ j (Ebs F F) := by
  have h1 : δA (ιh c * σ j F) = ιh c * σ j (δA F) := by rw [δA_ιh_mul, δA_σ]
  have h2 : δA (ιh c * σ j (δA F)) = ιh c * σ j (δA (δA F)) := by rw [δA_ιh_mul, δA_σ]
  rw [Ebs, Ebs, h1, h2]
  simp only [map_sub, map_add, map_mul, σ_C]
  ring

/-- **Lemma A, shifted**: `U_j` solves the Pinney equation at level `n - j`. -/
theorem PinU_U (j : ℚ) : PinU j (U j) = 0 := by
  have k1 : (1 - qS j * X) ^ 3 * ιh (wser j (3 / 2)) ^ 2 = 1 := by
    rw [← ιh_wneg, ← map_pow, ← map_pow, ← map_mul, wser_pow, wser_pow, wser_mul]
    norm_num [wser_zero]
  have k2 : X * (1 - qS j * X) ^ 2 * ιh (wser j (3 / 2)) ^ 2 = gS j := by
    rw [← ιh_wneg, ← map_pow, ← map_pow, gS, show (X : A) = ιh X by rw [ιh, map_X],
      ← map_mul, ← map_mul, mul_assoc, wser_pow, wser_pow, wser_mul]
    norm_num
  have hV := congrArg (σ j) Vser_spec
  simp only [map_mul, map_add, map_pow, map_one, map_ofNat, σ_X] at hV
  rw [PinU, U, Ebs_scale]
  linear_combination hV + 4 * (σ j Vser) ^ 2 * k1 - σ j (Ebs Vser Vser) * k2

lemma constantCoeff_ιh (f : PowerSeries ℚ) :
    constantCoeff (ιh f) = LaurentPolynomial.C (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, ιh, coeff_map]

lemma constantCoeff_σ (j : ℚ) (F : A) : constantCoeff (σ j F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_σ]
  simp

lemma constantCoeff_U (j : ℚ) : constantCoeff (U j) = LaurentPolynomial.C (1 / 2) := by
  rw [U, map_mul, constantCoeff_ιh, constantCoeff_wser, constantCoeff_σ,
    ← coeff_zero_eq_constantCoeff_apply, Vser, coeff_mk, V.eq_1, map_one, one_mul]

/-! ## 6. Uniqueness of the solution of `PinU j` with constant term `1/2` -/

lemma half_add_half :
    LaurentPolynomial.C (1 / 2 : ℚ) + LaurentPolynomial.C (1 / 2) = (1 : ℚ[T;T⁻¹]) := by
  rw [← map_add]; norm_num

lemma δA_Xpow_mul (k : ℕ) (F : A) : δA (X ^ k * F) = X ^ k * δA F := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, δA_X]; simp

lemma Ebs_sub (F G : A) : Ebs F F - Ebs G G = Ebs (F - G) F + Ebs G (F - G) := by
  simp only [Ebs, map_sub]; ring

lemma Ebs_Xpow_left (k : ℕ) (F G : A) : Ebs (X ^ k * F) G = X ^ k * Ebs F G := by
  simp only [Ebs, δA_Xpow_mul]; ring

lemma Ebs_Xpow_right (k : ℕ) (F G : A) : Ebs F (X ^ k * G) = X ^ k * Ebs F G := by
  simp only [Ebs, δA_Xpow_mul]; ring

theorem PinU_unique (j : ℚ) (F G : A) (hF : PinU j F = 0) (hG : PinU j G = 0)
    (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2))
    (hG0 : constantCoeff G = LaurentPolynomial.C (1 / 2)) : F = G := by
  have key : ∀ k : ℕ, (X : A) ^ k ∣ F - G := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨Δ, hΔ⟩ := ih
      have e : PinU j F - PinU j G = 4 * (1 - qS j * X) ^ 3 * (F + G) * (F - G)
          - X * (1 - qS j * X) ^ 2 * (Ebs (F - G) F + Ebs G (F - G)) := by
        rw [← Ebs_sub]; unfold PinU; ring
      rw [hF, hG, hΔ, Ebs_Xpow_left, Ebs_Xpow_right] at e
      have iden : X ^ k * (4 * (1 - qS j * X) ^ 3 * (F + G) * Δ
          - X * (1 - qS j * X) ^ 2 * (Ebs Δ F + Ebs G Δ)) = 0 := by
        linear_combination -e
      have iden2 := (mul_eq_zero.1 iden).resolve_left (pow_ne_zero _ X_ne_zero)
      have hc := congrArg constantCoeff iden2
      simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, constantCoeff_X, hF0, hG0,
        qS, constantCoeff_C, mul_zero, sub_zero, one_pow, mul_one, zero_mul, map_zero] at hc
      have hΔ0 : constantCoeff Δ = 0 := by
        linear_combination (LaurentPolynomial.C (1 / 4 : ℚ)) * hc
          - (constantCoeff Δ) * quarter_four
          - 4 * LaurentPolynomial.C (1 / 4 : ℚ) * constantCoeff Δ * half_add_half
      obtain ⟨Δ', hΔ'⟩ := X_dvd_iff.2 hΔ0
      exact ⟨Δ', by rw [hΔ, hΔ', pow_succ]; ring⟩
  refine PowerSeries.ext fun n => ?_
  have h := X_pow_dvd_iff.1 (key (n + 1)) n (by omega)
  rw [map_sub] at h
  exact sub_eq_zero.1 h

/-! ## 7. The down-ladder in `U`-form; Identity 1 in `U`-form -/

/-! ### Identity 1 in `U`-form: polynomial certificate

Here `a` stands for `1 - k h` (so `1 - (k+1) h = a - h`).
`NSf, NTf, NWf` are the cleared numerators of `c·S`, `c·S'`, `c·S''` (`c = 4(a-h)²a²`,
denominators `u, u², u³`); `QL` is `z u⁴ (c/(a-h))² · Pin^U_{k+1}(S)`; `fact_L1` writes it as a
combination of the cleared Pinney relation `HpF` and its derivative `HdF` (certificate from sympy). -/

section L1
variable {K : Type*} [Field K] [CharZero K]

def BfL (z h a u u1 : K) : K := (2 * a + h * (z - 1 / 2)) * u - h * z * u1
def B1fL (z h a u u1 u2 : K) : K := h * u + (2 * a + h * (z - 1 / 2) - h) * u1 - h * z * u2
def B2fL (z h a u1 u2 u3 : K) : K :=
  2 * h * u1 + (2 * a + h * (z - 1 / 2) - 2 * h) * u2 - h * z * u3
def NSf (z h a u u1 : K) : K := a ^ 2 * BfL z h a u u1 ^ 2 - z * h
def NTf (z h a u u1 u2 : K) : K :=
  (2 * a ^ 2 * BfL z h a u u1 * B1fL z h a u u1 u2 - h) * u - NSf z h a u u1 * u1
def NWf (z h a u u1 u2 u3 : K) : K :=
  2 * a ^ 2 * (B1fL z h a u u1 u2 ^ 2 + BfL z h a u u1 * B2fL z h a u1 u2 u3) * u ^ 2
    - 2 * NTf z h a u u1 u2 * u1 - NSf z h a u u1 * u2 * u
def QL (z h a u X1 X2 X3 : K) : K :=
  z * (4 * (a - h) * X1 ^ 2 * u ^ 2 - 16 * (a - h) ^ 2 * a ^ 4 * u ^ 4)
    - h * (2 * z ^ 2 * X1 * X3 - z ^ 2 * X2 ^ 2 + z * X1 * X2 * u - (3 / 4 + z ^ 2) * X1 ^ 2 * u ^ 2)
def HpF (z h a u u1 u2 : K) : K :=
  z * (4 * a ^ 3 * u ^ 2 - 1) - h * a ^ 2 * (2 * z ^ 2 * u * u2 - z ^ 2 * u1 ^ 2
    + z * u * u1 - 3 / 4 * u ^ 2 - z ^ 2 * u ^ 2)
def HdF (z h a u u1 u2 u3 : K) : K :=
  z ^ 2 * 8 * a ^ 3 * u * u1 - h * a ^ 2 * (3 * z ^ 2 * u * u2
    + 2 * z ^ 3 * u * u3 + 3 / 4 * u ^ 2 - 3 / 2 * z * u * u1 - z ^ 2 * u ^ 2 - 2 * z ^ 3 * u * u1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem fact_L1 (z h a u u1 u2 u3 : K) :
    QL z h a u (NSf z h a u u1) (NTf z h a u u1 u2) (NWf z h a u u1 u2 u3)
      = ((-a^2*h*(4*a + 2*h*z - h)^3/4) * u^4 + (3*a^2*h^2*z*(4*a + 2*h*z - h)^2/2) * u^3*u1 + (-3*a^2*h^3*z^2*(4*a + 2*h*z - h)) * u^2*u1^2 + (h^2*z*(4*a + 2*h*z - h)) * u^2 + (2*a^2*h^4*z^3) * u*u1^3 + (-2*h^3*z^2) * u*u1) * HdF z h a u u1 u2 u3 + ((a^2*(4*a + 2*h*z - 5*h)*(4*a + 2*h*z - h)^3/16) * u^4 + (3*a^2*h^2*z*(4*a + 2*h*z - h)^2/2) * u^3*u1 + (-3*a^2*h^2*z^2*(4*a + 2*h*z - h)*(4*a + 2*h*z + h)/2) * u^2*u1^2 + (-h^2*z*(16*a*z + 4*h*z^2 - 16*h*z + 3*h)/4) * u^2 + (2*a^2*h^3*z^3*(8*a + 4*h*z - h)) * u*u1^3 + (-3*h^3*z^2) * u*u1 + (-2*h^3*z^3) * u*u2 + (-3*a^2*h^4*z^4) * u1^4 + (3*h^3*z^3) * u1^2) * HpF z h a u u1 u2 := by
  simp only [QL, NSf, NTf, NWf, BfL, B1fL, B2fL, HpF, HdF]
  ring

end L1

/-- **Identity 1 in `U`-form**, as an identity in an arbitrary field: the derivatives are extra
variables subject to the differentiated relations.  With `Y = z^{1/2}h^{3/2}u` this is the
statement "`R_{n-k}` maps zeros of `Pin_{n-k}` to zeros of `Pin_{n-k-1}`". -/
theorem ladder_U {K : Type*} [Field K] [CharZero K] (z h k u u1 u2 u3 S T W b b1 b2 : K)
    (hz : z ≠ 0) (hh : h ≠ 0) (hu : u ≠ 0) (hk : 1 - k * h ≠ 0) (hk1 : 1 - (k + 1) * h ≠ 0)
    (hpin : 4 * (1 - k * h) ^ 3 * u ^ 2 - 1
      - h * (1 - k * h) ^ 2 * (2 * z * u * u2 - z * u1 ^ 2 + u * u1 - 3 / 4 * z⁻¹ * u ^ 2
        - z * u ^ 2) = 0)
    (hdpin : 8 * (1 - k * h) ^ 3 * u * u1 - h * (1 - k * h) ^ 2 * (3 * u * u2 + 2 * z * u * u3
      + 3 / 4 * z⁻¹ ^ 2 * u ^ 2 - 3 / 2 * z⁻¹ * u * u1 - u ^ 2 - 2 * z * u * u1) = 0)
    (hb : b = (2 * (1 - k * h) + h * (z - 1 / 2)) * u - h * z * u1)
    (hb1 : b1 = h * u + (2 * (1 - k * h) + h * (z - 1 / 2) - h) * u1 - h * z * u2)
    (hb2 : b2 = 2 * h * u1 + (2 * (1 - k * h) + h * (z - 1 / 2) - 2 * h) * u2 - h * z * u3)
    (hS : S * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2 * u) = (1 - k * h) ^ 2 * b ^ 2 - z * h)
    (hT : T * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2 * u)
      + S * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2 * u1) = 2 * (1 - k * h) ^ 2 * b * b1 - h)
    (hW : W * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2 * u)
      + 2 * T * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2 * u1)
      + S * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2 * u2)
      = 2 * (1 - k * h) ^ 2 * (b1 ^ 2 + b * b2)) :
    4 * (1 - (k + 1) * h) ^ 3 * S ^ 2 - 1 - h * (1 - (k + 1) * h) ^ 2 *
      (2 * z * S * W - z * T ^ 2 + S * T - 3 / 4 * z⁻¹ * S ^ 2 - z * S ^ 2) = 0 := by
  subst hb hb1 hb2
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have e1 : (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) * S * u = NSf z h (1 - k * h) u u1 := by
    simp only [NSf, BfL]; linear_combination hS
  have e2 : (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) * T * u ^ 2 = NTf z h (1 - k * h) u u1 u2 := by
    simp only [NTf, NSf, BfL, B1fL]; linear_combination u * hT - u1 * hS
  have e3 : (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) * W * u ^ 3 = NWf z h (1 - k * h) u u1 u2 u3 := by
    simp only [NWf, NTf, NSf, BfL, B1fL, B2fL]
    linear_combination u ^ 2 * hW - 2 * u1 * u * hT - (u * u2 - 2 * u1 ^ 2) * hS
  have hp' : HpF z h (1 - k * h) u u1 u2 = 0 := by
    simp only [HpF]; linear_combination z * hpin - 3 / 4 * h * (1 - k * h) ^ 2 * u ^ 2 * hzz
  have hd' : HdF z h (1 - k * h) u u1 u2 u3 = 0 := by
    simp only [HdF]
    linear_combination z ^ 2 * hdpin
      + h * (1 - k * h) ^ 2 * (3 / 4 * u ^ 2 * (1 + z * z⁻¹) - 3 / 2 * z * u * u1) * hzz
  have hQ : QL z h (1 - k * h) u (NSf z h (1 - k * h) u u1) (NTf z h (1 - k * h) u u1 u2) (NWf z h (1 - k * h) u u1 u2 u3) = 0 := by
    rw [fact_L1, hp', hd', mul_zero, mul_zero, add_zero]
  have hfin : z * u ^ 4 * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) ^ 2 *
      (4 * (1 - (k + 1) * h) ^ 3 * S ^ 2 - 1 - h * (1 - (k + 1) * h) ^ 2 *
        (2 * z * S * W - z * T ^ 2 + S * T - 3 / 4 * z⁻¹ * S ^ 2 - z * S ^ 2))
      = (1 - (k + 1) * h) ^ 2 * QL z h (1 - k * h) u ((4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) * S * u)
        ((4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) * T * u ^ 2)
        ((4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) * W * u ^ 3) := by
    simp only [QL]
    linear_combination (3 / 4 * h * (1 - (k + 1) * h) ^ 2
      * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) ^ 2 * S ^ 2 * u ^ 4) * hzz
  rw [e1, e2, e3, hQ, mul_zero] at hfin
  have hne : z * u ^ 4 * (4 * (1 - (k + 1) * h) ^ 2 * (1 - k * h) ^ 2) ^ 2 ≠ 0 := by
    simp [hz, hu, hk, hk1]
  exact (mul_eq_zero.1 hfin).resolve_left hne
def BL (j : ℚ) (F : A) : A := (2 * (1 - qS j * X) + X * (zS - qS (1 / 2))) * F - X * zS * δA F
def cL (j : ℚ) : A := 4 * (1 - qS (j + 1) * X) ^ 2 * (1 - qS j * X) ^ 2
def numL (j : ℚ) (F : A) : A := (1 - qS j * X) ^ 2 * BL j F ^ 2 - zS * X

/-- The unit `2` of `ℚ[z,1/z]`. -/
def unit2 : (ℚ[T;T⁻¹])ˣ :=
  Units.map (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)

lemma unit2_val : (unit2 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 2 := rfl

/-- The `U`-form down-ladder: `R_{n-j}(z^{1/2}h^{3/2}F) = z^{1/2}h^{3/2} L_j F`, i.e.
`L_j F = [(1-jh)² B² - zh] / [4 (1-(j+1)h)² (1-jh)² F]`, `B = (2(1-jh) + h(z-1/2))F - hzF'`. -/
def L (j : ℚ) (F : A) : A := numL j F * PowerSeries.invOfUnit (cL j * F) unit2

lemma constantCoeff_cL (j : ℚ) : constantCoeff (cL j) = 4 := by
  simp only [cL, map_mul, map_pow, map_sub, map_one, qS, constantCoeff_C, constantCoeff_X,
    mul_zero, sub_zero, one_pow, mul_one]
  exact map_ofNat constantCoeff 4

lemma L_spec (j : ℚ) (F : A) (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) :
    L j F * (cL j * F) = numL j F := by
  rw [L, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), mul_invOfUnit, mul_one]
  rw [map_mul, constantCoeff_cL, hF0, unit2_val,
    show (4 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 4 from (map_ofNat _ 4).symm, ← map_mul]
  norm_num

lemma constantCoeff_BL (j : ℚ) (F : A) (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) :
    constantCoeff (BL j F) = 1 := by
  simp only [BL, map_sub, map_add, map_mul, map_one, map_ofNat, constantCoeff_X, hF0, qS, zS,
    constantCoeff_C, mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  rw [mul_comm]; exact half_two

lemma constantCoeff_L (j : ℚ) (F : A) (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) :
    constantCoeff (L j F) = LaurentPolynomial.C (1 / 2) := by
  have h := congrArg constantCoeff (L_spec j F hF0)
  simp only [numL, map_sub, map_mul, map_pow, map_one, constantCoeff_BL j F hF0, constantCoeff_X,
    qS, constantCoeff_C, mul_zero, sub_zero, one_pow, mul_one, constantCoeff_cL, hF0] at h
  -- h : cc (L) * (4 * C (1/2)) = 1
  have h4 : (4 : ℚ[T;T⁻¹]) * LaurentPolynomial.C (1 / 2) = LaurentPolynomial.C 2 := by
    rw [show (4 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 4 from (map_ofNat _ 4).symm, ← map_mul]; norm_num
  rw [h4] at h
  linear_combination LaurentPolynomial.C (1 / 2 : ℚ) * h
    - constantCoeff (L j F) * (by rw [← map_mul]; norm_num :
        LaurentPolynomial.C (1 / 2 : ℚ) * LaurentPolynomial.C 2 = 1)

lemma δA_ofNat (n : ℕ) [n.AtLeastTwo] : δA (no_index (OfNat.ofNat n) : A) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]; exact δA.map_natCast n

lemma δA_lin (j : ℚ) : δA (1 - qS j * X) = 0 := by
  rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, δA_q, δA_X]; simp

lemma δA_cL (j : ℚ) : δA (cL j) = 0 := by
  simp only [cL, Derivation.leibniz, Derivation.leibniz_pow, δA_lin, δA_ofNat, smul_zero, add_zero]

lemma δA_BL (j : ℚ) (F : A) : δA (BL j F) =
    X * F + (2 * (1 - qS j * X) + X * (zS - qS (1 / 2)) - X) * δA F - X * zS * δA (δA F) := by
  simp only [BL, Derivation.leibniz, map_sub, map_add, δA_lin, δA_X, δA_z, δA_q, δA_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul]
  ring

lemma δA_δA_BL (j : ℚ) (F : A) : δA (δA (BL j F)) =
    2 * X * δA F + (2 * (1 - qS j * X) + X * (zS - qS (1 / 2)) - 2 * X) * δA (δA F)
      - X * zS * δA (δA (δA F)) := by
  rw [δA_BL]
  simp only [Derivation.leibniz, map_sub, map_add, δA_lin, δA_X, δA_z, δA_q, δA_ofNat,
    Derivation.map_one_eq_zero, smul_eq_mul]
  ring

lemma L_rel1 (j : ℚ) (F : A) (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) :
    δA (L j F) * (cL j * F) + L j F * (cL j * δA F)
      = 2 * (1 - qS j * X) ^ 2 * BL j F * δA (BL j F) - X := by
  have h := congrArg δA (L_spec j F hF0)
  simp only [numL, Derivation.leibniz, Derivation.leibniz_pow, map_sub, δA_lin, δA_cL, δA_X,
    δA_z, δA_q, δA_ofNat, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul] at h
  linear_combination h

lemma L_rel2 (j : ℚ) (F : A) (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) :
    δA (δA (L j F)) * (cL j * F) + 2 * δA (L j F) * (cL j * δA F) + L j F * (cL j * δA (δA F))
      = 2 * (1 - qS j * X) ^ 2 * (δA (BL j F) ^ 2 + BL j F * δA (δA (BL j F))) := by
  have h := congrArg δA (L_rel1 j F hF0)
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_add, δA_lin, δA_cL, δA_X,
    δA_q, δA_ofNat, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul] at h
  linear_combination h

/-! ### Pushing relations of `A` into its fraction field -/

instance : IsDomain ℚ[T;T⁻¹] := NoZeroDivisors.to_isDomain _

abbrev KA := FractionRing A

abbrev φA : A →+* KA := algebraMap A KA

lemma φA_inj : Function.Injective φA := IsFractionRing.injective A KA

instance : CharZero KA :=
  charZero_of_injective_ringHom
    (φA.comp ((PowerSeries.C).comp (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]))).injective

lemma φ_rat {K : Type*} [Field K] [CharZero K] (f : A →+* K) (q : ℚ) : f (qS q) = (q : K) := by
  rw [qS]; exact eq_ratCast (f.comp ((PowerSeries.C).comp (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]))) q

lemma φ_zi {K : Type*} [Field K] (f : A →+* K) : f ziS = (f zS)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, z_mul_zi, map_one]

lemma φ_z_ne {K : Type*} [Field K] (f : A →+* K) : f zS ≠ 0 := by
  intro h; have := congrArg f z_mul_zi; rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

lemma ne_zero_of_cc {F : A} (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) : F ≠ 0 := by
  rintro rfl; rw [map_zero] at hF0
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)) hF0
  simp at this

lemma lin_ne_zero (j : ℚ) : (1 - qS j * X : A) ≠ 0 := by
  intro h; have := congrArg constantCoeff h
  simp [qS] at this

/-- **Identity 1 applied in `A`**: the ladder maps solutions of `PinU j` to solutions of
`PinU (j+1)`. -/
theorem PinU_L (j : ℚ) (F : A) (hF : PinU j F = 0)
    (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) : PinU (j + 1) (L j F) = 0 := by
  apply φA_inj
  rw [map_zero]
  have hS := congrArg φA (L_spec j F hF0)
  have hT := congrArg φA (L_rel1 j F hF0)
  have hW := congrArg φA (L_rel2 j F hF0)
  have hP := congrArg φA hF
  have hdP := congrArg φA (congrArg δA hF)
  have hb1 := congrArg φA (δA_BL j F)
  have hb2 := congrArg φA (δA_δA_BL j F)
  simp only [PinU, Ebs_eq, numL, cL, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
    map_add, δA_lin, δA_X, δA_z, δA_zi, δA_q, δA_ofNat, Derivation.map_one_eq_zero, map_zero,
    smul_eq_mul, nsmul_eq_mul] at hS hT hW hP hdP hb1 hb2 ⊢
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_neg, map_natCast, φ_rat,
    φ_zi, map_zero] at hS hT hW hP hdP hb1 hb2 ⊢
  have hz := φ_z_ne φA
  have hh : φA X ≠ 0 := by rw [ne_eq, ← map_zero φA]; exact φA_inj.ne X_ne_zero
  have hu : φA F ≠ 0 := by rw [ne_eq, ← map_zero φA]; exact φA_inj.ne (ne_zero_of_cc hF0)
  have hk : 1 - (j : KA) * φA X ≠ 0 := by
    have := φA_inj.ne (lin_ne_zero j); rw [map_zero, map_sub, map_one, map_mul, φ_rat] at this
    exact this
  have hk1 : 1 - ((j : KA) + 1) * φA X ≠ 0 := by
    have := φA_inj.ne (lin_ne_zero (j + 1))
    rw [map_zero, map_sub, map_one, map_mul, φ_rat] at this; push_cast at this; exact this
  push_cast at hS hT hW hP hdP hb1 hb2 ⊢
  have := ladder_U (φA zS) (φA X) (j : KA) (φA F) (φA (δA F)) (φA (δA (δA F)))
    (φA (δA (δA (δA F)))) (φA (L j F)) (φA (δA (L j F))) (φA (δA (δA (L j F))))
    (φA (BL j F)) (φA (δA (BL j F))) (φA (δA (δA (BL j F)))) hz hh hu hk hk1
    (by linear_combination hP) (by linear_combination hdP) (by simp only [BL, map_sub, map_add, map_mul, map_ofNat, φ_rat]; push_cast; ring)
    (by linear_combination hb1) (by linear_combination hb2)
    (by linear_combination hS) (by linear_combination hT) (by linear_combination hW)
  linear_combination this

/-- **Lemma B**: `U_{j+1} = L_j(U_j)`, i.e. `R_{n-j}(τ^j P^F) = τ^{j+1} P^F`. -/
theorem lemmaB (j : ℚ) : U (j + 1) = L j (U j) :=
  PinU_unique (j + 1) _ _ (PinU_U (j + 1)) (PinU_L j (U j) (PinU_U j) (constantCoeff_U j))
    (constantCoeff_U (j + 1)) (constantCoeff_L j (U j) (constantCoeff_U j))

/-! ## 8. Proposition C at `z = 1`

We specialise to `z = 1` *before* passing to a field: `ev1S : A → ℚ[[h]]` is a ring map, and all
relations used by Identity 2 are polynomial relations between `U_j`, `U_j'`, `U_j''` in `A`.
In a field containing `t` with `t² = h` we put `P = t³ u` etc. and apply `identity2_free`. -/

set_option maxHeartbeats 10000000 in
/-- Identity 2 with the derivatives as free variables (no derivation): same proof as
`identity2`. -/
theorem identity2_free {K : Type*} [Field K] [CharZero K] (z n P P1 P2 S1 T1 U1 S2 T2 S3 : K)
    (hz0 : z ≠ 0) (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) (hn2 : n - 2 ≠ 0) (hn3 : n - 3 ≠ 0)
    (hP0 : P ≠ 0) (hS10 : S1 ≠ 0) (hS20 : S2 ≠ 0)
    (hpin : Pin z n P P1 P2 = 0) (h1 : S1 = R z n P P1) (hT1 : T1 = Rd z n P P1 P2)
    (hpin1 : Pin z (n - 1) S1 T1 U1 = 0) (h2 : S2 = R z (n - 1) S1 T1)
    (hT2 : T2 = Rd z (n - 1) S1 T1 U1) (h3 : S3 = R z (n - 2) S2 T2) :
    4 * P * n ^ 2 * (n - 1) ^ 2 * (n - 2) *
      (n ^ 2 * (n - 1) * (2 * n - 3) * P - (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 5 * n + 1) * S1
        + (n - 2) * (2 * n - 3) * (3 * n ^ 2 - 5 * n + 1) * S2
        - (n - 2) * (n - 3) ^ 2 * (2 * n - 1) * S3)
      = (z - 1) * (-24*P1^2*n^6*z^2 - 38*P1^2*n^5*z^3 + 102*P1^2*n^5*z^2 - 16*P1^2*n^4*z^4 + 119*P1^2*n^4*z^3 - 157*P1^2*n^4*z^2 - 2*P1^2*n^3*z^5 + 30*P1^2*n^3*z^4 - 115*P1^2*n^3*z^3 + 105*P1^2*n^3*z^2 + P1^2*n^2*z^5 - 11*P1^2*n^2*z^4 + 34*P1^2*n^2*z^3 - 26*P1^2*n^2*z^2 + 32*P1*P*n^7*z + 152*P1*P*n^6*z^2 - 128*P1*P*n^6*z + 132*P1*P*n^5*z^3 - 536*P1*P*n^5*z^2 + 188*P1*P*n^5*z + 40*P1*P*n^4*z^4 - 346*P1*P*n^4*z^3 + 642*P1*P*n^4*z^2 - 124*P1*P*n^4*z + 4*P1*P*n^3*z^5 - 64*P1*P*n^3*z^4 + 270*P1*P*n^3*z^3 - 310*P1*P*n^3*z^2 + 32*P1*P*n^3*z - 2*P1*P*n^2*z^5 + 22*P1*P*n^2*z^4 - 68*P1*P*n^2*z^3 + 52*P1*P*n^2*z^2 - 96*P^2*n^7*z - 16*P^2*n^7 - 176*P^2*n^6*z^2 + 336*P^2*n^6*z + 48*P^2*n^6 - 102*P^2*n^5*z^3 + 530*P^2*n^5*z^2 - 400*P^2*n^5*z - 44*P^2*n^5 - 24*P^2*n^4*z^4 + 231*P^2*n^4*z^3 - 521*P^2*n^4*z^2 + 192*P^2*n^4*z + 12*P^2*n^4 - 2*P^2*n^3*z^5 + 34*P^2*n^3*z^4 - 155*P^2*n^3*z^3 + 205*P^2*n^3*z^2 - 32*P^2*n^3*z + P^2*n^2*z^5 - 11*P^2*n^2*z^4 + 34*P^2*n^2*z^3 - 26*P^2*n^2*z^2 + 24*n^4*z^2 + 38*n^3*z^3 - 102*n^3*z^2 + 16*n^2*z^4 - 119*n^2*z^3 + 157*n^2*z^2 + 2*n*z^5 - 30*n*z^4 + 115*n*z^3 - 105*n*z^2 - z^5 + 11*z^4 - 34*z^3 + 26*z^2) := by
  have hn1' : n - 1 - 1 ≠ 0 := by rwa [sub_sub, show (1 : K) + 1 = 2 by norm_num]
  have hn2' : n - 2 - 1 ≠ 0 := by rwa [sub_sub, show (2 : K) + 1 = 3 by norm_num]
  have e2 : P2 = PinSol z n P P1 := pin_solve z n P P1 _ hP0 hpin
  -- S1 and its derivative T1, as cleared fractions
  have cS1 : (4*P*n^2*(n - 1)^2) * S1 = (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) := by
    rw [h1, R_eq z n P P1 hn0]
    field_simp
    ring
  have cT1 : (4*P*n^2*(n - 1)^2) * T1 = (-2*P1^2*n^3*z - P1^2*n^2*z^2 + 2*P1^2*n^2*z + 4*P1*P*n^4 + 8*P1*P*n^3*z - 4*P1*P*n^3 + 2*P1*P*n^2*z^2 - 4*P1*P*n^2*z - 8*P^2*n^4 - 6*P^2*n^3*z + 4*P^2*n^3 - P^2*n^2*z^2 + 2*P^2*n^2*z + 2*n*z + z^2 - 2*z) := by
    rw [hT1, e2]
    unfold Rd PinSol
    field_simp
    ring
  -- Identity 1 gives `S1'' = PinSol_{n-1}(S1, S1')`
  have eU1 : U1 = PinSol z (n - 1) S1 T1 := pin_solve _ _ _ _ _ hS10 hpin1
  have hD1 : (4*P*n^2*(n - 1)^2) ≠ 0 := by simp [hn0, hn1, hP0]
  have hD2 : (4*P*n^2*(n - 2)^2*(n - 1)^2) ≠ 0 := by simp [hn0, hn1, hn2, hP0]
  have hNS1 : (P1^2*n^2*z^2 - 4*P1*P*n^3*z - 2*P1*P*n^2*z^2 + 4*P^2*n^4 + 4*P^2*n^3*z + P^2*n^2*z^2 - z^2) ≠ 0 := by rw [← cS1]; exact mul_ne_zero hD1 hS10
  have hc1 : (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2 : K) ≠ 0 := by simp [hn1, hn1']
  have hc2 : (4 * (n - 2) ^ 2 * (n - 2 - 1) ^ 2 : K) ≠ 0 := by simp [hn2, hn2']
  -- S2
  have rawS2 : (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2) * S1 ^ 1 * S2
      = (n - 1) ^ 2 * ((z + 2 * (n - 1)) * S1 - z * T1) ^ 2 - z ^ 2 := by
    rw [h2, R_eq z (n - 1) S1 T1 hn1]
    field_simp
  have cS2 : (4*P*n^2*(n - 2)^2*(n - 1)^2) * S2 = (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) := by
    have key := step_S _ _ _ _ _ _ S1 T1 S2 z (n - 1) rawS2 cS1 cT1 (fact_S2 z n P P1)
    rcases mul_eq_zero.1 key with h0 | h0
    · exfalso; exact mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero 1 hNS1)) (pow_ne_zero 1 hD1) h0
    · exact sub_eq_zero.1 h0
  have hNS2 : (4*P1^2*n^4*z^2 + 4*P1^2*n^3*z^3 - 8*P1^2*n^3*z^2 + P1^2*n^2*z^4 - 4*P1^2*n^2*z^3 + 4*P1^2*n^2*z^2 - 8*P1*P*n^5*z - 20*P1*P*n^4*z^2 + 16*P1*P*n^4*z - 12*P1*P*n^3*z^3 + 28*P1*P*n^3*z^2 - 8*P1*P*n^3*z - 2*P1*P*n^2*z^4 + 8*P1*P*n^2*z^3 - 8*P1*P*n^2*z^2 + 4*P^2*n^6 + 16*P^2*n^5*z - 8*P^2*n^5 + 20*P^2*n^4*z^2 - 24*P^2*n^4*z + 4*P^2*n^4 + 8*P^2*n^3*z^3 - 20*P^2*n^3*z^2 + 8*P^2*n^3*z + P^2*n^2*z^4 - 4*P^2*n^2*z^3 + 4*P^2*n^2*z^2 - 4*n^2*z^2 - 4*n*z^3 + 8*n*z^2 - z^4 + 4*z^3 - 4*z^2) ≠ 0 := by rw [← cS2]; exact mul_ne_zero hD2 hS20
  -- S2'
  have rawT2 : (4 * (n - 1) ^ 2 * (n - 1 - 1) ^ 2) * S1 ^ 2 * T2 = ((z + 2 * (n - 1)) * S1 - z * T1) * (2 * (n - 1) ^ 2 * S1 ^ 2 + 2 * (n - 1) ^ 2 * (z + 2 * (n - 1) - 1) * S1 * T1 - (z * (n - 1) ^ 2 * T1 ^ 2 + (n - 1) ^ 2 * (4 * (n - 1) + z) * S1 ^ 2 - z)) - 2 * z * S1 - ((n - 1) ^ 2 * ((z + 2 * (n - 1)) * S1 - z * T1) ^ 2 - z ^ 2) * T1 := by
    rw [hT2, eU1]
    unfold Rd PinSol
    field_simp
    ring
  have cT2 : (4*P*n^2*(n - 2)^2*(n - 1)^2) * T2 = (-4*P1^2*n^5*z - 10*P1^2*n^4*z^2 + 16*P1^2*n^4*z - 6*P1^2*n^3*z^3 + 26*P1^2*n^3*z^2 - 20*P1^2*n^3*z - P1^2*n^2*z^4 + 8*P1^2*n^2*z^3 - 16*P1^2*n^2*z^2 + 8*P1^2*n^2*z + 4*P1*P*n^6 + 32*P1*P*n^5*z - 16*P1*P*n^5 + 40*P1*P*n^4*z^2 - 96*P1*P*n^4*z + 20*P1*P*n^4 + 16*P1*P*n^3*z^3 - 80*P1*P*n^3*z^2 + 80*P1*P*n^3*z - 8*P1*P*n^3 + 2*P1*P*n^2*z^4 - 16*P1*P*n^2*z^3 + 32*P1*P*n^2*z^2 - 16*P1*P*n^2*z - 16*P^2*n^6 - 44*P^2*n^5*z + 48*P^2*n^5 - 34*P^2*n^4*z^2 + 104*P^2*n^4*z - 40*P^2*n^4 - 10*P^2*n^3*z^3 + 54*P^2*n^3*z^2 - 60*P^2*n^3*z + 8*P^2*n^3 - P^2*n^2*z^4 + 8*P^2*n^2*z^3 - 16*P^2*n^2*z^2 + 8*P^2*n^2*z + 4*n^3*z + 10*n^2*z^2 - 16*n^2*z + 6*n*z^3 - 26*n*z^2 + 20*n*z + z^4 - 8*z^3 + 16*z^2 - 8*z) := by
    have key := step_T _ _ _ _ _ _ S1 T1 T2 z (n - 1) rawT2 cS1 cT1 (fact_T2 z n P P1)
    rcases mul_eq_zero.1 key with h0 | h0
    · exfalso; exact mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero 2 hNS1)) (pow_ne_zero 1 hD1) h0
    · exact sub_eq_zero.1 h0
  -- S3
  have rawS3 : (4 * (n - 2) ^ 2 * (n - 2 - 1) ^ 2) * S2 ^ 1 * S3
      = (n - 2) ^ 2 * ((z + 2 * (n - 2)) * S2 - z * T2) ^ 2 - z ^ 2 := by
    rw [h3, R_eq z (n - 2) S2 T2 hn2]
    field_simp
  have cS3 : (4*P*n^2*(n - 3)^2*(n - 2)^2*(n - 1)^2) * S3 = (9*P1^2*n^6*z^2 + 24*P1^2*n^5*z^3 - 54*P1^2*n^5*z^2 + 22*P1^2*n^4*z^4 - 108*P1^2*n^4*z^3 + 117*P1^2*n^4*z^2 + 8*P1^2*n^3*z^5 - 66*P1^2*n^3*z^4 + 156*P1^2*n^3*z^3 - 108*P1^2*n^3*z^2 + P1^2*n^2*z^6 - 12*P1^2*n^2*z^5 + 48*P1^2*n^2*z^4 - 72*P1^2*n^2*z^3 + 36*P1^2*n^2*z^2 - 12*P1*P*n^7*z - 70*P1*P*n^6*z^2 + 72*P1*P*n^6*z - 112*P1*P*n^5*z^3 + 348*P1*P*n^5*z^2 - 156*P1*P*n^5*z - 72*P1*P*n^4*z^4 + 416*P1*P*n^4*z^3 - 590*P1*P*n^4*z^2 + 144*P1*P*n^4*z - 20*P1*P*n^3*z^5 + 176*P1*P*n^3*z^4 - 464*P1*P*n^3*z^3 + 384*P1*P*n^3*z^2 - 48*P1*P*n^3*z - 2*P1*P*n^2*z^6 + 24*P1*P*n^2*z^5 - 96*P1*P*n^2*z^4 + 144*P1*P*n^2*z^3 - 72*P1*P*n^2*z^2 + 4*P^2*n^8 + 36*P^2*n^7*z - 24*P^2*n^7 + 105*P^2*n^6*z^2 - 184*P^2*n^6*z + 52*P^2*n^6 + 112*P^2*n^5*z^3 - 438*P^2*n^5*z^2 + 324*P^2*n^5*z - 48*P^2*n^5 + 54*P^2*n^4*z^4 - 348*P^2*n^4*z^3 + 589*P^2*n^4*z^2 - 224*P^2*n^4*z + 16*P^2*n^4 + 12*P^2*n^3*z^5 - 110*P^2*n^3*z^4 + 308*P^2*n^3*z^3 - 276*P^2*n^3*z^2 + 48*P^2*n^3*z + P^2*n^2*z^6 - 12*P^2*n^2*z^5 + 48*P^2*n^2*z^4 - 72*P^2*n^2*z^3 + 36*P^2*n^2*z^2 - 9*n^4*z^2 - 24*n^3*z^3 + 54*n^3*z^2 - 22*n^2*z^4 + 108*n^2*z^3 - 117*n^2*z^2 - 8*n*z^5 + 66*n*z^4 - 156*n*z^3 + 108*n*z^2 - z^6 + 12*z^5 - 48*z^4 + 72*z^3 - 36*z^2) := by
    have key := step_S _ _ _ _ _ _ S2 T2 S3 z (n - 2) rawS3 cS2 cT2 (fact_S3 z n P P1)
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
  · exact sub_eq_zero.1 h0

/-- Identity 2 in `U`-form at `z = 1` (`h = t²`). -/
theorem id2U {K : Type*} [Field K] [CharZero K] (t u0 a0 b0 u1 a1 b1 u2 a2 u3 : K)
    (ht : t ≠ 0) (h1h : 1 - t ^ 2 ≠ 0) (h2h : 1 - 2 * t ^ 2 ≠ 0) (h3h : 1 - 3 * t ^ 2 ≠ 0)
    (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (p0 : 4 * u0 ^ 2 - 1 - t ^ 2 * (2 * u0 * b0 - a0 ^ 2 + u0 * a0 - 7 / 4 * u0 ^ 2) = 0)
    (r1 : u1 * (4 * (1 - t ^ 2) ^ 2 * u0) = ((2 + t ^ 2 / 2) * u0 - t ^ 2 * a0) ^ 2 - t ^ 2)
    (r1' : a1 * (4 * (1 - t ^ 2) ^ 2 * u0) + u1 * (4 * (1 - t ^ 2) ^ 2 * a0)
      = 2 * ((2 + t ^ 2 / 2) * u0 - t ^ 2 * a0)
        * (t ^ 2 * u0 + (2 + t ^ 2 / 2 - t ^ 2) * a0 - t ^ 2 * b0) - t ^ 2)
    (p1 : 4 * (1 - t ^ 2) ^ 3 * u1 ^ 2 - 1
      - t ^ 2 * (1 - t ^ 2) ^ 2 * (2 * u1 * b1 - a1 ^ 2 + u1 * a1 - 7 / 4 * u1 ^ 2) = 0)
    (r2 : u2 * (4 * (1 - 2 * t ^ 2) ^ 2 * (1 - t ^ 2) ^ 2 * u1)
      = (1 - t ^ 2) ^ 2 * ((2 * (1 - t ^ 2) + t ^ 2 / 2) * u1 - t ^ 2 * a1) ^ 2 - t ^ 2)
    (r2' : a2 * (4 * (1 - 2 * t ^ 2) ^ 2 * (1 - t ^ 2) ^ 2 * u1)
        + u2 * (4 * (1 - 2 * t ^ 2) ^ 2 * (1 - t ^ 2) ^ 2 * a1)
      = 2 * (1 - t ^ 2) ^ 2 * ((2 * (1 - t ^ 2) + t ^ 2 / 2) * u1 - t ^ 2 * a1)
        * (t ^ 2 * u1 + (2 * (1 - t ^ 2) + t ^ 2 / 2 - t ^ 2) * a1 - t ^ 2 * b1) - t ^ 2)
    (r3 : u3 * (4 * (1 - 3 * t ^ 2) ^ 2 * (1 - 2 * t ^ 2) ^ 2 * u2)
      = (1 - 2 * t ^ 2) ^ 2 * ((2 * (1 - 2 * t ^ 2) + t ^ 2 / 2) * u2 - t ^ 2 * a2) ^ 2 - t ^ 2) :
    (1 - t ^ 2) * (2 - 3 * t ^ 2) * u0
      - (1 - t ^ 2) * (2 - t ^ 2) * (3 - 5 * t ^ 2 + t ^ 4) * u1
      + (1 - 2 * t ^ 2) * (2 - 3 * t ^ 2) * (3 - 5 * t ^ 2 + t ^ 4) * u2
      - (1 - 2 * t ^ 2) * (1 - 3 * t ^ 2) ^ 2 * (2 - t ^ 2) * u3 = 0 := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hn0 : (t ^ 2)⁻¹ ≠ 0 := inv_ne_zero ht2
  have hinv : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht2
  have hn1 : (t ^ 2)⁻¹ - 1 ≠ 0 := by
    intro h; apply h1h; linear_combination t ^ 2 * h - hinv
  have hn2 : (t ^ 2)⁻¹ - 2 ≠ 0 := by
    intro h; apply h2h; linear_combination t ^ 2 * h - hinv
  have hn3 : (t ^ 2)⁻¹ - 3 ≠ 0 := by
    intro h; apply h3h; linear_combination t ^ 2 * h - hinv
  have h2h' : 1 - t ^ 2 * 2 ≠ 0 := by rwa [mul_comm]
  have h3h' : 1 - t ^ 2 * 3 ≠ 0 := by rwa [mul_comm]
  have em1 : (t ^ 2)⁻¹ - 1 = (1 - t ^ 2) / t ^ 2 := by field_simp
  have em11 : (t ^ 2)⁻¹ - 1 - 1 = (1 - 2 * t ^ 2) / t ^ 2 := by field_simp; ring
  have em2 : (t ^ 2)⁻¹ - 2 = (1 - 2 * t ^ 2) / t ^ 2 := by field_simp
  have em21 : (t ^ 2)⁻¹ - 2 - 1 = (1 - 3 * t ^ 2) / t ^ 2 := by field_simp; ring
  have hc0 : 4 * (1 - t ^ 2) ^ 2 * u0 ≠ 0 := by simp [h1h, hu0]
  have hc1 : 4 * (1 - 2 * t ^ 2) ^ 2 * (1 - t ^ 2) ^ 2 * u1 ≠ 0 := by simp [h1h, h2h, hu1]
  have hc2 : 4 * (1 - 3 * t ^ 2) ^ 2 * (1 - 2 * t ^ 2) ^ 2 * u2 ≠ 0 := by simp [h2h, h3h, hu2]
  have eu1 := eq_div_of_mul_eq hc0 r1
  have ea1 : a1 = (2 * ((2 + t ^ 2 / 2) * u0 - t ^ 2 * a0)
        * (t ^ 2 * u0 + (2 + t ^ 2 / 2 - t ^ 2) * a0 - t ^ 2 * b0) - t ^ 2
        - u1 * (4 * (1 - t ^ 2) ^ 2 * a0)) / (4 * (1 - t ^ 2) ^ 2 * u0) := by
    rw [eq_div_iff hc0]; linear_combination r1'
  have eu2 := eq_div_of_mul_eq hc1 r2
  have ea2 : a2 = (2 * (1 - t ^ 2) ^ 2 * ((2 * (1 - t ^ 2) + t ^ 2 / 2) * u1 - t ^ 2 * a1)
        * (t ^ 2 * u1 + (2 * (1 - t ^ 2) + t ^ 2 / 2 - t ^ 2) * a1 - t ^ 2 * b1) - t ^ 2
        - u2 * (4 * (1 - 2 * t ^ 2) ^ 2 * (1 - t ^ 2) ^ 2 * a1))
        / (4 * (1 - 2 * t ^ 2) ^ 2 * (1 - t ^ 2) ^ 2 * u1) := by
    rw [eq_div_iff hc1]; linear_combination r2'
  have eu3 := eq_div_of_mul_eq hc2 r3
  have hpin : Pin 1 (t ^ 2)⁻¹ (t ^ 3 * u0) (t ^ 3 * (a0 + u0 / 2)) (t ^ 3 * (b0 + a0 - u0 / 4)) = 0 := by
    have e : Pin 1 (t ^ 2)⁻¹ (t ^ 3 * u0) (t ^ 3 * (a0 + u0 / 2)) (t ^ 3 * (b0 + a0 - u0 / 4))
        = -t ^ 4 * (4 * u0 ^ 2 - 1 - t ^ 2 * (2 * u0 * b0 - a0 ^ 2 + u0 * a0 - 7 / 4 * u0 ^ 2)) := by
      unfold Pin; field_simp; ring
    rw [e, p0, mul_zero]
  have h1 : t ^ 3 * u1 = R 1 (t ^ 2)⁻¹ (t ^ 3 * u0) (t ^ 3 * (a0 + u0 / 2)) := by
    rw [eu1]; unfold R; field_simp; ring
  have hT1 : t ^ 3 * (a1 + u1 / 2)
      = Rd 1 (t ^ 2)⁻¹ (t ^ 3 * u0) (t ^ 3 * (a0 + u0 / 2)) (t ^ 3 * (b0 + a0 - u0 / 4)) := by
    rw [ea1, eu1]; unfold Rd; field_simp; ring
  have hpin1 : Pin 1 ((t ^ 2)⁻¹ - 1) (t ^ 3 * u1) (t ^ 3 * (a1 + u1 / 2))
      (t ^ 3 * (b1 + a1 - u1 / 4)) = 0 := by
    have e : Pin 1 ((t ^ 2)⁻¹ - 1) (t ^ 3 * u1) (t ^ 3 * (a1 + u1 / 2)) (t ^ 3 * (b1 + a1 - u1 / 4))
        = -t ^ 4 / (1 - t ^ 2) ^ 2 * (4 * (1 - t ^ 2) ^ 3 * u1 ^ 2 - 1
          - t ^ 2 * (1 - t ^ 2) ^ 2 * (2 * u1 * b1 - a1 ^ 2 + u1 * a1 - 7 / 4 * u1 ^ 2)) := by
      unfold Pin; field_simp; ring
    rw [e, p1, mul_zero]
  have h2 : t ^ 3 * u2 = R 1 ((t ^ 2)⁻¹ - 1) (t ^ 3 * u1) (t ^ 3 * (a1 + u1 / 2)) := by
    rw [eu2]; unfold R; rw [em11, em1]; field_simp; ring
  have hT2 : t ^ 3 * (a2 + u2 / 2)
      = Rd 1 ((t ^ 2)⁻¹ - 1) (t ^ 3 * u1) (t ^ 3 * (a1 + u1 / 2)) (t ^ 3 * (b1 + a1 - u1 / 4)) := by
    rw [ea2, eu2]; unfold Rd; rw [em11, em1]; field_simp; ring
  have h3 : t ^ 3 * u3 = R 1 ((t ^ 2)⁻¹ - 2) (t ^ 3 * u2) (t ^ 3 * (a2 + u2 / 2)) := by
    rw [eu3]; unfold R; rw [em21, em2]; field_simp; ring
  have hG := identity2_free 1 (t ^ 2)⁻¹ (t ^ 3 * u0) (t ^ 3 * (a0 + u0 / 2))
    (t ^ 3 * (b0 + a0 - u0 / 4)) (t ^ 3 * u1) (t ^ 3 * (a1 + u1 / 2)) (t ^ 3 * (b1 + a1 - u1 / 4))
    (t ^ 3 * u2) (t ^ 3 * (a2 + u2 / 2)) (t ^ 3 * u3) one_ne_zero hn0 hn1 hn2 hn3
    (mul_ne_zero (pow_ne_zero 3 ht) hu0) (mul_ne_zero (pow_ne_zero 3 ht) hu1)
    (mul_ne_zero (pow_ne_zero 3 ht) hu2) hpin h1 hT1 hpin1 h2 hT2 h3
  rw [sub_self, zero_mul] at hG
  have hfac : 4 * (t ^ 3 * u0) * ((t ^ 2)⁻¹) ^ 2 * ((t ^ 2)⁻¹ - 1) ^ 2 * ((t ^ 2)⁻¹ - 2) ≠ 0 := by
    have := mul_ne_zero (pow_ne_zero 3 ht) hu0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) this) (pow_ne_zero 2 hn0))
      (pow_ne_zero 2 hn1)) hn2
  have hrec := (mul_eq_zero.1 hG).resolve_left hfac
  rw [show (1 - t ^ 2) * (2 - 3 * t ^ 2) * u0
      - (1 - t ^ 2) * (2 - t ^ 2) * (3 - 5 * t ^ 2 + t ^ 4) * u1
      + (1 - 2 * t ^ 2) * (2 - 3 * t ^ 2) * (3 - 5 * t ^ 2 + t ^ 4) * u2
      - (1 - 2 * t ^ 2) * (1 - 3 * t ^ 2) ^ 2 * (2 - t ^ 2) * u3
      = t ^ 5 * (((t ^ 2)⁻¹) ^ 2 * ((t ^ 2)⁻¹ - 1) * (2 * (t ^ 2)⁻¹ - 3) * (t ^ 3 * u0)
        - ((t ^ 2)⁻¹ - 1) * (2 * (t ^ 2)⁻¹ - 1) * (3 * ((t ^ 2)⁻¹) ^ 2 - 5 * (t ^ 2)⁻¹ + 1)
          * (t ^ 3 * u1)
        + ((t ^ 2)⁻¹ - 2) * (2 * (t ^ 2)⁻¹ - 3) * (3 * ((t ^ 2)⁻¹) ^ 2 - 5 * (t ^ 2)⁻¹ + 1)
          * (t ^ 3 * u2)
        - ((t ^ 2)⁻¹ - 2) * ((t ^ 2)⁻¹ - 3) ^ 2 * (2 * (t ^ 2)⁻¹ - 1) * (t ^ 3 * u3)) by
      field_simp <;> ring, hrec, mul_zero]

/-- The ring of series at `z = 1`, a field containing it, and an algebraically closed field
(to have `√h`). -/
abbrev Bq := PowerSeries ℚ
abbrev KB := FractionRing Bq
abbrev LB := AlgebraicClosure KB

def ψ : Bq →+* LB := (algebraMap KB LB).comp (algebraMap Bq KB)

lemma ψ_inj : Function.Injective ψ :=
  (algebraMap KB LB).injective.comp (IsFractionRing.injective Bq KB)

lemma ψ_C (c : ℚ) : ψ (PowerSeries.C c) = (c : LB) := eq_ratCast (ψ.comp PowerSeries.C) c

instance : CharZero LB := charZero_of_injective_ringHom (f := ψ.comp PowerSeries.C)
  (ψ.comp PowerSeries.C).injective

/-- Evaluation at `z = 1`, coefficientwise. -/
def ev1S : A →+* Bq := PowerSeries.map ev1

def χ : A →+* LB := ψ.comp ev1S

lemma ev1S_C (r : ℚ[T;T⁻¹]) : ev1S (PowerSeries.C r) = PowerSeries.C (ev1 r) := by
  rw [ev1S, map_C]

lemma χ_z : χ zS = 1 := by
  rw [χ, RingHom.comp_apply, zS, ev1S_C, ev1_T, map_one, map_one]

lemma χ_zi : χ ziS = 1 := by
  rw [χ, RingHom.comp_apply, ziS, ev1S_C, ev1_T, map_one, map_one]

lemma ev1S_ne_zero {F : A} (hF0 : constantCoeff F = LaurentPolynomial.C (1 / 2)) : ev1S F ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [← coeff_zero_eq_constantCoeff_apply, ev1S, coeff_map, coeff_zero_eq_constantCoeff_apply, hF0,
    ev1_C, map_zero] at this
  norm_num at this

lemma ψ_ne_zero {f : Bq} (hf : f ≠ 0) : ψ f ≠ 0 := by
  rw [ne_eq, ← map_zero ψ]; exact ψ_inj.ne hf

/-- **Proposition C** (at `z = 1`, multiplied out): with `y_j = U_j(1)`,
`Σ_j q_j(h) (1 - jh) y_j = 0`, where `q_j(h) = h³ c_j^σ(1/h)` are the coefficients of
(sigma-rec1). -/
theorem propC :
    (2 - 5 * X + 3 * X ^ 2) * ((1 - PowerSeries.C 0 * X) * ev1S (U 0))
      + (-6 + 13 * X - 7 * X ^ 2 + X ^ 3) * ((1 - PowerSeries.C 1 * X) * ev1S (U 1))
      + (6 - 19 * X + 17 * X ^ 2 - 3 * X ^ 3) * ((1 - PowerSeries.C 2 * X) * ev1S (U 2))
      + (-2 + 11 * X - 17 * X ^ 2 + 6 * X ^ 3) * ((1 - PowerSeries.C 3 * X) * ev1S (U 3))
      = (0 : Bq) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (ψ X) (n := 2) two_pos
  have e1 := lemmaB 0
  have e2 := lemmaB 1
  have e3 := lemmaB 2
  norm_num at e1 e2 e3
  have c0 := constantCoeff_U 0
  have c1 := constantCoeff_U 1
  have c2 := constantCoeff_U 2
  have p0 := congrArg χ (PinU_U 0)
  have p1 := congrArg χ (PinU_U 1)
  have r1 := congrArg χ (L_spec 0 (U 0) c0)
  have r1' := congrArg χ (L_rel1 0 (U 0) c0)
  have r2 := congrArg χ (L_spec 1 (U 1) c1)
  have r2' := congrArg χ (L_rel1 1 (U 1) c1)
  have r3 := congrArg χ (L_spec 2 (U 2) c2)
  rw [← e1] at r1 r1'
  rw [← e2] at r2 r2'
  rw [← e3] at r3
  simp only [δA_BL] at r1' r2'
  simp only [PinU, Ebs_eq, numL, cL, δA_BL, BL, map_sub, map_add, map_mul, map_pow, map_one,
    map_ofNat, φ_rat, χ_z, χ_zi, map_zero] at p0 p1 r1 r1' r2 r2' r3
  have hX : χ X = t ^ 2 := by rw [χ, RingHom.comp_apply, ev1S, map_X]; exact ht.symm
  rw [hX] at p0 p1 r1 r1' r2 r2' r3
  push_cast at p0 p1 r1 r1' r2 r2' r3
  have ht0 : t ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero] at ht
    exact ψ_ne_zero X_ne_zero ht.symm
  have hlin : ∀ c : ℚ, c ≠ 0 → 1 - (c : LB) * t ^ 2 ≠ 0 := by
    intro c hc h
    have hne : (1 - PowerSeries.C c * X : Bq) ≠ 0 := by
      intro h'; have := congrArg constantCoeff h'; simp at this
    apply ψ_ne_zero hne
    rw [map_sub, map_one, map_mul, ← ht]
    rw [ψ_C]; exact h
  have h1h : 1 - t ^ 2 ≠ 0 := by simpa using hlin 1 one_ne_zero
  have h2h : 1 - 2 * t ^ 2 ≠ 0 := by simpa using hlin 2 two_ne_zero
  have h3h : 1 - 3 * t ^ 2 ≠ 0 := by simpa using hlin 3 three_ne_zero
  have hu : ∀ j : ℚ, χ (U j) ≠ 0 := fun j => ψ_ne_zero (ev1S_ne_zero (constantCoeff_U j))
  have key := id2U t (χ (U 0)) (χ (δA (U 0))) (χ (δA (δA (U 0)))) (χ (U 1)) (χ (δA (U 1)))
    (χ (δA (δA (U 1)))) (χ (U 2)) (χ (δA (U 2))) (χ (U 3)) ht0 h1h h2h h3h (hu 0) (hu 1) (hu 2)
    (by linear_combination p0) (by linear_combination r1) (by linear_combination r1')
    (by linear_combination p1) (by linear_combination r2) (by linear_combination r2')
    (by linear_combination r3)
  have hχ : ∀ F : A, ψ (ev1S F) = χ F := fun _ => rfl
  apply ψ_inj
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_zero, ψ_C, hχ]
  rw [← ht]
  push_cast
  linear_combination key

/-! ## 9. Coefficient extraction (Lemma 15) -/

lemma hasSubst_gQ (j : ℚ) : HasSubst (X * wser j 1 : Bq) :=
  HasSubst.of_constantCoeff_zero' (by simp)

lemma ev1S_ιh (f : PowerSeries ℚ) : ev1S (ιh f) = f := by
  ext k; rw [ev1S, ιh, coeff_map, coeff_map, ev1_C]

lemma ev1S_U (j : ℚ) :
    ev1S (U j) = wser j (3 / 2) * PowerSeries.subst (X * wser j 1 : Bq) (ev1S Vser) := by
  rw [U, map_mul, ev1S_ιh, σ_apply]
  congr 1
  have := map_subst (hasSubst_gS j) (h := ev1) Vser
  refine this.trans ?_
  congr 1
  show ev1S (gS j) = _
  rw [gS]
  exact ev1S_ιh _

/-- Coefficients of `(1-jh)^{-a} · v(h/(1-jh))`. -/
lemma coeff_shift (j a : ℚ) (v : Bq) (N : ℕ) :
    coeff N (wser j a * PowerSeries.subst (X * wser j 1 : Bq) v)
      = ∑ l ∈ Finset.range (N + 1),
          coeff l v * (j ^ (N - l) * poch (a + l) (N - l) / (N - l).factorial) := by
  -- split `v` into a polynomial part and a part of order `> N`
  set p : Bq := ∑ d ∈ Finset.range (N + 1), PowerSeries.C (coeff d v) * X ^ d with hp
  obtain ⟨r, hr⟩ : X ^ (N + 1) ∣ v - p := by
    refine X_pow_dvd_iff.2 fun m hm => ?_
    rw [map_sub, hp, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (N + 1)) m, if_pos (Finset.mem_range.2 hm), sub_self]
  have hv : v = p + X ^ (N + 1) * r := by rw [← hr]; ring
  have hS := hasSubst_gQ j
  have hsub : PowerSeries.subst (X * wser j 1 : Bq) v
      = ∑ d ∈ Finset.range (N + 1), PowerSeries.C (coeff d v) * (X * wser j 1) ^ d
        + (X * wser j 1) ^ (N + 1) * PowerSeries.subst (X * wser j 1 : Bq) r := by
    conv_lhs => rw [hv, hp]
    rw [← coe_substAlgHom hS]
    simp only [map_add, map_sum, map_mul, map_pow, coe_substAlgHom hS, subst_X hS, subst_C] <;> rfl
  rw [hsub, mul_add, Finset.mul_sum, map_add, map_sum]
  rw [show wser j a * ((X * wser j 1) ^ (N + 1) * PowerSeries.subst (X * wser j 1 : Bq) r)
      = X ^ (N + 1) * (wser j a * wser j 1 ^ (N + 1) * PowerSeries.subst (X * wser j 1 : Bq) r)
      by ring, coeff_X_pow_mul', if_neg (by omega), add_zero]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdN : d ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
  rw [show wser j a * (PowerSeries.C (coeff d v) * (X * wser j 1) ^ d)
      = PowerSeries.C (coeff d v) * (X ^ d * wser j (a + d)) by
        rw [mul_pow, wser_pow, ← wser_mul]; push_cast; ring_nf,
    coeff_C_mul, coeff_X_pow_mul', if_pos hdN, coeff_wser]


/-- The generic coefficient `[h^N] (1-ih)^{-1/2} (h/(1-ih))^l`, times `v_l`. -/
def fT (v : Bq) (i : ℚ) (N l : ℕ) : ℚ :=
  coeff l v * (i ^ (N - l) * poch (1 / 2 + l) (N - l) / (N - l).factorial)

lemma coeff_Y (i : ℚ) (v : Bq) (N : ℕ) :
    coeff N (wser i (1 / 2) * PowerSeries.subst (X * wser i 1 : Bq) v)
      = ∑ l ∈ Finset.range (N + 1), fT v i N l := by
  rw [coeff_shift]; rfl

lemma coeff_poly3 (c0 c1 c2 c3 : ℚ) (Y : Bq) (k : ℕ) :
    coeff (k + 3) ((PowerSeries.C c0 + PowerSeries.C c1 * X + PowerSeries.C c2 * X ^ 2
      + PowerSeries.C c3 * X ^ 3) * Y)
      = c0 * coeff (k + 3) Y + c1 * coeff (k + 2) Y + c2 * coeff (k + 1) Y + c3 * coeff k Y := by
  simp only [add_mul, map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul]
  rw [if_pos (by omega), if_pos (by omega), show k + 3 - 2 = k + 1 by omega,
    show k + 3 - 3 = k by omega]

/-- The per-index identity behind Lemma 15 / Cor. 16: the coefficient of `v_l` (`l < K`) in
`[h^{K+2}] Σ_i q_i(h) (1-ih)^{-1/2} v(h/(1-ih))` is `-α_{l,K}`. -/
lemma alpha_identity (v : Bq) (l m : ℕ) :
    2 * fT v 0 (l + m + 3) l + (-5) * fT v 0 (l + m + 2) l + 3 * fT v 0 (l + m + 1) l
      + 0 * fT v 0 (l + m) l
    + ((-6) * fT v 1 (l + m + 3) l + 13 * fT v 1 (l + m + 2) l + (-7) * fT v 1 (l + m + 1) l
      + 1 * fT v 1 (l + m) l)
    + (6 * fT v 2 (l + m + 3) l + (-19) * fT v 2 (l + m + 2) l + 17 * fT v 2 (l + m + 1) l
      + (-3) * fT v 2 (l + m) l)
    + ((-2) * fT v 3 (l + m + 3) l + 11 * fT v 3 (l + m + 2) l + (-17) * fT v 3 (l + m + 1) l
      + 6 * fT v 3 (l + m) l)
    = -(alpha l (l + m + 1) * coeff l v) := by
  simp only [fT, alpha]
  rw [show l + m + 3 - l = m + 3 by omega, show l + m + 2 - l = m + 2 by omega,
    show l + m + 1 - l = m + 1 by omega, show l + m - l = m by omega, Nat.add_sub_cancel,
    show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl,
    add_comm (1 / 2 : ℚ) (l : ℚ)]
  simp only [zero_pow (Nat.succ_ne_zero _), one_pow]
  ring

lemma split1 (f : ℕ → ℚ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1 + 1), f l = ∑ l ∈ Finset.range (k + 1), f l + f (k + 1) :=
  Finset.sum_range_succ f (k + 1)

lemma split2 (f : ℕ → ℚ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 2 + 1), f l
      = ∑ l ∈ Finset.range (k + 1), f l + f (k + 1) + f (k + 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]

lemma split3 (f : ℕ → ℚ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 3 + 1), f l
      = ∑ l ∈ Finset.range (k + 1), f l + f (k + 1) + f (k + 2) + f (k + 3) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]

/-- **Lemma 15 (coefficient extraction).** A formal solution `v` of (sigma-rec1) (in the
form of `propC`) satisfies the recurrence of Corollary 16. -/
theorem extraction (v : Bq)
    (hv : (PowerSeries.C 2 + PowerSeries.C (-5) * X + PowerSeries.C 3 * X ^ 2
            + PowerSeries.C 0 * X ^ 3) * (wser 0 (1 / 2) * PowerSeries.subst (X * wser 0 1 : Bq) v)
        + (PowerSeries.C (-6) + PowerSeries.C 13 * X + PowerSeries.C (-7) * X ^ 2
            + PowerSeries.C 1 * X ^ 3) * (wser 1 (1 / 2) * PowerSeries.subst (X * wser 1 1 : Bq) v)
        + (PowerSeries.C 6 + PowerSeries.C (-19) * X + PowerSeries.C 17 * X ^ 2
            + PowerSeries.C (-3) * X ^ 3) * (wser 2 (1 / 2) * PowerSeries.subst (X * wser 2 1 : Bq) v)
        + (PowerSeries.C (-2) + PowerSeries.C 11 * X + PowerSeries.C (-17) * X ^ 2
            + PowerSeries.C 6 * X ^ 3) * (wser 3 (1 / 2) * PowerSeries.subst (X * wser 3 1 : Bq) v)
        = 0) (k : ℕ) :
    8 * ((k : ℚ) + 1) * coeff (k + 1) v
      = ∑ l ∈ Finset.range (k + 1), alpha l (k + 1) * coeff l v := by
  have E := congrArg (coeff (k + 3)) hv
  simp only [map_add, coeff_poly3, coeff_Y] at E
  rw [map_zero] at E
  rw [split3, split2, split1, split3, split2, split1, split3, split2, split1, split3, split2,
    split1] at E
  have hmain : ∑ l ∈ Finset.range (k + 1),
      (2 * fT v 0 (k + 3) l + (-5) * fT v 0 (k + 2) l + 3 * fT v 0 (k + 1) l + 0 * fT v 0 k l
      + ((-6) * fT v 1 (k + 3) l + 13 * fT v 1 (k + 2) l + (-7) * fT v 1 (k + 1) l
        + 1 * fT v 1 k l)
      + (6 * fT v 2 (k + 3) l + (-19) * fT v 2 (k + 2) l + 17 * fT v 2 (k + 1) l
        + (-3) * fT v 2 k l)
      + ((-2) * fT v 3 (k + 3) l + 11 * fT v 3 (k + 2) l + (-17) * fT v 3 (k + 1) l
        + 6 * fT v 3 k l))
      = -∑ l ∈ Finset.range (k + 1), alpha l (k + 1) * coeff l v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = l + m := ⟨k - l, by have := Finset.mem_range.1 hl; omega⟩
    exact alpha_identity v l m
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmain
  have hb : 2 * (fT v 0 (k + 3) (k + 1) + fT v 0 (k + 3) (k + 2) + fT v 0 (k + 3) (k + 3))
      + (-5) * (fT v 0 (k + 2) (k + 1) + fT v 0 (k + 2) (k + 2)) + 3 * fT v 0 (k + 1) (k + 1)
      + ((-6) * (fT v 1 (k + 3) (k + 1) + fT v 1 (k + 3) (k + 2) + fT v 1 (k + 3) (k + 3))
      + 13 * (fT v 1 (k + 2) (k + 1) + fT v 1 (k + 2) (k + 2)) + (-7) * fT v 1 (k + 1) (k + 1))
      + (6 * (fT v 2 (k + 3) (k + 1) + fT v 2 (k + 3) (k + 2) + fT v 2 (k + 3) (k + 3))
      + (-19) * (fT v 2 (k + 2) (k + 1) + fT v 2 (k + 2) (k + 2)) + 17 * fT v 2 (k + 1) (k + 1))
      + ((-2) * (fT v 3 (k + 3) (k + 1) + fT v 3 (k + 3) (k + 2) + fT v 3 (k + 3) (k + 3))
      + 11 * (fT v 3 (k + 2) (k + 1) + fT v 3 (k + 2) (k + 2)) + (-17) * fT v 3 (k + 1) (k + 1))
      = 8 * ((k : ℚ) + 1) * coeff (k + 1) v := by
    simp only [fT, show k + 3 - (k + 1) = 2 by omega, show k + 3 - (k + 2) = 1 by omega,
      Nat.sub_self, show k + 2 - (k + 1) = 1 by omega, poch, Nat.factorial]
    push_cast
    ring
  linear_combination E - hmain - hb

/-! ## 10. The main theorem -/

/-- The series `v = V(1;h) = Σ_k V_k(1) h^k = (1/2) Σ_k d^F_k h^k`. -/
lemma coeff_vS (k : ℕ) : coeff k (ev1S Vser) = dF k / 2 := by
  rw [ev1S, coeff_map, Vser, coeff_mk, dF]; ring

/-- **The recurrence of Corollary 16 for `d^F_k = 2 V_k(1)`.** -/
theorem dF_rec (k : ℕ) :
    dF (k + 1) = (∑ j : Fin (k + 1), alpha j (k + 1) * dF j) / (8 * (k + 1)) := by
  have hY : ∀ i : ℚ, (1 - PowerSeries.C i * X) * ev1S (U i)
      = wser i (1 / 2) * PowerSeries.subst (X * wser i 1 : Bq) (ev1S Vser) := by
    intro i
    rw [ev1S_U, ← wser_neg_one, ← mul_assoc, wser_mul]; norm_num
  have hv := propC
  rw [hY, hY, hY, hY] at hv
  have hv' := extraction (ev1S Vser) (by
    rw [← hv]
    simp only [map_ofNat, map_neg, map_zero, map_one]
    ring) k
  simp only [coeff_vS] at hv'
  rw [Fin.sum_univ_eq_sum_range (fun j => alpha j (k + 1) * dF j)]
  rw [eq_div_iff (by positivity)]
  push_cast
  have : ∑ l ∈ Finset.range (k + 1), alpha l (k + 1) * dF l
      = 2 * ∑ l ∈ Finset.range (k + 1), alpha l (k + 1) * (dF l / 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
  rw [this, ← hv']
  ring

/-- **Main theorem (Brent–Glasser–Guttmann Conjecture 11, formal part).** For the paper's `d_k`,
defined by the exact recurrence of Corollary 16 (`d_0 = 1`, `8k d_k = Σ_{j<k} α_{j,k} d_j`),
`64^k d_k` is an integer for every `k`. -/
theorem conjecture (k : ℕ) : ∃ m : ℤ, (64 : ℚ) ^ k * d k = m :=
  conjecture_of_dF_rec dF_rec k

/-- The paper's `d_k` coincide with the formal Pinney coefficients `d^F_k = 2 V_k(1)`. -/
theorem d_eq_dF (k : ℕ) : d k = dF k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [d.eq_1, dF_zero]
    | k + 1 =>
      rw [d.eq_2, dF_rec k]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [ih j (by have := j.isLt; omega)]

/-- `r_k = 64^k d_k ∈ 2ℤ` for `k ≥ 1`. -/
theorem conjecture_even (k : ℕ) (hk : 1 ≤ k) : ∃ m : ℤ, (64 : ℚ) ^ k * d k = 2 * m := by
  rw [d_eq_dF, ← r_eq_dF]; exact r_even k hk

end Bgg

#print axioms Bgg.Vser_spec
#print axioms Bgg.PinU_U
#print axioms Bgg.PinU_unique
#print axioms Bgg.ladder_U
#print axioms Bgg.lemmaB
#print axioms Bgg.identity2_free
#print axioms Bgg.id2U
#print axioms Bgg.propC
#print axioms Bgg.extraction
#print axioms Bgg.dF_rec
#print axioms Bgg.d_eq_dF
#print axioms Bgg.conjecture
#print axioms Bgg.conjecture_even
