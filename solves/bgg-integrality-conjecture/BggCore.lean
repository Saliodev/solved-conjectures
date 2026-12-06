import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Brent–Glasser–Guttmann integrality conjecture: the algebraic core (PROOF.md §1, §4)

Formalised here (no `sorry`, no `native_decide`):

* `W k ∈ ℚ[z,1/z]`, defined by the recursion obtained from `W² = 1 + 4x·H(W)`, `W_0 = 1`,
  where `H(W) = 8zWW'' - 4zW'^2 + 4WW' - (3/z)W^2 - 4zW^2` and `' = d/dz` (`D`).
* `Wser_spec`   : the generating series satisfies `W² = 1 + 4x H(W)` in `ℚ[z,1/z][[x]]`.
* `Wser_unique` : it is the unique such series with constant term `1`.
* `W_even`      : `W_k ∈ 2ℤ[z,1/z]` for `k ≥ 1` (the Claim of §4);  `W_integral` for all `k`.
* `r_integer`, `r_even` : `r_k := W_k(1) ∈ ℤ`, and `∈ 2ℤ` for `k ≥ 1`.
* `W_eq_V`      : `W(z;x) = 2 V(z;64x)` where `V` is the formal Pinney series of Lemma A
  (`4V² = 1 + hE(V)`, `V_0 = 1/2`); hence `r_eq_dF : r_k = 64^k d^F_k` with `d^F_k = 2V_k(1)`,
  and `dF_integral : 64^k d^F_k ∈ ℤ`.
* `d`           : the paper's `d_k`, defined by its exact recurrence (Cor. 16,
  `8k d_k = ∑_{j<k} α_{j,k} d_j`, `d_0 = 1`); `d_eq_r_small` : `64^k d_k = r_k` for `k ≤ 2`.

NOT formalised (taken from the paper / PROOF.md):
* The analytic input: that `ρ_n = a_n b_n` has the asymptotic expansion
  `-(1/(2n^{3/2})) ∑ d_k n^{-k}` (Cor. 10, Thm. 3, Temme) and that these `d_k` are the unique formal
  solution of (rho-rec1) with `d_0 = 1` (Lemma 15; leading coefficient `8k`), i.e. satisfy Cor. 16.
  This link from the asymptotics of `ρ_n` to the formal recurrence is taken from the paper.
* The general identification `d_k = d^F_k` (PROOF.md §2–3: the shift `τ` on
  `ℚ[z^{±1/2}]((h^{1/2}))`, Lemma B membership/uniqueness, Prop. C, and the coefficient extraction
  of (rho-rec1) giving Cor. 16).  Its two computer-algebra identities ARE formalised, in abstract
  differential-field form, in `BggLadder.lean` (`ladder_pinney` = Identity 1, `identity2` =
  Identity 2).  For `k ≤ 2` the identification is checked here (`d_eq_r_small`).
-/

open LaurentPolynomial

noncomputable section

namespace Bgg

variable {R : Type*} [CommRing R]

/-- Euler operator `θ = z d/dz` on Laurent polynomials: `θ (z^n) = n z^n`. -/
def theta (f : R[T;T⁻¹]) : R[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun n : ℤ => (n : R) * f.coeff n)
      (Set.Finite.subset f.coeff.support.finite_toSet (by
        intro n hn
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        intro h; apply hn; simp [h])))

@[simp] lemma theta_coeff (f : R[T;T⁻¹]) (n : ℤ) : (theta f).coeff n = (n : R) * f.coeff n := rfl

lemma theta_map {S : Type*} [CommRing S] (g : R →+* S) (f : R[T;T⁻¹]) :
    theta (AddMonoidAlgebra.mapRingHom ℤ g f) = AddMonoidAlgebra.mapRingHom ℤ g (theta f) := by
  ext n; simp

/-- The derivative `d/dz` on Laurent polynomials: `D f = z⁻¹ θ f`. -/
def D (f : R[T;T⁻¹]) : R[T;T⁻¹] := T (-1) * theta f

lemma theta_T (n : ℤ) : theta (T n : R[T;T⁻¹]) = (n : R[T;T⁻¹]) * T n := by
  ext m
  simp only [theta_coeff, T_apply]
  rw [show ((n : R[T;T⁻¹])) = C (n : R) by simp, ← single_eq_C_mul_T]
  -- coefficient of `single n (n:R)` at `m`
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h <;> simp_all

lemma D_T (n : ℤ) : D (T n : R[T;T⁻¹]) = (n : R[T;T⁻¹]) * T (n - 1) := by
  rw [D, theta_T, T_sub]; ring

lemma mapT {S : Type*} [CommRing S] (g : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ g (T n) = T n := by
  simp only [T, AddMonoidAlgebra.mapRingHom_single, map_one]

lemma D_map {S : Type*} [CommRing S] (g : R →+* S) (f : R[T;T⁻¹]) :
    D (AddMonoidAlgebra.mapRingHom ℤ g f) = AddMonoidAlgebra.mapRingHom ℤ g (D f) := by
  rw [D, D, map_mul, mapT, theta_map]

/-- The polarised differential polynomial: `H(W) = ∑_{i,j} Hb(W_i,W_j) x^{i+j}`, where
`H(W) = 8zWW'' - 4zW'^2 + 4WW' - (3/z)W^2 - 4zW^2`. -/
def Hb (f g : R[T;T⁻¹]) : R[T;T⁻¹] :=
  8 * T 1 * (f * D (D g)) - 4 * T 1 * (D f * D g) + 4 * (f * D g)
    - 3 * T (-1) * (f * g) - 4 * T 1 * (f * g)

lemma Hb_map {S : Type*} [CommRing S] (g : R →+* S) (a b : R[T;T⁻¹]) :
    Hb (AddMonoidAlgebra.mapRingHom ℤ g a) (AddMonoidAlgebra.mapRingHom ℤ g b) =
      AddMonoidAlgebra.mapRingHom ℤ g (Hb a b) := by
  simp only [Hb, D_map, map_sub, map_add, map_mul, mapT, map_ofNat]

/-- `W_k ∈ ℚ[z,1/z]`: the coefficients of the unique solution `W = ∑ W_k x^k`, `W_0 = 1`,
of `W² = 1 + 4x H(W)`.  Comparing coefficients of `x^{k+1}`:
`2 W_{k+1} + ∑_{0<i<k+1} W_i W_{k+1-i} = 4 [x^k] H(W)`. -/
def W : ℕ → ℚ[T;T⁻¹]
  | 0 => 1
  | k + 1 => 2 * (∑ i : Fin (k + 1), Hb (W i) (W (k - i)))
      - C (1 / 2 : ℚ) * ∑ i : Fin k, W (i + 1) * W (k - i)
termination_by k => k
decreasing_by
  all_goals first
    | (have := i.isLt; omega)
    | omega

/-- Integer "half" sequence: `W_k = 2 G_k` for `k ≥ 1`, computed entirely in `ℤ[z,1/z]`. -/
def G : ℕ → ℤ[T;T⁻¹]
  | 0 => 0
  | k + 1 => (∑ i : Fin (k + 1),
        Hb (if (i : ℕ) = 0 then 1 else 2 * G i) (if k - (i : ℕ) = 0 then 1 else 2 * G (k - i)))
      - ∑ i : Fin k, G (i + 1) * G (k - i)
termination_by k => k
decreasing_by
  all_goals first
    | (have := i.isLt; omega)
    | omega

/-- The inclusion `ℤ[z,1/z] → ℚ[z,1/z]`. -/
abbrev ι : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)

lemma half_two : C (1 / 2 : ℚ) * (2 : ℚ[T;T⁻¹]) = 1 := by
  rw [show (2 : ℚ[T;T⁻¹]) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num

theorem W_eq_G (k : ℕ) : W k = ι (if k = 0 then 1 else 2 * G k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [W.eq_1]
    | k + 1 =>
      rw [W.eq_2, G.eq_2, if_neg (Nat.succ_ne_zero k)]
      have h1 : ∀ i : Fin (k + 1), Hb (W i) (W (k - i)) =
          ι (Hb (if (i : ℕ) = 0 then 1 else 2 * G i)
            (if k - (i : ℕ) = 0 then 1 else 2 * G (k - i))) := by
        intro i
        rw [ih i (by have := i.isLt; omega), ih (k - i) (by omega), Hb_map]
      have h2 : ∀ i : Fin k, W (i + 1) * W (k - i) = 4 * ι (G (i + 1) * G (k - i)) := by
        intro i
        have := i.isLt
        rw [ih (i + 1) (by omega), ih (k - i) (by omega), if_neg (by omega), if_neg (by omega)]
        simp only [map_mul, map_ofNat]; ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i),
        ← Finset.mul_sum, ← map_sum, ← map_sum]
      simp only [map_mul, map_sub, map_ofNat]
      linear_combination (-2 * ι (∑ i : Fin k, G (i + 1) * G (k - i))) * half_two

/-- **Integrality (Claim of §4).** For `k ≥ 1`, `W_k ∈ 2ℤ[z,1/z]`. -/
theorem W_even (k : ℕ) (hk : 1 ≤ k) : ∃ g : ℤ[T;T⁻¹], W k = ι (2 * g) :=
  ⟨G k, by rw [W_eq_G, if_neg (by omega)]⟩

theorem W_integral (k : ℕ) : ∃ g : ℤ[T;T⁻¹], W k = ι g :=
  ⟨_, W_eq_G k⟩

/-! ### The generating series: `W² = 1 + 4x H(W)` in `ℚ[z,1/z][[x]]` -/

open PowerSeries in
/-- Coefficientwise `d/dz` on `ℚ[z,1/z][[x]]`. -/
def Dser (F : PowerSeries ℚ[T;T⁻¹]) : PowerSeries ℚ[T;T⁻¹] :=
  PowerSeries.mk fun k => D (coeff k F)

/-- `H(W) = 8zWW'' - 4zW'^2 + 4WW' - (3/z)W^2 - 4zW^2` on `ℚ[z,1/z][[x]]`. -/
def Hser (F : PowerSeries ℚ[T;T⁻¹]) : PowerSeries ℚ[T;T⁻¹] :=
  PowerSeries.C (8 * T 1) * (F * Dser (Dser F)) - PowerSeries.C (4 * T 1) * (Dser F * Dser F)
    + PowerSeries.C 4 * (F * Dser F) - PowerSeries.C (3 * T (-1)) * (F * F)
    - PowerSeries.C (4 * T 1) * (F * F)

open PowerSeries in
lemma coeff_Hser (F : PowerSeries ℚ[T;T⁻¹]) (k : ℕ) :
    coeff k (Hser F) = ∑ i : Fin (k + 1), Hb (coeff i F) (coeff (k - i) F) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Hb (coeff i F) (coeff (k - i) F))]
  simp only [Hser, map_sub, map_add, coeff_C_mul]
  simp only [coeff_mul, Dser, coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Hb] <;> ring

open PowerSeries in
lemma coeff_sq_succ (F : PowerSeries ℚ[T;T⁻¹]) (k : ℕ) :
    coeff (k + 1) (F ^ 2) = 2 * coeff 0 F * coeff (k + 1) F
      + ∑ i : Fin k, coeff (i + 1) F * coeff (k - i) F := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ', Fin.sum_univ_eq_sum_range (fun i => coeff (i + 1) F * coeff (k - i) F)]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right]
  ring

open PowerSeries in
lemma four_X_mul (F : PowerSeries ℚ[T;T⁻¹]) (k : ℕ) :
    coeff (k + 1) (4 * X * F) = 4 * coeff k F := by
  rw [show (4 : PowerSeries ℚ[T;T⁻¹]) * X * F = X * (PowerSeries.C 4 * F) by
    rw [show (4 : PowerSeries ℚ[T;T⁻¹]) = PowerSeries.C 4 from (map_ofNat _ 4).symm]; ring,
    coeff_succ_X_mul, coeff_C_mul]

/-- The generating series `W(z;x) = ∑ W_k x^k`. -/
def Wser : PowerSeries ℚ[T;T⁻¹] := PowerSeries.mk W

open PowerSeries in
/-- **(*)** `W² = 1 + 4x H(W)`. -/
theorem Wser_spec : Wser ^ 2 = 1 + 4 * X * Hser Wser := by
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero => simp [Wser, sq, coeff_mul, W.eq_1]
  | succ k =>
    rw [coeff_sq_succ, map_add, four_X_mul, coeff_Hser, coeff_one, if_neg (Nat.succ_ne_zero k)]
    simp only [Wser, coeff_mk]
    rw [W.eq_1, W.eq_2 k]
    linear_combination (-(∑ i : Fin k, W (i + 1) * W (k - i))) * half_two

open PowerSeries in
/-- Uniqueness: `W` is the only series with constant term `1` satisfying (*). -/
theorem Wser_unique (F : PowerSeries ℚ[T;T⁻¹]) (h0 : coeff 0 F = 1)
    (h : F ^ 2 = 1 + 4 * X * Hser F) : F = Wser := by
  refine PowerSeries.ext fun k => ?_
  simp only [Wser, coeff_mk]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [h0, W.eq_1]
    | k + 1 =>
      have e := congrArg (coeff (k + 1)) h
      rw [coeff_sq_succ, map_add, four_X_mul, coeff_Hser, coeff_one,
        if_neg (Nat.succ_ne_zero k), h0] at e
      have s1 : ∑ i : Fin (k + 1), Hb (coeff i F) (coeff (k - i) F)
          = ∑ i : Fin (k + 1), Hb (W i) (W (k - i)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [ih i (by have := i.isLt; omega), ih (k - i) (by omega)]
      have s2 : ∑ i : Fin k, coeff (i + 1) F * coeff (k - i) F
          = ∑ i : Fin k, W (i + 1) * W (k - i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [ih (i + 1) (by have := i.isLt; omega), ih (k - i) (by omega)]
      rw [s1, s2] at e
      rw [W.eq_2 k]
      linear_combination C (1 / 2 : ℚ) * e
        - (coeff (k + 1) F - 2 * ∑ i : Fin (k + 1), Hb (W i) (W (k - i))) * half_two

/-! ### Evaluation at `z = 1` -/

/-- Evaluation `ℚ[z,1/z] → ℚ` at `z = 1`. -/
def ev1 : ℚ[T;T⁻¹] →+* ℚ := LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)

/-- `r_k := W_k(1)`. -/
def r (k : ℕ) : ℚ := ev1 (W k)

lemma ev1_ι (p : ℤ[T;T⁻¹]) :
    ev1 (ι p) = ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) p : ℤ) : ℚ) := by
  rw [ev1, ι, LaurentPolynomial.eval₂_mapRingHom, RingHom.id_comp]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a => simp

/-- **Theorem 1 (integrality, from the generating function).** `r_k = W_k(1) ∈ ℤ`,
and `r_k ∈ 2ℤ` for `k ≥ 1`. -/
theorem r_integer (k : ℕ) : ∃ m : ℤ, r k = m := by
  obtain ⟨g, hg⟩ := W_integral k
  exact ⟨_, by rw [r, hg, ev1_ι]⟩

theorem r_even (k : ℕ) (hk : 1 ≤ k) : ∃ m : ℤ, r k = 2 * m := by
  obtain ⟨g, hg⟩ := W_even k hk
  refine ⟨LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) g, ?_⟩
  rw [r, hg, ev1_ι, map_mul, map_ofNat]; push_cast; ring

/-! ### Linearity of `θ` and `D` -/

section lin

lemma theta_add (f g : R[T;T⁻¹]) : theta (f + g) = theta f + theta g := by
  ext n; simp [AddMonoidAlgebra.coeff_add, mul_add]

lemma theta_sub (f g : R[T;T⁻¹]) : theta (f - g) = theta f - theta g := by
  ext n; simp [AddMonoidAlgebra.coeff_sub, mul_sub]

lemma theta_C_mul (a : R) (f : R[T;T⁻¹]) : theta (C a * f) = C a * theta f := by
  ext n
  rw [← smul_eq_C_mul, ← smul_eq_C_mul]
  simp only [theta_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

lemma D_add (f g : R[T;T⁻¹]) : D (f + g) = D f + D g := by
  rw [D, D, D, theta_add, mul_add]

lemma D_sub (f g : R[T;T⁻¹]) : D (f - g) = D f - D g := by
  rw [D, D, D, theta_sub, mul_sub]

lemma D_C_mul (a : R) (f : R[T;T⁻¹]) : D (C a * f) = C a * D f := by
  rw [D, D, theta_C_mul]; ring

lemma D_C_mul_T (a : R) (n : ℤ) : D (C a * T n) = C ((n : R) * a) * T (n - 1) := by
  rw [D_C_mul, D_T, map_mul, map_intCast]; ring

lemma D_zero : D (0 : R[T;T⁻¹]) = 0 := by
  rw [D, show theta (0 : R[T;T⁻¹]) = 0 by ext n; simp, mul_zero]

lemma D_one : D (1 : R[T;T⁻¹]) = 0 := by
  rw [← T_zero, D_T]; simp

lemma Hb_C_mul (a b : R) (f g : R[T;T⁻¹]) :
    Hb (C a * f) (C b * g) = C (a * b) * Hb f g := by
  simp only [Hb, D_C_mul, map_mul]; ring

end lin

/-! ### The formal Pinney series `V` (Lemma A) and the scaling `W = 2 V(z; 64x)` -/

/-- Polarised `E(V) = 2zVV'' - zV'^2 + VV' - (3/(4z))V^2 - zV^2`. -/
def Eb (f g : ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] :=
  2 * T 1 * (f * D (D g)) - T 1 * (D f * D g) + f * D g
    - C (3 / 4 : ℚ) * T (-1) * (f * g) - T 1 * (f * g)

lemma Hb_eq_four_Eb (f g : ℚ[T;T⁻¹]) : Hb f g = 4 * Eb f g := by
  have h34 : C (3 / 4 : ℚ) * (4 : ℚ[T;T⁻¹]) = 3 := by
    rw [show (4 : ℚ[T;T⁻¹]) = C 4 from (map_ofNat C 4).symm,
      show (3 : ℚ[T;T⁻¹]) = C 3 from (map_ofNat C 3).symm, ← map_mul]; norm_num
  simp only [Hb, Eb]
  linear_combination (T (-1) * (f * g)) * h34

/-- Coefficients `V_k ∈ ℚ[z,1/z]` of the unique formal solution `V = ∑ V_k h^k`, `V_0 = 1/2`,
of `4V² = 1 + h E(V)` (Lemma A of PROOF.md; `P^F = z^{1/2} h^{3/2} V`). -/
def V : ℕ → ℚ[T;T⁻¹]
  | 0 => C (1 / 2 : ℚ)
  | k + 1 => C (1 / 4 : ℚ) * (∑ i : Fin (k + 1), Eb (V i) (V (k - i)))
      - ∑ i : Fin k, V (i + 1) * V (k - i)
termination_by k => k
decreasing_by
  all_goals first
    | (have := i.isLt; omega)
    | omega

lemma quarter_four : C (1 / 4 : ℚ) * (4 : ℚ[T;T⁻¹]) = 1 := by
  rw [show (4 : ℚ[T;T⁻¹]) = C 4 from (map_ofNat C 4).symm, ← map_mul]; norm_num

/-- `W_k = 2 · 64^k · V_k`, i.e. `W(z;x) = 2 V(z;64x)`. -/
theorem W_eq_V (k : ℕ) : W k = C (2 * 64 ^ k : ℚ) * V k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [W.eq_1, V.eq_1, ← map_mul]; norm_num
    | k + 1 =>
      rw [W.eq_2, V.eq_2]
      have h1 : ∀ i : Fin (k + 1), Hb (W i) (W (k - i)) =
          C (4 * 64 ^ k : ℚ) * (4 * Eb (V i) (V (k - i))) := by
        intro i
        have hi := i.isLt
        rw [ih i (by omega), ih (k - i) (by omega), Hb_C_mul, Hb_eq_four_Eb]
        congr 2
        rw [show (2 * 64 ^ (i : ℕ) * (2 * 64 ^ (k - i)) : ℚ) = 4 * (64 ^ (i : ℕ) * 64 ^ (k - i))
          by ring, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2 : ∀ i : Fin k, W (i + 1) * W (k - i) =
          C (4 * 64 ^ (k + 1) : ℚ) * (V (i + 1) * V (k - i)) := by
        intro i
        have hi := i.isLt
        rw [ih (i + 1) (by omega), ih (k - i) (by omega)]
        rw [show C (4 * 64 ^ (k + 1) : ℚ) = C (2 * 64 ^ ((i : ℕ) + 1)) * C (2 * 64 ^ (k - i)) by
          rw [← map_mul]; congr 1
          rw [show (2 * 64 ^ ((i : ℕ) + 1) * (2 * 64 ^ (k - i)) : ℚ)
              = 4 * (64 ^ ((i : ℕ) + 1) * 64 ^ (k - i)) by ring, ← pow_add]
          congr 2; omega]
        ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun i _ => h2 i),
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [map_mul, map_pow, map_ofNat]
      linear_combination
        (-(32 * 64 ^ k * ∑ i : Fin (k + 1), Eb (V i) (V (k - i)))) * quarter_four
        - (128 * 64 ^ k * ∑ i : Fin k, V (i + 1) * V (k - i)) * half_two

/-- The formal-Pinney coefficients at `z = 1`: `d^F_k := 2 V_k(1)` (§3 of PROOF.md). -/
def dF (k : ℕ) : ℚ := 2 * ev1 (V k)

lemma ev1_C (a : ℚ) : ev1 (C a) = a := by simp [ev1]
lemma ev1_T (n : ℤ) : ev1 (T n) = 1 := by simp [ev1]

/-- `r_k = 64^k d^F_k`; hence `64^k d^F_k ∈ ℤ` (and `∈ 2ℤ` for `k ≥ 1`). -/
theorem r_eq_dF (k : ℕ) : r k = 64 ^ k * dF k := by
  rw [r, dF, W_eq_V, map_mul, ev1_C]; ring

theorem dF_integral (k : ℕ) : ∃ m : ℤ, (64 : ℚ) ^ k * dF k = m := by
  rw [← r_eq_dF]; exact r_integer k

/-! ### The paper's `d_k`, defined by its exact recurrence (Corollary 16) -/

/-- Rising factorial `(t)_l`. -/
def poch (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | l + 1 => poch t l * (t + l)

/-- `α_{j,k}` of Corollary 16 (`m = k - j ≥ 1`, `τ = j + 1/2`). -/
def alpha (j k : ℕ) : ℚ :=
  let m := k - j
  let t : ℚ := j + 1 / 2
  (-1 + 3 * 2 ^ (m - 1) - 2 * 3 ^ m) * (poch t (m - 1) / (m - 1).factorial)
    + (7 - 17 * 2 ^ m + 17 * 3 ^ m) * (poch t m / m.factorial)
    + (-13 + 38 * 2 ^ m - 33 * 3 ^ m) * (poch t (m + 1) / (m + 1).factorial)
    + 6 * (1 - 4 * 2 ^ m + 3 * 3 ^ m) * (poch t (m + 2) / (m + 2).factorial)

/-- The paper's `d_k`: `d_0 = 1`, `8k d_k = ∑_{j<k} α_{j,k} d_j` (Corollary 16; by Lemma 15
this is the unique formal solution of (rho-rec1) with `d_0 = 1`). -/
def d : ℕ → ℚ
  | 0 => 1
  | k + 1 => (∑ j : Fin (k + 1), alpha j (k + 1) * d j) / (8 * (k + 1))
termination_by k => k
decreasing_by
  all_goals first
    | (have := j.isLt; omega)
    | omega

lemma d_one : d 1 = -7 / 32 := by
  rw [d.eq_2]; simp [d.eq_1, alpha, poch, Nat.factorial]; norm_num

lemma d_two : d 2 = 43 / 2048 := by
  rw [d.eq_2, Fin.sum_univ_two]; simp [d_one, d.eq_1, alpha, poch, Nat.factorial]; norm_num

lemma W_one : W 1 = C (-6 : ℚ) * T (-1) + C (-8 : ℚ) * T 1 := by
  rw [W.eq_2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Nat.sub_zero, add_zero,
    mul_zero, sub_zero, zero_add]
  simp only [W.eq_1, Hb, D_one, D_zero]
  simp only [map_neg, map_ofNat]
  ring

lemma r_one : r 1 = -14 := by
  rw [r, W_one]; simp [ev1_C, ev1_T]; norm_num

lemma r_two : r 2 = 86 := by
  rw [r, W.eq_2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
    Nat.sub_self, zero_add, add_zero]
  simp only [W.eq_1, W_one]
  simp only [Hb]
  simp only [D_add, D_sub, D_C_mul_T, D_one, D_zero]
  simp only [map_add, map_sub, map_mul, map_ofNat, ev1_C, ev1_T, mul_zero, zero_mul]
  norm_num

/-- Agreement of the paper's recurrence with `W_k(1)/64^k` for `k ≤ 2` (sanity check;
the general identification is NOT formalised, see the header). -/
theorem d_eq_r_small : ∀ k ≤ 2, (64 : ℚ) ^ k * d k = r k := by
  intro k hk
  interval_cases k
  · simp [d.eq_1, r, W.eq_1]
  · rw [d_one, r_one]; norm_num
  · rw [d_two, r_two]; norm_num

lemma dF_zero : dF 0 = 1 := by
  rw [dF, V.eq_1, ev1_C]; norm_num

/-- **Conditional form of the conjecture.**  The only missing link (PROOF.md §2–3, not formalised)
is that the formal Pinney coefficients `d^F_k` satisfy the paper's recurrence (Cor. 16).  Given
that, the paper's `d_k` equal `d^F_k`, and `64^k d_k ∈ ℤ` for every `k`. -/
theorem conjecture_of_dF_rec
    (hrec : ∀ k : ℕ, dF (k + 1) = (∑ j : Fin (k + 1), alpha j (k + 1) * dF j) / (8 * (k + 1))) :
    ∀ k : ℕ, ∃ m : ℤ, (64 : ℚ) ^ k * d k = m := by
  have hd : ∀ k, d k = dF k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => rw [d.eq_1, dF_zero]
      | k + 1 =>
        rw [d.eq_2, hrec k]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [ih j (by have := j.isLt; omega)]
  intro k
  rw [hd k]
  exact dF_integral k

end Bgg

#print axioms Bgg.W_eq_G
#print axioms Bgg.W_even
#print axioms Bgg.Wser_spec
#print axioms Bgg.Wser_unique
#print axioms Bgg.r_integer
#print axioms Bgg.r_even
#print axioms Bgg.W_eq_V
#print axioms Bgg.r_eq_dF
#print axioms Bgg.dF_integral
#print axioms Bgg.d_eq_r_small
#print axioms Bgg.conjecture_of_dF_rec
