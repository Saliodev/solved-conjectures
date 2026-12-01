import Mathlib

open Finset

namespace Choc

/-- Chocolate numbers, by the recurrence of Ji–Khovanova–Park–Song:
`B 1 = 1`, `B n = ∑_{m=1}^{n-1} C(2n-2, 2m-1) B m B (n-m) + (2n-2)!`. (`B 0 = 0` is a dummy.) -/
def B : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((2 * n).factorial : ℤ) +
      ∑ i : Fin n, (((2 * n).choose (2 * i.val + 1) : ℕ) : ℤ) * B (i.val + 1) * B (n - i.val)
decreasing_by all_goals (have := i.isLt; omega)

lemma B_succ (n : ℕ) : B (n + 1) = ((2 * n).factorial : ℤ) +
    ∑ i ∈ range n, (((2 * n).choose (2 * i + 1) : ℕ) : ℤ) * B (i + 1) * B (n - i) := by
  rw [B, Fin.sum_univ_eq_sum_range (fun i => (((2 * n).choose (2 * i + 1) : ℕ) : ℤ) * B (i + 1) * B (n - i)) n]

/-- odd-indexed generating sequence `g = Σ B_n x^[2n-1]` -/
def g (k : ℕ) : ℤ := if k % 2 = 1 then B (k / 2 + 1) else 0
def c : ℕ → ℤ
  | 0 => 1
  | j + 1 => (4 * (j : ℤ) ^ 2 - 2 * j - 1) * c j
def u (n : ℕ) : ℤ := if n % 2 = 0 then c (n / 2) else 0
def Qz (n : ℕ) : ℤ := if n % 2 = 0 then (n.factorial : ℤ) else 0

lemma g_odd (i : ℕ) : g (2 * i + 1) = B (i + 1) := by
  simp only [g]; rw [if_pos (by omega)]; congr 2; omega
lemma g_even (i : ℕ) : g (2 * i) = 0 := by
  simp only [g]; rw [if_neg (by omega)]

lemma sum_split (m : ℕ) (F : ℕ → ℤ) :
    ∑ k ∈ range (2 * m + 1), F k = ∑ i ∈ range (m + 1), F (2 * i) + ∑ i ∈ range m, F (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => F (2 * i)) (m + 1), sum_range_succ (fun i => F (2 * i + 1)) m]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

/-- Riccati equation `g' = g² + 1/(1-x²)` coefficientwise. -/
lemma riccati (n : ℕ) :
    g (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * g k * g (n - k) + Qz n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring, g_odd, B_succ, sum_split]
    simp only [Qz, g_even, mul_zero, zero_mul, sum_const_zero, zero_add]
    rw [if_pos (by omega)]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [g_odd, show 2 * m - (2 * i + 1) = 2 * (m - i - 1) + 1 by omega, g_odd,
      show m - i - 1 + 1 = m - i by omega]
  · have h1 : g (2 * m + 1 + 1) = 0 := by rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, g_even]
    rw [h1, Qz, if_neg (by omega), add_zero]
    symm
    refine sum_eq_zero fun k hk => ?_
    have hk := mem_range.mp hk
    rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [show a + a = 2 * a by ring, g_even]; ring
    · rw [show 2 * m + 1 - (2 * a + 1) = 2 * (m - a) by omega, g_even]; ring

lemma u_rec (n : ℕ) : u (n + 2) = ((n : ℤ) * (n - 1) - 1) * u n := by
  simp only [u]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (m + m + 2) / 2 = m + 1 by omega,
      show (m + m) / 2 = m by omega, c]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega)]; ring

lemma g_zero : g 0 = 0 := g_even 0
lemma u_zero : u 0 = 1 := rfl
lemma u_one : u 1 = 0 := rfl

/-- `B_n ≡ 0 (mod 2)` for `n ≥ 2` (the paper's `p = 2` case). -/
lemma B_mod_two (n : ℕ) (hn : 2 ≤ n) : (B n : ZMod 2) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [B_succ]
  push_cast
  have h1 : ((2 * n).factorial : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_factorial (by norm_num) (by omega)
  rw [h1, zero_add]
  refine sum_involution (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi := mem_range.mp hi
    rw [Nat.choose_symm_of_eq_add (show 2 * n = (2 * (n - 1 - i) + 1) + (2 * i + 1) by omega),
      show n - 1 - i + 1 = n - i by omega, show n - (n - 1 - i) = i + 1 by omega]
    rw [show ∀ x y z : ZMod 2, x * y * z + x * z * y = (2 : ZMod 2) * (x * y * z) by
      intros; ring]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · intro i hi hne heq
    apply hne
    have hi := mem_range.mp hi
    have hn2 : n = 2 * i + 1 := by omega
    have : ((2 * n).choose (2 * i + 1) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← hn2, ← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.two_dvd_centralBinom_of_one_le (by omega)
    rw [this]; ring
  · intro i hi; have := mem_range.mp hi; exact mem_range.mpr (by omega)
  · intro i hi; have := mem_range.mp hi; omega


/-! ## Hurwitz (divided-power) series -/

@[ext] structure H (R : Type) where
  c : ℕ → R

namespace H
variable {R : Type} [CommRing R]

instance : Zero (H R) := ⟨⟨fun _ => 0⟩⟩
instance : One (H R) := ⟨⟨fun n => if n = 0 then 1 else 0⟩⟩
instance : Add (H R) := ⟨fun a b => ⟨fun n => a.c n + b.c n⟩⟩
instance : Neg (H R) := ⟨fun a => ⟨fun n => -a.c n⟩⟩
instance : Sub (H R) := ⟨fun a b => ⟨fun n => a.c n - b.c n⟩⟩
instance : Mul (H R) :=
  ⟨fun a b => ⟨fun n => ∑ k ∈ range (n + 1), (n.choose k : R) * a.c k * b.c (n - k)⟩⟩
instance : SMul ℕ (H R) := ⟨fun m a => ⟨fun n => m • a.c n⟩⟩
instance : SMul ℤ (H R) := ⟨fun m a => ⟨fun n => m • a.c n⟩⟩
instance : NatCast (H R) := ⟨fun m => ⟨fun n => if n = 0 then (m : R) else 0⟩⟩
instance : IntCast (H R) := ⟨fun m => ⟨fun n => if n = 0 then (m : R) else 0⟩⟩
instance : Pow (H R) ℕ := ⟨fun a n => npowRec n a⟩

@[simp] lemma zero_c (n : ℕ) : (0 : H R).c n = 0 := rfl
@[simp] lemma one_c (n : ℕ) : (1 : H R).c n = if n = 0 then 1 else 0 := rfl
@[simp] lemma add_c (a b : H R) (n : ℕ) : (a + b).c n = a.c n + b.c n := rfl
@[simp] lemma neg_c (a : H R) (n : ℕ) : (-a).c n = -a.c n := rfl
@[simp] lemma sub_c (a b : H R) (n : ℕ) : (a - b).c n = a.c n - b.c n := rfl
lemma mul_c (a b : H R) (n : ℕ) :
    (a * b).c n = ∑ k ∈ range (n + 1), (n.choose k : R) * a.c k * b.c (n - k) := rfl
@[simp] lemma nsmul_c (m : ℕ) (a : H R) (n : ℕ) : (m • a).c n = m • a.c n := rfl
@[simp] lemma zsmul_c (m : ℤ) (a : H R) (n : ℕ) : (m • a).c n = m • a.c n := rfl
@[simp] lemma natCast_c (m : ℕ) (n : ℕ) : (m : H R).c n = if n = 0 then (m : R) else 0 := rfl
@[simp] lemma intCast_c (m : ℤ) (n : ℕ) : (m : H R).c n = if n = 0 then (m : R) else 0 := rfl
lemma hpow_zero (a : H R) : a ^ 0 = 1 := rfl
lemma hpow_succ (a : H R) (n : ℕ) : a ^ (n + 1) = a ^ n * a := rfl

/-- Embedding of `H ℤ` into `ℚ⟦X⟧` (exponential generating function). -/
noncomputable def φ (a : H ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a.c n : ℚ) / (n.factorial : ℚ)

lemma coeff_φ (a : H ℤ) (n : ℕ) : PowerSeries.coeff n (φ a) = (a.c n : ℚ) / n.factorial := by
  simp [φ]

lemma φ_injective : Function.Injective φ := by
  intro a b h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  rw [coeff_φ, coeff_φ] at this
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp at this
  exact_mod_cast this

lemma φ_mul (a b : H ℤ) : φ (a * b) = φ a * φ b := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_φ, mul_c, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [coeff_φ]
  rw [Nat.cast_choose ℚ hk]
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma φ_one : φ 1 = 1 := by
  ext n; rw [coeff_φ, PowerSeries.coeff_one]; by_cases h : n = 0 <;> simp [h]

lemma φ_add (a b : H ℤ) : φ (a + b) = φ a + φ b := by
  ext n; simp [coeff_φ, add_div]

noncomputable instance : CommRing (H ℤ) :=
  Function.Injective.commRing φ φ_injective
    (by ext n; simp [coeff_φ])
    φ_one
    φ_add
    φ_mul
    (by intro a; ext n; simp [coeff_φ, neg_div])
    (by intro a b; ext n; simp [coeff_φ, sub_div])
    (by intro m a; ext n; simp [coeff_φ, mul_div_assoc])
    (by intro m a; ext n; simp [coeff_φ, mul_div_assoc])
    (by intro a m; induction m with
        | zero => exact φ_one
        | succ m ih => rw [hpow_succ, φ_mul, ih, pow_succ])
    (by intro m; ext n; rw [coeff_φ, ← map_natCast (PowerSeries.C (R := ℚ)) m, PowerSeries.coeff_C]
        by_cases h : n = 0 <;> simp [h])
    (by intro m; ext n; rw [coeff_φ, ← map_intCast (PowerSeries.C (R := ℚ)) m, PowerSeries.coeff_C]
        by_cases h : n = 0 <;> simp [h])

/-- derivative = shift -/
def D (a : H R) : H R := ⟨fun n => a.c (n + 1)⟩

lemma D_add (a b : H R) : D (a + b) = D a + D b := rfl

lemma φ_D (a : H ℤ) : φ (D a) = PowerSeries.derivative (R := ℚ) (φ a) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_φ, coeff_φ]
  simp only [D, Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

lemma D_mul_int (a b : H ℤ) : D (a * b) = D a * b + a * D b := by
  apply φ_injective
  rw [φ_D, φ_mul, Derivation.leibniz, φ_add, φ_mul, φ_mul, φ_D, φ_D, smul_eq_mul, smul_eq_mul]
  ring

/-- reduction mod p -/
def ψ (p : ℕ) (a : H ℤ) : H (ZMod p) := ⟨fun n => (a.c n : ZMod p)⟩

section modp
variable (p : ℕ) [Fact p.Prime]

lemma ψ_surj : Function.Surjective (ψ p) := by
  intro b
  refine ⟨⟨fun n => ((b.c n).val : ℤ)⟩, ?_⟩
  ext n; simp [ψ]

lemma ψ_mul (a b : H ℤ) : ψ p (a * b) = ψ p a * ψ p b := by
  ext n; simp [ψ, mul_c]

lemma ψ_add (a b : H ℤ) : ψ p (a + b) = ψ p a + ψ p b := by
  ext n; simp [ψ]

noncomputable instance instCommRingP : CommRing (H (ZMod p)) :=
  Function.Surjective.commRing (ψ p) (ψ_surj p)
    (by ext n; simp [ψ])
    (by ext n; simp only [ψ, one_c]; split_ifs <;> simp)
    (ψ_add p)
    (ψ_mul p)
    (by intro a; ext n; simp [ψ])
    (by intro a b; ext n; simp [ψ])
    (by intro m a; ext n
        show (((m • a.c n : ℤ)) : ZMod p) = m • ((a.c n : ZMod p))
        simp)
    (by intro m a; ext n
        show (((m • a.c n : ℤ)) : ZMod p) = m • ((a.c n : ZMod p))
        simp)
    (by intro a m; induction m with
        | zero => ext n; simp only [ψ, hpow_zero, one_c]; split_ifs <;> simp
        | succ m ih => rw [hpow_succ, hpow_succ, ψ_mul, ih])
    (by intro m; ext n; simp only [ψ, natCast_c]; split_ifs <;> simp)
    (by intro m; ext n; simp only [ψ, intCast_c]; split_ifs <;> simp)

lemma ψ_D (a : H ℤ) : ψ p (D a) = D (ψ p a) := rfl

instance : CharP (H (ZMod p)) p := by
  refine ⟨fun m => ?_⟩
  constructor
  · intro h
    have := congrArg (fun a : H (ZMod p) => a.c 0) h
    simp only [natCast_c, if_pos rfl, zero_c] at this
    exact (ZMod.natCast_eq_zero_iff m p).mp this
  · intro h
    ext n
    simp only [natCast_c, zero_c]
    split_ifs <;> simp [(ZMod.natCast_eq_zero_iff m p).mpr h]

end modp
end H

/-! ## The Riccati identity `g · u = -u'` over ℤ -/
open H

def gH : H ℤ := ⟨g⟩
def uH : H ℤ := ⟨u⟩
def QH : H ℤ := ⟨Qz⟩
/-- `x² = 2 x^[2]` -/
def X2 : H ℤ := ⟨fun n => if n = 2 then 2 else 0⟩

lemma choose_two_mul (n : ℕ) : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ', add_mul, ih,
      Nat.choose_one_right]
    ring

lemma X2_mul_ss (v : H ℤ) (n : ℕ) : (X2 * v).c (n + 2) = ((n : ℤ) + 2) * ((n : ℤ) + 1) * v.c n := by
  rw [mul_c, sum_eq_single 2]
  · simp only [X2, Nat.add_sub_cancel, ite_true]
    have hc : (((n + 2).choose 2 : ℕ) : ℤ) * 2 = ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
      exact_mod_cast choose_two_mul n
    rw [hc]
  · intro k _ hk; simp [X2, hk]
  · intro h; simp at h

lemma X2_mul_zero (v : H ℤ) : (X2 * v).c 0 = 0 := by simp [mul_c, X2]
lemma X2_mul_one (v : H ℤ) : (X2 * v).c 1 = 0 := by simp [mul_c, X2, sum_range_succ]

lemma oneSubX2_c (v : H ℤ) (n : ℕ) : ((1 - X2) * v).c n = v.c n - (X2 * v).c n := by
  rw [sub_mul, one_mul]; rfl

lemma oneSubX2_Q : (1 - X2) * QH = 1 := by
  ext n
  rw [oneSubX2_c]
  rcases n with _ | _ | n
  · rw [X2_mul_zero]; simp [QH, Qz]
  · rw [X2_mul_one]; simp [QH, Qz]
  · rw [X2_mul_ss]
    simp only [QH, Qz, one_c, Nat.add_mod_right, show n + 2 ≠ 0 by omega, if_false]
    split_ifs with h1 h2
    · rw [show n + 1 + 1 = (n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    · exfalso; omega
    · exfalso; omega
    · ring

lemma oneSubX2_DDu : (1 - X2) * D (D uH) = -uH := by
  ext n
  rw [oneSubX2_c]
  rcases n with _ | _ | n
  · rw [X2_mul_zero]; rfl
  · rw [X2_mul_one]; rfl
  · rw [X2_mul_ss]
    show u (n + 2 + 1 + 1) - _ * u (n + 2) = -u (n + 2)
    rw [u_rec (n + 2)]
    push_cast; ring

lemma eq_zero_of_oneSubX2 (v : H ℤ) (h : (1 - X2) * v = 0) : v = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congrArg (fun a : H ℤ => a.c n) h
    simp only [oneSubX2_c, zero_c] at hn
    rcases n with _ | _ | n
    · rw [X2_mul_zero] at hn; simpa using hn
    · rw [X2_mul_one] at hn; simpa using hn
    · rw [X2_mul_ss, ih n (by omega)] at hn; simpa using hn

lemma DDu_eq : D (D uH) = -(QH * uH) := by
  have h : (1 - X2) * (D (D uH) + QH * uH) = 0 := by
    rw [mul_add, oneSubX2_DDu, ← mul_assoc, oneSubX2_Q, one_mul, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_oneSubX2 _ h)

lemma Dg_eq : D gH = gH * gH + QH := by
  ext n; exact riccati n

theorem gu_eq : gH * uH = -D uH := by
  set w := gH * uH + D uH with hw
  have hDw : D w = gH * w := by
    rw [hw, D_add, D_mul_int, Dg_eq, DDu_eq]; ring
  have h0 : w.c 0 = 0 := by
    rw [hw]; show (gH * uH).c 0 + u 1 = 0
    simp [mul_c, gH, uH, g_zero, u_one]
  have hw0 : w = 0 := by
    ext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · exact h0
      · have := congrArg (fun a : H ℤ => a.c n) hDw
        show (D w).c n = 0
        rw [this, mul_c]
        refine sum_eq_zero fun k hk => ?_
        have hk := mem_range.mp hk
        rw [ih (n - k) (by omega)]; simp
  exact eq_neg_of_add_eq_zero_left hw0

/-- **Riccati identity**, coefficientwise over ℤ: `g · u = -u'` in divided-power coordinates. -/
theorem riccati_int (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * g k * u (n - k) = -u (n + 1) :=
  congrArg (fun a : H ℤ => a.c n) gu_eq


/-! ## Part I: reduction mod p -/

section PartI
variable (p : ℕ) [Fact p.Prime]

lemma D_mul_p (a b : H (ZMod p)) : D (a * b) = D a * b + a * D b := by
  obtain ⟨a', rfl⟩ := ψ_surj p a
  obtain ⟨b', rfl⟩ := ψ_surj p b
  rw [← ψ_mul, ← ψ_D, D_mul_int, ψ_add, ψ_mul, ψ_mul, ψ_D, ψ_D]

lemma D_pow_p (a : H (ZMod p)) (n : ℕ) :
    D (a ^ (n + 1)) = ((n + 1 : ℕ) : H (ZMod p)) * a ^ n * D a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, D_mul_p, ih]; push_cast; ring

lemma c0_mul (a b : H (ZMod p)) : (a * b).c 0 = a.c 0 * b.c 0 := by simp [mul_c]

lemma c0_pow (a : H (ZMod p)) (n : ℕ) : (a ^ n).c 0 = (a.c 0) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, c0_mul, ih, pow_succ]

/-- In characteristic `p`, a divided-power series without constant term has vanishing `p`-th power. -/
lemma frob (f : H (ZMod p)) (hf : f.c 0 = 0) : f ^ p = 0 := by
  have hp := (Fact.out : p.Prime)
  ext n
  cases n with
  | zero => rw [c0_pow, hf, zero_pow hp.ne_zero]; rfl
  | succ n =>
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    have h : D (f ^ (q + 1)) = 0 := by
      rw [D_pow_p, ← hq, CharP.cast_eq_zero, zero_mul, zero_mul]
    rw [← hq] at h
    exact congrArg (fun a : H (ZMod p) => a.c n) h

/-- `a` vanishes beyond index `N`. -/
def Supp (a : H (ZMod p)) (N : ℕ) : Prop := ∀ n, N < n → a.c n = 0

variable {p}

lemma supp_mul {a b : H (ZMod p)} {A B : ℕ} (ha : Supp p a A) (hb : Supp p b B) :
    Supp p (a * b) (A + B) := by
  intro n hn
  rw [mul_c]
  refine sum_eq_zero fun k hk => ?_
  have hk := mem_range.mp hk
  by_cases h : A < k
  · rw [ha k h]; ring
  · rw [hb (n - k) (by omega)]; ring

lemma supp_mono {a : H (ZMod p)} {A B : ℕ} (h : Supp p a A) (hAB : A ≤ B) : Supp p a B :=
  fun n hn => h n (by omega)

lemma supp_one : Supp p (1 : H (ZMod p)) 0 := by
  intro n hn; show (if n = 0 then 1 else 0 : ZMod p) = 0; rw [if_neg (by omega)]

lemma supp_pow {a : H (ZMod p)} {A : ℕ} (ha : Supp p a A) (k : ℕ) : Supp p (a ^ k) (k * A) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact supp_one
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact supp_mul ih ha

lemma supp_sum (f : ℕ → H (ZMod p)) (N k : ℕ) (h : ∀ i < k, Supp p (f i) N) :
    Supp p (∑ i ∈ range k, f i) N := by
  induction k with
  | zero => intro n _; rw [sum_range_zero]; rfl
  | succ k ih =>
    intro n hn
    rw [sum_range_succ]
    show (∑ i ∈ range k, f i).c n + (f k).c n = 0
    rw [ih (fun i hi => h i (by omega)) n hn, h k (by omega) n hn, add_zero]

lemma c_mod_eq_zero (i : ℕ) (hi : (4 * (i : ZMod p) ^ 2 - 2 * i - 1) = 0) (j : ℕ) (hj : i < j) :
    (c j : ZMod p) = 0 := by
  induction j, hj using Nat.le_induction with
  | base => rw [c]; push_cast; rw [hi, zero_mul]
  | succ j _ ih => rw [c]; push_cast; rw [ih, mul_zero]

/-- **Part I** (explicit bound). If `i` is a root of `4i² - 2i - 1` mod `p`,
then `B n ≡ 0 (mod p)` for all `n > i p`. -/
theorem partI_bound (i : ℕ) (hi : (4 * (i : ZMod p) ^ 2 - 2 * i - 1) = 0)
    (n : ℕ) (hn : i * p < n) : (B n : ZMod p) = 0 := by
  have hp := (Fact.out : p.Prime)
  set G := ψ p gH
  set U := ψ p uH
  have hGU : G * U = -D U := by
    rw [← ψ_mul, gu_eq]; ext m
    exact Int.cast_neg (uH.c (m + 1))
  have hU0 : U.c 0 = 1 := by simp [U, ψ, uH, u_zero]
  have hUs : Supp p U (2 * i) := by
    intro m hm
    show ((u m : ℤ) : ZMod p) = 0
    simp only [u]
    split_ifs
    · exact c_mod_eq_zero i hi _ (by omega)
    · simp
  have hDUs : Supp p (D U) (2 * i - 1) := fun m hm => hUs (m + 1) (by omega)
  set F := 1 - U with hF
  have hF0 : F.c 0 = 0 := by rw [hF, sub_c, hU0]; simp
  have hFs : Supp p F (2 * i) := by
    intro m hm; rw [hF, sub_c, hUs m hm]; simp; omega
  set V := ∑ k ∈ range p, F ^ k
  have hUV : U * V = 1 := by
    have : U = 1 - F := by rw [hF]; ring
    rw [this, mul_neg_geom_sum, frob p F hF0, sub_zero]
  have hVs : Supp p V ((p - 1) * (2 * i)) :=
    supp_sum _ _ _ fun k hk => supp_mono (supp_pow hFs k) (Nat.mul_le_mul_right _ (by omega))
  have hG : G = -D U * V := by rw [← hGU, mul_assoc, hUV, mul_one]
  have hGs : Supp p G (2 * i - 1 + (p - 1) * (2 * i)) := by
    rw [hG]; intro m hm
    rw [neg_mul]; show -(D U * V).c m = 0
    rw [supp_mul hDUs hVs m hm, neg_zero]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key := hGs (2 * n + 1) (by
    have e1 : q + 1 - 1 = q := rfl
    rw [e1, show q * (2 * i) = 2 * (i * q) by ring]
    rw [show i * (q + 1) = i * q + i by ring] at hn
    omega)
  have : G.c (2 * n + 1) = (B (n + 1) : ZMod (q + 1)) := by
    show ((g (2 * n + 1) : ℤ) : ZMod (q + 1)) = _; rw [g_odd]
  rw [← this, key]

/-- **Part I.** If `4i² - 2i - 1` has a root mod the prime `p` (equivalently `p = 5` or
`p ≡ ±1 mod 5`), then `B n ≡ 0 (mod p)` for all large `n`. -/
theorem partI (h : ∃ i : ZMod p, 4 * i ^ 2 - 2 * i - 1 = 0) :
    ∃ N, ∀ n ≥ N, (B n : ZMod p) = 0 := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i.val * p + 1, fun n hn => partI_bound i.val ?_ n (by omega)⟩
  rw [ZMod.natCast_zmod_val]; exact hi

end PartI

end Choc

#print axioms Choc.riccati_int
#print axioms Choc.partI_bound
#print axioms Choc.partI
