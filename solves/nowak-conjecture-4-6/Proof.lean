import Mathlib

/-!
# Nowak's Conjecture 4.6 (matrix part), arXiv:1908.04966

`G k = ZMod (3^k) × ZMod (3^(k+1))`, `T (x,y) = (2x - y, 3x - y)`.
Every additive endomorphism `R` of `G k` (k ≥ 1) with `R∘R - R + id = 0`
is conjugate to `T` by an additive automorphism.
-/

namespace Nowak

abbrev G (k : ℕ) := ZMod (3 ^ k) × ZMod (3 ^ (k + 1))

instance (k : ℕ) : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by norm_num)⟩

/-- `x ↦ 3x` from `ZMod (3^k)` to `ZMod (3^(k+1))` (well defined since `3·3^k = 0`). -/
def L (k : ℕ) : ZMod (3 ^ k) →+ ZMod (3 ^ (k + 1)) :=
  ZMod.lift (3 ^ k) ⟨zmultiplesHom (ZMod (3 ^ (k + 1))) 3, by
    have h : ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := ZMod.natCast_self _
    rw [zmultiplesHom_apply, zsmul_eq_mul]
    push_cast [pow_succ] at h ⊢
    exact h⟩

lemma L_coe (k : ℕ) (i : ℤ) : L k (i : ZMod (3 ^ k)) = ((3 * i : ℤ) : ZMod (3 ^ (k + 1))) := by
  rw [L, ZMod.lift_coe]
  simp [zmultiplesHom_apply, zsmul_eq_mul, mul_comm]

/-- `L` is "3 times the natural lift" (well-definedness of the statement's `3x`). -/
lemma L_apply (k : ℕ) (x : ZMod (3 ^ k)) : L k x = 3 * (x.val : ZMod (3 ^ (k + 1))) := by
  have h : x = ((x.val : ℤ) : ZMod (3 ^ k)) := by simp
  rw [h, L_coe]
  push_cast
  simp

/-- The model map `T (x,y) = (2x - y, 3x - y)`. -/
def T (k : ℕ) : G k →+ G k :=
  AddMonoidHom.prod
    (2 • AddMonoidHom.fst _ _ -
      (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))).toAddMonoidHom.comp
        (AddMonoidHom.snd _ _))
    ((L k).comp (AddMonoidHom.fst _ _) - AddMonoidHom.snd _ _)

lemma T_apply (k : ℕ) (x : ZMod (3 ^ k)) (y : ZMod (3 ^ (k + 1))) :
    T k (x, y) = (2 * x - (ZMod.cast y : ZMod (3 ^ k)),
      3 * (x.val : ZMod (3 ^ (k + 1))) - y) := by
  simp [T, L_apply, two_mul]

lemma T_coe (k : ℕ) (i j : ℤ) :
    T k ((i : ZMod (3 ^ k)), (j : ZMod (3 ^ (k + 1)))) =
      (((2 * i - j : ℤ) : ZMod (3 ^ k)), ((3 * i - j : ℤ) : ZMod (3 ^ (k + 1)))) := by
  simp only [T, AddMonoidHom.prod_apply, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, AddMonoidHom.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_intCast, L_coe]
  push_cast
  simp [two_smul, two_mul]

lemma decomp {k : ℕ} (p : G k) :
    p = p.1.val • ((1, 0) : G k) + p.2.val • ((0, 1) : G k) := by
  ext <;> simp

lemma hom_ext' {k : ℕ} {A : Type*} [AddCommGroup A] (g h : G k →+ A)
    (h1 : g (1, 0) = h (1, 0)) (h2 : g (0, 1) = h (0, 1)) : g = h := by
  refine AddMonoidHom.ext fun p => ?_
  rw [decomp p, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, h1, h2]

/-- lift `i ↦ i • w` to `ZMod n`, given `n • w = 0`. -/
def liftv {k n : ℕ} (w : G k) (hw : (n : ℤ) • w = 0) : ZMod n →+ G k :=
  ZMod.lift n ⟨zmultiplesHom _ w, by simpa [zmultiplesHom_apply] using hw⟩

lemma liftv_coe {k n : ℕ} (w : G k) (hw : (n : ℤ) • w = 0) (i : ℤ) :
    liftv w hw (i : ZMod n) = i • w := by
  rw [liftv, ZMod.lift_coe]; simp [zmultiplesHom_apply]

lemma mod9 : ∀ x y w : ZMod 9, y * (3 * w) + x * x + 1 = x → 3 * (x + 1) = 0 ∧ 3 * y ≠ 0 := by
  decide

section main

variable {k : ℕ} (R : G k →+ G k)

/-- the generator `e = -(f + R f)` with `f = (0,1)`. -/
def eR : G k := -(((0, 1) : G k) + R (0, 1))

variable (hR : ∀ x, R (R x) - R x + x = 0) (hk : 1 ≤ k)
include hR hk

lemma key :
    3 ∣ (R (0, 1)).2.val + 1 ∧ ¬ 3 ∣ (R (0, 1)).1.val := by
  set p := R (1, 0) with hp
  set q := R (0, 1) with hq
  -- 3 ∣ p.2.val
  have h0 : (3 ^ k : ℕ) • ((1, 0) : G k) = 0 := by
    ext <;> simp
  have hp0 : (3 ^ k : ℕ) • p = 0 := by rw [hp, ← map_nsmul, h0, map_zero]
  have hB : 3 ∣ p.2.val := by
    have h2 := congrArg Prod.snd hp0
    simp only [Prod.smul_snd, Prod.snd_zero] at h2
    rw [← ZMod.natCast_zmod_val p.2, nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h2
    have h3 : 3 ^ k * 3 ∣ 3 ^ k * p.2.val := by rw [← pow_succ]; exact h2
    exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h3
  obtain ⟨B', hB'⟩ := hB
  -- the equation at (0,1)
  have hRq : R q = q.1.val • p + q.2.val • q := by
    conv_lhs => rw [decomp q]
    rw [map_add, map_nsmul, map_nsmul]
  have heq := congrArg Prod.snd (hR (0, 1))
  rw [← hq, hRq] at heq
  simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero] at heq
  rw [nsmul_eq_mul, nsmul_eq_mul] at heq
  have hp2 : p.2 = ((p.2.val : ℕ) : ZMod _) := (ZMod.natCast_zmod_val _).symm
  set D := q.2.val with hD
  have hq2 : q.2 = ((D : ℕ) : ZMod _) := (ZMod.natCast_zmod_val _).symm
  rw [hp2, hB'] at heq
  rw [hq2] at heq
  have h9 : 9 ∣ 3 ^ (k + 1) := by
    have := pow_dvd_pow 3 (by omega : 2 ≤ k + 1); simpa using this
  have heq9 := congrArg (ZMod.castHom h9 (ZMod 9)) heq
  simp only [map_add, map_sub, map_mul, map_natCast, map_zero, map_one, Nat.cast_mul,
    Nat.cast_ofNat, map_ofNat] at heq9
  have hm := mod9 (D : ZMod 9) (q.1.val : ZMod 9) (B' : ZMod 9)
    (by rw [sub_add_eq_add_sub, sub_eq_zero] at heq9; exact heq9)
  constructor
  · have := hm.1
    rw [show (3 : ZMod 9) * ((D : ZMod 9) + 1) = ((3 * (D + 1) : ℕ) : ZMod 9) by
      push_cast; ring, ZMod.natCast_eq_zero_iff] at this
    omega
  · rintro ⟨t, ht⟩
    apply hm.2
    rw [ht, show (3 : ZMod 9) * ((3 * t : ℕ) : ZMod 9) = ((9 * t : ℕ) : ZMod 9) by
      push_cast; ring, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_right _ _

lemma eR_tors : ((3 ^ k : ℕ) : ℤ) • eR R = 0 := by
  obtain ⟨t, ht⟩ := (key R hR hk).1
  rw [eR, smul_neg, neg_eq_zero, natCast_zsmul]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_zero]
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
    set D := (R (0, 1)).2.val with hD
    have hq2 : (R (0, 1)).2 = ((D : ℕ) : ZMod _) := (ZMod.natCast_zmod_val _).symm
    have h1 : (1 : ZMod (3 ^ (k + 1))) + (D : ZMod _) = ((3 * t : ℕ) : ZMod _) := by
      rw [← ht]; push_cast; ring
    rw [hq2, h1, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)

omit hR hk in
lemma f_tors : ((3 ^ (k + 1) : ℕ) : ℤ) • ((0, 1) : G k) = 0 := by
  rw [natCast_zsmul]; ext <;> simp

/-- `φ⁻¹ (a,b) = a • e + b • f`. -/
def phiInv : G k →+ G k :=
  (liftv (eR R) (eR_tors R hR hk)).comp (AddMonoidHom.fst _ _) +
  (liftv ((0, 1) : G k) f_tors).comp (AddMonoidHom.snd _ _)

lemma phiInv_coe (i j : ℤ) :
    phiInv R hR hk ((i : ZMod (3 ^ k)), (j : ZMod (3 ^ (k + 1)))) =
      i • eR R + j • ((0, 1) : G k) := by
  simp [phiInv, liftv_coe]

lemma phiInv_surj : Function.Surjective (phiInv R hR hk) := by
  have h01 : ((0, 1) : G k) ∈ Set.range (phiInv R hR hk) :=
    ⟨(((0 : ℤ) : ZMod _), ((1 : ℤ) : ZMod _)), by rw [phiInv_coe]; simp⟩
  have h10 : ((1, 0) : G k) ∈ Set.range (phiInv R hR hk) := by
    have hcop : Nat.Coprime (R (0, 1)).1.val (3 ^ k) :=
      Nat.Coprime.pow_right k (Nat.coprime_comm.mp
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (key R hR hk).2))
    set u := ZMod.unitOfCoprime _ hcop with hu
    have huq : (u : ZMod (3 ^ k)) = (R (0, 1)).1 := by
      rw [hu, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    set α : ℤ := -(((u⁻¹ : (ZMod (3 ^ k))ˣ) : ZMod (3 ^ k)).val : ℤ)
    refine ⟨((α : ZMod _), ((α * ((R (0, 1)).2.val + 1) : ℤ) : ZMod _)), ?_⟩
    rw [phiInv_coe, eR]
    ext
    · simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero, smul_neg]
      simp only [zsmul_eq_mul, α, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, zero_add,
        add_zero, smul_zero, neg_zero, mul_zero]
      rw [← huq, neg_mul, neg_neg, Units.inv_mul]
    · simp only [Prod.snd_add, smul_neg, Prod.snd_neg, Prod.smul_snd, Prod.snd_zero]
      simp only [zsmul_eq_mul, α]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
  intro p
  obtain ⟨a, ha⟩ := h10
  obtain ⟨b, hb⟩ := h01
  exact ⟨p.1.val • a + p.2.val • b, by rw [map_add, map_nsmul, map_nsmul, ha, hb, ← decomp]⟩

lemma phiInv_comm : R.comp (phiInv R hR hk) = (phiInv R hR hk).comp (T k) := by
  have hRR : R (R (0, 1)) = R (0, 1) - (0, 1) :=
    eq_of_sub_eq_zero (by rw [← hR (0, 1)]; abel)
  apply hom_ext'
  · have e1 : ((1, 0) : G k) = (((1 : ℤ) : ZMod _), ((0 : ℤ) : ZMod _)) := by simp
    simp only [AddMonoidHom.comp_apply]
    rw [e1, T_coe, phiInv_coe, phiInv_coe, eR]
    simp only [mul_one, mul_zero, sub_zero, zero_sub, zero_smul, one_smul, zero_add,
      add_zero, map_zsmul, map_neg, map_add, hRR]
    abel
  · have e1 : ((0, 1) : G k) = (((0 : ℤ) : ZMod _), ((1 : ℤ) : ZMod _)) := by simp
    simp only [AddMonoidHom.comp_apply]
    rw [e1, T_coe, phiInv_coe, phiInv_coe, eR]
    simp only [mul_one, mul_zero, sub_zero, zero_sub, zero_smul, one_smul, zero_add,
      add_zero, neg_smul]
    abel

end main

/-- **Main theorem.** -/
theorem nowak_matrix (k : ℕ) (hk : 1 ≤ k) (R : G k →+ G k)
    (hR : R.comp R - R + AddMonoidHom.id _ = 0) :
    ∃ φ : G k ≃+ G k, ∀ x, φ (R x) = T k (φ x) := by
  have hR' : ∀ x, R (R x) - R x + x = 0 := fun x => by
    simpa using DFunLike.congr_fun hR x
  have hbij : Function.Bijective (phiInv R hR' hk) :=
    ⟨Finite.injective_iff_surjective.mpr (phiInv_surj R hR' hk), phiInv_surj R hR' hk⟩
  let ψ := AddEquiv.ofBijective (phiInv R hR' hk) hbij
  refine ⟨ψ.symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := ψ.surjective x
  have h := DFunLike.congr_fun (phiInv_comm R hR' hk) y
  simp only [AddMonoidHom.comp_apply] at h
  rw [ψ.symm_apply_apply]
  apply ψ.injective
  rw [ψ.apply_symm_apply]
  exact h

/-- The quasigroup operation `x * y = R x + y - R y`. -/
def qop {k : ℕ} (R : G k →+ G k) (x y : G k) : G k := R x + y - R y

/-- **Quasigroup corollary.** -/
theorem nowak_quasigroup (k : ℕ) (hk : 1 ≤ k) (R : G k →+ G k)
    (hR : R.comp R - R + AddMonoidHom.id _ = 0) :
    ∃ φ : G k ≃ G k, ∀ x y, φ (qop R x y) = qop (T k) (φ x) (φ y) := by
  obtain ⟨φ, hφ⟩ := nowak_matrix k hk R hR
  exact ⟨φ.toEquiv, fun x y => by simp [qop, hφ]⟩

end Nowak

#print axioms Nowak.nowak_matrix
#print axioms Nowak.nowak_quasigroup
