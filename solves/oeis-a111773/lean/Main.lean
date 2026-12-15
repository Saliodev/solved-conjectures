import Mathlib

/-!
# OEIS A111773: `a(p) ≡ 1 (mod p)` for odd primes `p`

`a n` is the number of binary operations on an `n`-element set that are idempotent,
commutative and medial.

Proof outline.
1. The map `T op x y = op (x - 1) (y - 1) + 1` on valid tables over `ZMod p` satisfies
   `T^[p] = id`, so `a p ≡ #(fixed points of T) (mod p)`.
2. A fixed point is a translation-invariant valid table. For such a table `*`:
   * if `a * y = a * y'` then `(a * b) * y = (a * b) * y'` (mediality + idempotence);
     combined with translation invariance this gives `c * y = c * y'` for every `c`,
     hence `y = y * y = y * y' = y' * y' = y'`: every `a * _` is injective.
   * with `h x = 0 * x` bijective, `x ⊕ y = h⁻¹ (x * y)` is a commutative monoid operation;
     `ρ x = σ₁⁻¹ (x + 1)` (where `σ₁ x = x ⊕ 1`) is a `⊕`-additive permutation fixing `0`
     with `ρ^[p] = id`, so `ρ = id` (fixed point count mod `p`), whence `⊕ = +`
     and `x * y = h (x + y) = (x + y) / 2`.
3. The midpoint table is valid and translation invariant, so there is exactly one fixed point.
-/

namespace A111773

/-- OEIS A111773: number of idempotent, commutative, medial binary operations on `Fin n`
(counted among all `n^(n^2)` operation tables). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun op : Fin n → Fin n → Fin n =>
    (∀ x, op x x = x) ∧ (∀ x y, op x y = op y x) ∧
    ∀ x y z w, op (op x y) (op z w) = op (op x z) (op y w))).card

/-- The defining property of the tables counted by `a`. -/
def Valid {α : Type*} (op : α → α → α) : Prop :=
  (∀ x, op x x = x) ∧ (∀ x y, op x y = op y x) ∧
    ∀ x y z w, op (op x y) (op z w) = op (op x z) (op y w)

theorem a_eq_natCard (n : ℕ) :
    a n = Nat.card {op : Fin n → Fin n → Fin n // Valid op} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold a Valid
  congr 1
  ext op
  simp

theorem valid_map {α β : Type*} (e : α ≃ β) {op : α → α → α} (h : Valid op) :
    Valid (fun x y => e (op (e.symm x) (e.symm y))) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z w => ?_⟩
  · simp [h1]
  · dsimp only; rw [h2]
  · simp only [Equiv.symm_apply_apply]
    rw [h3]

/-- The count is invariant under relabelling the underlying set. -/
theorem natCard_valid_congr {α β : Type*} (e : α ≃ β) :
    Nat.card {op : α → α → α // Valid op} = Nat.card {op : β → β → β // Valid op} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (e.arrowCongr (e.arrowCongr e)) fun op => ?_)
  constructor
  · intro h
    exact valid_map e h
  · intro h
    have := valid_map e.symm h
    simpa [Equiv.arrowCongr_apply] using this

/-! ## Translation-invariant valid tables on `ZMod p` -/

section Unique

variable {p : ℕ} [hp : Fact p.Prime]

variable {m : (ZMod p) → (ZMod p) → (ZMod p)}
  (hI : ∀ x, m x x = x) (hC : ∀ x y, m x y = m y x)
  (hM : ∀ x y z w, m (m x y) (m z w) = m (m x z) (m y w))
  (hT : ∀ t x y, m (x + t) (y + t) = m x y + t)

include hI hC hM in
/-- Kernels grow: if `a * y = a * y'` then `(a * b) * y = (a * b) * y'`. -/
theorem ker_mono {a b y y' : (ZMod p)} (h : m a y = m a y') : m (m a b) y = m (m a b) y' :=
  calc m (m a b) y = m (m a b) (m y y) := by rw [hI]
    _ = m (m a y) (m b y) := hM _ _ _ _
    _ = m (m a y') (m b y) := by rw [h]
    _ = m (m a b) (m y' y) := (hM _ _ _ _).symm
    _ = m (m a b) (m y y') := by rw [hC y']
    _ = m (m a y) (m b y') := hM _ _ _ _
    _ = m (m a y') (m b y') := by rw [h]
    _ = m (m a b) (m y' y') := (hM _ _ _ _).symm
    _ = m (m a b) y' := by rw [hI]

include hC hT in
theorem exists_ne_zero : ∃ b : (ZMod p), m 0 b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hT 1 (-1) 0
  rw [neg_add_cancel, zero_add, hcon, hC, hcon, zero_add] at h1
  exact one_ne_zero h1.symm

include hI hC hM hT in
/-- Left cancellation for a translation-invariant valid table. -/
theorem cancel {a u v : (ZMod p)} (h : m a u = m a v) : u = v := by
  obtain ⟨b, hb⟩ := exists_ne_zero hC hT
  set s := m 0 b with hs
  -- kernel of `c * _` is contained in kernel of `(c + s) * _`
  have step : ∀ c : (ZMod p), m c u = m c v → m (c + s) u = m (c + s) v := by
    intro c hc
    have e : m c (b + c) = c + s := by
      have := hT c 0 b
      rw [zero_add] at this
      rw [this, add_comm]
    rw [← e]
    exact ker_mono hI hC hM hc
  have iter : ∀ n : ℕ, m (a + (n : (ZMod p)) * s) u = m (a + (n : (ZMod p)) * s) v := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := step _ ih
      rw [add_assoc, ← add_one_mul] at this
      push_cast
      exact this
  have hall : ∀ c : (ZMod p), m c u = m c v := by
    intro c
    have := iter ((c - a) * s⁻¹).val
    rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hb, mul_one,
      add_sub_cancel] at this
  calc u = m u u := (hI u).symm
    _ = m u v := hall u
    _ = m v u := hC _ _
    _ = m v v := hall v
    _ = v := hI v

include hI hC hM hT in
/-- The only translation-invariant valid table is the midpoint. -/
theorem eq_mid (h2 : (2 : (ZMod p)) ≠ 0) (x y : (ZMod p)) : m x y = (x + y) * 2⁻¹ := by
  have can0 : ∀ {u v : (ZMod p)}, m 0 u = m 0 v → u = v := fun h => cancel hI hC hM hT h
  have hHom : ∀ x y, m 0 (m x y) = m (m 0 x) (m 0 y) := by
    intro x y
    have := hM 0 0 x y
    rwa [hI 0] at this
  have hinj : Function.Injective (fun x => m 0 x) := fun u v h => can0 h
  have hsurj : Function.Surjective (fun x => m 0 x) := Finite.surjective_of_injective hinj
  -- `x ⊕ y`
  let o : (ZMod p) → (ZMod p) → (ZMod p) := fun x y => Function.surjInv hsurj (m x y)
  have hO : ∀ x y, m 0 (o x y) = m x y := fun x y => Function.surjInv_eq hsurj (m x y)
  have o_comm : ∀ x y, o x y = o y x := by
    intro x y; apply can0; rw [hO, hO, hC]
  have zero_o : ∀ y, o 0 y = y := by
    intro y; apply can0; rw [hO]
  have o_zero : ∀ x, o x 0 = x := by
    intro x; rw [o_comm, zero_o]
  have o_med : ∀ x y z w, o (o x y) (o z w) = o (o x z) (o y w) := by
    intro x y z w
    apply can0; apply can0
    rw [hO, hO, hHom, hHom, hO, hO, hO, hO, hM]
  have o_assoc : ∀ x y z, o (o x y) z = o x (o y z) := by
    intro x y z
    calc o (o x y) z = o (o x y) (o 0 z) := by rw [zero_o]
      _ = o (o x 0) (o y z) := o_med _ _ _ _
      _ = o x (o y z) := by rw [o_zero]
  have o_cancel : ∀ {x y c : (ZMod p)}, o x c = o y c → x = y := by
    intro x y c h
    have h' : m 0 (o x c) = m 0 (o y c) := by rw [h]
    rw [hO, hO, hC x, hC y] at h'
    exact cancel hI hC hM hT h'
  have o_hom : ∀ x y c, m (o x c) (o y c) = o (m x y) c := by
    intro x y c
    apply can0
    rw [hHom, hO, hO, hO, hM, hI]
  -- `ρ x = σ₁⁻¹ (x + 1)`
  have sinj : Function.Injective (fun x => o x 1) := fun u v h => o_cancel h
  have ssurj : Function.Surjective (fun x => o x 1) := Finite.surjective_of_injective sinj
  let ρ : (ZMod p) → (ZMod p) := fun x => Function.surjInv ssurj (x + 1)
  have hρ : ∀ x, o (ρ x) 1 = x + 1 := fun x => Function.surjInv_eq ssurj (x + 1)
  have ρ_hom : ∀ x y, ρ (m x y) = m (ρ x) (ρ y) := by
    intro x y
    apply o_cancel (c := 1)
    rw [hρ, ← o_hom, hρ, hρ, hT]
  have ρ0 : ρ 0 = 0 := by
    apply o_cancel (c := 1)
    rw [hρ, zero_o, zero_add]
  have ρ_h : ∀ x, ρ (m 0 x) = m 0 (ρ x) := by
    intro x; rw [ρ_hom, ρ0]
  have ρ_add : ∀ x y, ρ (o x y) = o (ρ x) (ρ y) := by
    intro x y
    apply can0
    rw [← ρ_h, hO, hO, ρ_hom]
  have ρ_iter : ∀ n : ℕ, ∀ x, o (ρ^[n] x) (n : (ZMod p)) = x + n := by
    intro n
    induction n with
    | zero => intro x; simp [o_zero]
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Nat.cast_succ, ← hρ, ← o_assoc, ← ρ_add, hρ, ih,
        add_assoc, hρ]
  have ρp : ρ^[p] = id := by
    funext x
    have := ρ_iter p x
    rwa [ZMod.natCast_self, o_zero, add_zero] at this
  -- `ρ = id`, by counting fixed points modulo `p`
  have ρid : ∀ x, ρ x = x := by
    classical
    have hmod := Equiv.Perm.card_fixedPoints_modEq (f := ρ) (p := p) (n := 1)
      (by rw [pow_one]; exact ρp)
    rw [ZMod.card] at hmod
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    have hlt : Fintype.card (Function.fixedPoints ρ) < p := by
      have := Fintype.card_subtype_lt (p := fun y => y ∈ Function.fixedPoints ρ) (x := x) hx
      rw [ZMod.card] at this
      convert this
    have hpos : 0 < Fintype.card (Function.fixedPoints ρ) :=
      Fintype.card_pos_iff.mpr ⟨⟨0, ρ0⟩⟩
    have := hmod
    unfold Nat.ModEq at this
    rw [Nat.mod_self, Nat.mod_eq_of_lt hlt] at this
    omega
  have o_one : ∀ x, o x 1 = x + 1 := by
    intro x; have := hρ x; rwa [ρid] at this
  have o_nat : ∀ n : ℕ, ∀ x, o x (n : (ZMod p)) = x + n := by
    intro n
    induction n with
    | zero => intro x; simp [o_zero]
    | succ n ih =>
      intro x
      rw [Nat.cast_succ, ← o_one, ← o_assoc, ih, o_one, add_assoc, o_one]
  have o_eq : ∀ x y, o x y = x + y := by
    intro x y
    have := o_nat y.val x
    rwa [ZMod.natCast_zmod_val] at this
  set w := (x + y) * 2⁻¹ with hw
  have hxy : x + y = w + w := by
    rw [hw, ← two_mul, mul_comm, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  rw [← hO, o_eq, hxy, ← o_eq, hO, hI]

end Unique

/-! ## The counting argument -/

section Count

variable {p : ℕ} [hp : Fact p.Prime]

/-- Conjugation by the translation `x ↦ x + 1`. -/
def T (op : (ZMod p) → (ZMod p) → (ZMod p)) : (ZMod p) → (ZMod p) → (ZMod p) := fun x y => op (x - 1) (y - 1) + 1

theorem valid_T {op : (ZMod p) → (ZMod p) → (ZMod p)} (h : Valid op) : Valid (T op) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z w => ?_⟩
  · simp [T, h1]
  · simp only [T]; rw [h2]
  · simp only [T, add_sub_cancel_right]
    rw [h3]

/-- `T` restricted to valid tables. -/
def Tv (v : {op : (ZMod p) → (ZMod p) → (ZMod p) // Valid op}) : {op : (ZMod p) → (ZMod p) → (ZMod p) // Valid op} :=
  ⟨T v.1, valid_T v.2⟩

theorem Tv_iter (n : ℕ) (v : {op : (ZMod p) → (ZMod p) → (ZMod p) // Valid op}) (x y : (ZMod p)) :
    (Tv^[n] v).1 x y = v.1 (x - n) (y - n) + n := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [Tv, T]
    rw [ih]
    push_cast
    rw [sub_sub, sub_sub, add_comm (1 : (ZMod p)) (n : (ZMod p)), add_assoc]

theorem Tv_pow : (Tv (p := p))^[p ^ 1] = id := by
  funext v
  apply Subtype.ext
  funext x y
  rw [pow_one, Tv_iter]
  simp

/-- The midpoint table. -/
def mid (x y : (ZMod p)) : (ZMod p) := (x + y) * 2⁻¹

theorem valid_mid (h2 : (2 : (ZMod p)) ≠ 0) : Valid (mid (p := p)) := by
  have h : (2 : (ZMod p)) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z w => ?_⟩
  · simp only [mid]; linear_combination x * h
  · simp only [mid]; ring
  · simp only [mid]; ring

theorem T_mid (h2 : (2 : (ZMod p)) ≠ 0) : T (mid (p := p)) = mid := by
  have h : (2 : (ZMod p)) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  funext x y
  simp only [T, mid]
  linear_combination (-1 : (ZMod p)) * h

theorem card_fixed (h2 : (2 : (ZMod p)) ≠ 0) [Fintype (Function.fixedPoints (Tv (p := p)))] :
    Fintype.card (Function.fixedPoints (Tv (p := p))) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨⟨mid, valid_mid h2⟩, ?_⟩, ?_⟩
  · change Tv _ = _
    simp only [Tv, T_mid h2]
  · rintro ⟨⟨m, hI, hC, hM⟩, hfix⟩
    have hfix' : T m = m := congrArg Subtype.val hfix
    have h1 : ∀ x y, m (x + 1) (y + 1) = m x y + 1 := by
      intro x y
      have := congrFun (congrFun hfix' (x + 1)) (y + 1)
      simp only [T, add_sub_cancel_right] at this
      rw [this]
    have hN : ∀ n : ℕ, ∀ x y, m (x + n) (y + n) = m x y + n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro x y
        rw [Nat.cast_succ, ← add_assoc, ← add_assoc, h1, ih, add_assoc]
    have hT : ∀ t x y, m (x + t) (y + t) = m x y + t := by
      intro t x y
      have := hN t.val x y
      rwa [ZMod.natCast_zmod_val] at this
    apply Subtype.ext; apply Subtype.ext
    funext x y
    exact eq_mid hI hC hM hT h2 x y

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : (ZMod p)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : (ZMod p)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h'
  exact hp2 this

end Count

/-- **OEIS A111773 congruence**: for every odd prime `p`, `a(p) ≡ 1 (mod p)`. -/
theorem A111773 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : a p % p = 1 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2 := two_ne_zero' (p := p) hp2
  rw [a_eq_natCard, natCard_valid_congr (ZMod.finEquiv p).toEquiv, Nat.card_eq_fintype_card]
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := Tv (p := p)) (p := p) (n := 1) Tv_pow
  rw [card_fixed h2] at hmod
  unfold Nat.ModEq at hmod
  rw [hmod]
  exact Nat.mod_eq_of_lt hp.out.one_lt

theorem a_one : a 1 = 1 := by decide

theorem a_two : a 2 = 2 := by decide

end A111773
