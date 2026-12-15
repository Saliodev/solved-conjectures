import Leanproofs.A165381.Bridge
import Leanproofs.A165381.Check3
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A165381: `a(n) = 400 n^2 - 2160 n + 3268` for `n ≥ 6`

The state vectors `W k` (after the first row and `k` generic rows) satisfy
`W (k+3) = 3 W (k+2) - 3 W (k+1) + W k` for `k ≥ 6` (checked once by the kernel at `k = 6`
and propagated by linearity of the transfer), and `a(n) = total (dpS suf (W (n - 2)))`.
The base values `a(6..10)` are kernel-checked.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165381

open Finset

/-! ## Splitting the specs of `n` rows into first row, generic rows and last row -/

lemma spec_first (n k : ℕ) (hn : 2 ≤ n) (hk : k < 4) : spec n k = spec 2 k := by
  unfold spec
  split_ifs <;> first | rfl | omega

lemma spec_mid (n k : ℕ) (h1 : 4 ≤ k) (h2 : k < 4 * (n - 1)) :
    spec n k = (allC, k % 4) := by
  unfold spec
  split_ifs <;> first | rfl | omega

lemma spec_suf (n t : ℕ) (hn : 2 ≤ n) (ht : t < 7) :
    spec n (4 + (4 * (n - 2) + t)) = spec 2 (4 + t) := by
  unfold spec
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

lemma first_eq : first = (List.range 4).map (spec 2) := rfl

lemma suf_eq : suf = (List.range 7).map (fun t => spec 2 (4 + t)) := rfl

lemma rows_eq (n : ℕ) : ∀ (k s : ℕ), 4 ≤ s → s % 4 = 0 → s + 4 * k ≤ 4 * (n - 1) →
    (List.range (4 * k)).map (fun i => spec n (s + i)) = (List.replicate k rowL).flatten := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s h1 h2 h3
    have e : ∀ i < 4, spec n (s + i) = (allC, i) := fun i hi => by
      rw [spec_mid n _ (by omega) (by omega)]
      congr 1
      omega
    rw [show 4 * (k + 1) = 4 + 4 * k by ring, List.range_add, List.map_append, List.map_map,
      List.replicate_succ, List.flatten_cons]
    congr 1
    · rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil]
      rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
      rfl
    · rw [← ih (s + 4) (by omega) (by omega) (by omega)]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1
      omega

lemma specs_split (n : ℕ) (hn : 2 ≤ n) :
    specs n = first ++ (List.replicate (n - 2) rowL).flatten ++ suf := by
  unfold specs
  rw [show 4 * n + 3 = 4 + (4 * (n - 2) + 7) by omega, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, List.append_assoc, first_eq, suf_eq]
  congr 1
  · apply List.map_congr_left
    intro k hk
    exact spec_first n k hn (by simpa using hk)
  · congr 1
    · rw [← rows_eq n (n - 2) 4 le_rfl rfl (by omega)]
      rfl
    · apply List.map_congr_left
      intro t ht
      simp only [Function.comp_apply]
      exact spec_suf n t hn (by simpa using ht)

lemma count_eq_W (n : ℕ) (hn : 2 ≤ n) : count n = total (dpS suf (W (n - 2))) := by
  unfold count W
  rw [specs_split n hn, dpS_append, dpS_append, dpS_rep]

/-! ## The state vectors as literal tables -/

lemma W_succ (k : ℕ) : W (k + 1) = dpS rowL (W k) := by
  unfold W; rw [Function.iterate_succ_apply']

lemma row_eq (v : Vec) : dpS rowL v =
    adv (allC, 3) (adv (allC, 2) (adv (allC, 1) (adv (allC, 0) v))) := rfl

lemma W0e : W 0 = W0l := hW0

lemma W1e : W 1 = W1l := by
  rw [W_succ 0, W0e, row_eq, hR0_0, hR0_1, hR0_2, hR0_3]

lemma W2e : W 2 = W2l := by
  rw [W_succ 1, W1e, row_eq, hR1_0, hR1_1, hR1_2, hR1_3]

lemma W3e : W 3 = W3l := by
  rw [W_succ 2, W2e, row_eq, hR2_0, hR2_1, hR2_2, hR2_3]

lemma W4e : W 4 = W4l := by
  rw [W_succ 3, W3e, row_eq, hR3_0, hR3_1, hR3_2, hR3_3]

lemma W5e : W 5 = W5l := by
  rw [W_succ 4, W4e, row_eq, hR4_0, hR4_1, hR4_2, hR4_3]

lemma W6e : W 6 = W6l := by
  rw [W_succ 5, W5e, row_eq, hR5_0, hR5_1, hR5_2, hR5_3]

lemma W7e : W 7 = W7l := by
  rw [W_succ 6, W6e, row_eq, hR6_0, hR6_1, hR6_2, hR6_3]

lemma W8e : W 8 = W8l := by
  rw [W_succ 7, W7e, row_eq, hR7_0, hR7_1, hR7_2, hR7_3]

lemma W9e : W 9 = W9l := by
  rw [W_succ 8, W8e, row_eq, hR8_0, hR8_1, hR8_2, hR8_3]

/-! ## The linear recurrence of the state vectors -/

lemma recOK_wsum : ∀ (v1 v2 v3 v4 : Vec), recOK v1 v2 v3 v4 = true → ∀ F : St → ℤ,
    wsum v1 F - 3 * wsum v2 F + 3 * wsum v3 F - wsum v4 F = 0 := by
  intro v1
  induction v1 with
  | nil =>
    intro v2 v3 v4 h F
    rcases v2 with _ | ⟨_, _⟩ <;> rcases v3 with _ | ⟨_, _⟩ <;> rcases v4 with _ | ⟨_, _⟩ <;>
      simp_all [recOK, wsum]
  | cons e1 v1 ih =>
    intro v2 v3 v4 h F
    rcases v2 with _ | ⟨e2, v2⟩
    · simp [recOK] at h
    rcases v3 with _ | ⟨e3, v3⟩
    · simp [recOK] at h
    rcases v4 with _ | ⟨e4, v4⟩
    · simp [recOK] at h
    simp only [recOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h12, h23⟩, h34⟩, habcd⟩, hrest⟩ := h
    have := ih v2 v3 v4 hrest F
    simp only [wsum_cons]
    rw [← h34, ← h23, ← h12]
    linear_combination this + F e1.st * habcd

lemma W_rec (j : ℕ) (F : St → ℤ) :
    wsum (W (j + 9)) F = 3 * wsum (W (j + 8)) F - 3 * wsum (W (j + 7)) F +
      wsum (W (j + 6)) F := by
  induction j generalizing F with
  | zero =>
    have := recOK_wsum _ _ _ _ hRec F
    rw [W9e, W8e, W7e, W6e]
    linarith
  | succ j ih =>
    have e : ∀ m, wsum (W (m + 1)) F = wsum (W m) (pull rowL F) := fun m => by
      rw [W_succ m, wsum_dpS]
    have h := ih (pull rowL F)
    rw [show j + 1 + 9 = j + 9 + 1 by omega, show j + 1 + 8 = j + 8 + 1 by omega,
      show j + 1 + 7 = j + 7 + 1 by omega, show j + 1 + 6 = j + 6 + 1 by omega, e, e, e, e]
    exact h

lemma count_rec (n : ℕ) (hn : 11 ≤ n) :
    (count n : ℤ) = 3 * count (n - 1) - 3 * count (n - 2) + count (n - 3) := by
  rw [count_eq_W n (by omega), count_eq_W (n - 1) (by omega), count_eq_W (n - 2) (by omega),
    count_eq_W (n - 3) (by omega)]
  simp only [total_eq_wsum, wsum_dpS]
  have := W_rec (n - 11) (pull suf (fun _ => 1))
  rw [show n - 11 + 9 = n - 2 by omega, show n - 11 + 8 = n - 1 - 2 by omega,
    show n - 11 + 7 = n - 2 - 2 by omega, show n - 11 + 6 = n - 3 - 2 by omega] at this
  exact this

lemma base_vals (k : ℕ) (h1 : 4 ≤ k) (h2 : k ≤ 8) :
    (total (dpS suf (W k)) : ℤ) = 400 * ((k : ℤ) + 2) ^ 2 - 2160 * ((k : ℤ) + 2) + 3268 := by
  interval_cases k
  · rw [W4e, hV4]; norm_num
  · rw [W5e, hV5]; norm_num
  · rw [W6e, hV6]; norm_num
  · rw [W7e, hV7]; norm_num
  · rw [W8e, hV8]; norm_num

theorem count_formula (n : ℕ) (hn : 6 ≤ n) : (count n : ℤ) = 400 * n ^ 2 - 2160 * n + 3268 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 11
    · rw [count_eq_W n (by omega), base_vals (n - 2) (by omega) (by omega)]
      push_cast [show 2 ≤ n by omega]
      ring
    · rw [count_rec n (by omega), ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        ih (n - 3) (by omega) (by omega)]
      push_cast [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      ring

/-! ## Main theorems -/

/-- **OEIS A165381**: `a(2) = 37`. -/
theorem a_two : a 2 = 37 := by
  rw [a_eq_count le_rfl, count_eq_W 2 le_rfl, show 2 - 2 = 0 from rfl, W0e, hV0]

/-- **OEIS A165381**: `a(3) = 285`. -/
theorem a_three : a 3 = 285 := by
  rw [a_eq_count (by norm_num), count_eq_W 3 (by norm_num), show 3 - 2 = 1 from rfl, W1e, hV1]

/-- **OEIS A165381: `a(n) = 400 n^2 - 2160 n + 3268` for `n ≥ 6`** (over `ℤ`). -/
theorem A165381_formula (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 400 * (n : ℤ) ^ 2 - 2160 * n + 3268 := by
  rw [a_eq_count (by omega)]
  exact count_formula n hn

/-- The closed form, subtraction-free over `ℕ`. -/
theorem A165381_formula_nat (n : ℕ) (hn : 6 ≤ n) :
    a n + 2160 * n = 400 * n ^ 2 + 3268 := by
  have := A165381_formula n hn
  zify
  linarith

/-- **OEIS A165381: `a(n) = 3 a(n-1) - 3 a(n-2) + a(n-3)` for `n ≥ 9`** (over `ℤ`). -/
theorem A165381_rec (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rw [A165381_formula n (by omega), A165381_formula (n - 1) (by omega),
    A165381_formula (n - 2) (by omega), A165381_formula (n - 3) (by omega)]
  push_cast [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
  ring

/-- The recurrence, subtraction-free over `ℕ`. -/
theorem A165381_rec_nat (n : ℕ) (hn : 9 ≤ n) :
    a n + 3 * a (n - 2) = 3 * a (n - 1) + a (n - 3) := by
  have := A165381_rec n hn
  zify
  linarith

end A165381

#print axioms A165381.A165381_formula
#print axioms A165381.A165381_formula_nat
#print axioms A165381.A165381_rec
#print axioms A165381.A165381_rec_nat
#print axioms A165381.a_two
#print axioms A165381.a_three
#print axioms A165381.a_eq_count
#print axioms A165381.alpha_succ
