import Leanproofs.A165374.Bridge
import Leanproofs.A165374.Check3
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A165374: `a(n) = 8 a(n-1) - 25 a(n-2) + 38 a(n-3) - 28 a(n-4) + 8 a(n-5)` for `n ≥ 11`

The state vectors `W k` (after the first row and `k` generic rows) satisfy the vector
identity `W (k+6) - 9 W (k+5) + 33 W (k+4) - 63 W (k+3) + 66 W (k+2) - 36 W (k+1) + 8 W k = 0`
for `k ≥ 4` (checked once by the kernel at `k = 4` and propagated by linearity of the
transfer), and `a(n) = total (dpS suf (W (n - 2)))`.  Hence the residual
`r(n) = a(n) - 8 a(n-1) + 25 a(n-2) - 38 a(n-3) + 28 a(n-4) - 8 a(n-5)` is constant for
`n ≥ 11` (as `(x - 1)^3 (x - 2)^3 = (x - 1) (x^5 - 8 x^4 + 25 x^3 - 38 x^2 + 28 x - 8)`),
and `r(11) = 0` is a direct computation.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165374

open Finset

/-! ## Splitting the specs of `n` rows into first row, generic rows and last row -/

lemma spec_first (n k : ℕ) (hn : 2 ≤ n) (hk : k < 5) : spec n k = spec 2 k := by
  unfold spec
  split_ifs <;> first | rfl | omega

lemma spec_mid (n k : ℕ) (h1 : 5 ≤ k) (h2 : k < 5 * (n - 1)) :
    spec n k = (allC, k % 5) := by
  unfold spec
  split_ifs <;> first | rfl | omega

lemma spec_suf (n t : ℕ) (hn : 2 ≤ n) (ht : t < 9) :
    spec n (5 + (5 * (n - 2) + t)) = spec 2 (5 + t) := by
  unfold spec
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

lemma first_eq : first = (List.range 5).map (spec 2) := rfl

lemma suf_eq : suf = (List.range 9).map (fun t => spec 2 (5 + t)) := by decide

lemma rows_eq (n : ℕ) : ∀ (k s : ℕ), 5 ≤ s → s % 5 = 0 → s + 5 * k ≤ 5 * (n - 1) →
    (List.range (5 * k)).map (fun i => spec n (s + i)) = (List.replicate k rowL).flatten := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s h1 h2 h3
    have e : ∀ i < 5, spec n (s + i) = (allC, i) := fun i hi => by
      rw [spec_mid n _ (by omega) (by omega)]
      congr 1
      omega
    rw [show 5 * (k + 1) = 5 + 5 * k by ring, List.range_add, List.map_append, List.map_map,
      List.replicate_succ, List.flatten_cons]
    congr 1
    · rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl]
      simp only [List.map_cons, List.map_nil]
      rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
      rfl
    · rw [← ih (s + 5) (by omega) (by omega) (by omega)]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1
      omega

lemma specs_split (n : ℕ) (hn : 2 ≤ n) :
    specs n = first ++ (List.replicate (n - 2) rowL).flatten ++ suf := by
  unfold specs
  rw [show 5 * n + 4 = 5 + (5 * (n - 2) + 9) by omega, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, List.append_assoc, first_eq, suf_eq]
  congr 1
  · apply List.map_congr_left
    intro k hk
    exact spec_first n k hn (by simpa using hk)
  · congr 1
    · rw [← rows_eq n (n - 2) 5 le_rfl rfl (by omega)]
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
    adv (allC, 4) (adv (allC, 3) (adv (allC, 2) (adv (allC, 1) (adv (allC, 0) v)))) := rfl

lemma W0e : W 0 = W0l := hW0

lemma W1e : W 1 = W1l := by
  rw [W_succ 0, W0e, row_eq, hR0_0, hR0_1, hR0_2, hR0_3, hR0_4]

lemma W2e : W 2 = W2l := by
  rw [W_succ 1, W1e, row_eq, hR1_0, hR1_1, hR1_2, hR1_3, hR1_4]

lemma W3e : W 3 = W3l := by
  rw [W_succ 2, W2e, row_eq, hR2_0, hR2_1, hR2_2, hR2_3, hR2_4]

lemma W4e : W 4 = W4l := by
  rw [W_succ 3, W3e, row_eq, hR3_0, hR3_1, hR3_2, hR3_3, hR3_4]

lemma W5e : W 5 = W5l := by
  rw [W_succ 4, W4e, row_eq, hR4_0, hR4_1, hR4_2, hR4_3, hR4_4]

lemma W6e : W 6 = W6l := by
  rw [W_succ 5, W5e, row_eq, hR5_0, hR5_1, hR5_2, hR5_3, hR5_4]

lemma W7e : W 7 = W7l := by
  rw [W_succ 6, W6e, row_eq, hR6_0, hR6_1, hR6_2, hR6_3, hR6_4]

lemma W8e : W 8 = W8l := by
  rw [W_succ 7, W7e, row_eq, hR7_0, hR7_1, hR7_2, hR7_3, hR7_4]

lemma W9e : W 9 = W9l := by
  rw [W_succ 8, W8e, row_eq, hR8_0, hR8_1, hR8_2, hR8_3, hR8_4]

lemma W10e : W 10 = W10l := by
  rw [W_succ 9, W9e, row_eq, hR9_0, hR9_1, hR9_2, hR9_3, hR9_4]

/-! ## The linear recurrence of the state vectors -/

lemma rec7_wsum : ∀ (v1 v2 v3 v4 v5 v6 v7 : Vec), rec7 v1 v2 v3 v4 v5 v6 v7 = true →
    ∀ F : St → ℤ, wsum v1 F - 9 * wsum v2 F + 33 * wsum v3 F - 63 * wsum v4 F +
      66 * wsum v5 F - 36 * wsum v6 F + 8 * wsum v7 F = 0 := by
  intro v1
  induction v1 with
  | nil =>
    intro v2 v3 v4 v5 v6 v7 h F
    rcases v2 with _ | ⟨_, _⟩ <;> rcases v3 with _ | ⟨_, _⟩ <;> rcases v4 with _ | ⟨_, _⟩ <;>
      rcases v5 with _ | ⟨_, _⟩ <;> rcases v6 with _ | ⟨_, _⟩ <;> rcases v7 with _ | ⟨_, _⟩ <;>
      simp_all [rec7, wsum]
  | cons e1 v1 ih =>
    intro v2 v3 v4 v5 v6 v7 h F
    rcases v2 with _ | ⟨e2, v2⟩
    · simp [rec7] at h
    rcases v3 with _ | ⟨e3, v3⟩
    · simp [rec7] at h
    rcases v4 with _ | ⟨e4, v4⟩
    · simp [rec7] at h
    rcases v5 with _ | ⟨e5, v5⟩
    · simp [rec7] at h
    rcases v6 with _ | ⟨e6, v6⟩
    · simp [rec7] at h
    rcases v7 with _ | ⟨e7, v7⟩
    · simp [rec7] at h
    simp only [rec7, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, h45⟩, h56⟩, h67⟩, hc⟩, hrest⟩ := h
    have := ih v2 v3 v4 v5 v6 v7 hrest F
    simp only [wsum_cons]
    rw [← h67, ← h56, ← h45, ← h34, ← h23, ← h12]
    linear_combination this + F e1.st * hc

lemma W_rec (j : ℕ) (F : St → ℤ) :
    wsum (W (j + 10)) F - 9 * wsum (W (j + 9)) F + 33 * wsum (W (j + 8)) F -
      63 * wsum (W (j + 7)) F + 66 * wsum (W (j + 6)) F - 36 * wsum (W (j + 5)) F +
      8 * wsum (W (j + 4)) F = 0 := by
  induction j generalizing F with
  | zero =>
    have := rec7_wsum _ _ _ _ _ _ _ hRec F
    rw [W10e, W9e, W8e, W7e, W6e, W5e, W4e]
    exact this
  | succ j ih =>
    have e : ∀ m, wsum (W (m + 1)) F = wsum (W m) (pull rowL F) := fun m => by
      rw [W_succ m, wsum_dpS]
    have h := ih (pull rowL F)
    rw [show j + 1 + 10 = j + 10 + 1 by omega, show j + 1 + 9 = j + 9 + 1 by omega,
      show j + 1 + 8 = j + 8 + 1 by omega, show j + 1 + 7 = j + 7 + 1 by omega,
      show j + 1 + 6 = j + 6 + 1 by omega, show j + 1 + 5 = j + 5 + 1 by omega,
      show j + 1 + 4 = j + 4 + 1 by omega, e, e, e, e, e, e, e]
    exact h

lemma count_rec6 (n : ℕ) (hn : 12 ≤ n) :
    (count n : ℤ) - 9 * count (n - 1) + 33 * count (n - 2) - 63 * count (n - 3) +
      66 * count (n - 4) - 36 * count (n - 5) + 8 * count (n - 6) = 0 := by
  rw [count_eq_W n (by omega), count_eq_W (n - 1) (by omega), count_eq_W (n - 2) (by omega),
    count_eq_W (n - 3) (by omega), count_eq_W (n - 4) (by omega), count_eq_W (n - 5) (by omega),
    count_eq_W (n - 6) (by omega)]
  simp only [total_eq_wsum, wsum_dpS]
  have := W_rec (n - 12) (pull suf (fun _ => 1))
  rw [show n - 12 + 10 = n - 2 by omega, show n - 12 + 9 = n - 1 - 2 by omega,
    show n - 12 + 8 = n - 2 - 2 by omega, show n - 12 + 7 = n - 3 - 2 by omega,
    show n - 12 + 6 = n - 4 - 2 by omega, show n - 12 + 5 = n - 5 - 2 by omega,
    show n - 12 + 4 = n - 6 - 2 by omega] at this
  exact this

/-! ## The residual -/

/-- The residual of the recurrence. -/
def res (n : ℕ) : ℤ :=
  (count n : ℤ) - 8 * count (n - 1) + 25 * count (n - 2) - 38 * count (n - 3) +
    28 * count (n - 4) - 8 * count (n - 5)

lemma res_succ (n : ℕ) (hn : 12 ≤ n) : res n = res (n - 1) := by
  have h := count_rec6 n hn
  unfold res
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega, show n - 1 - 4 = n - 5 by omega,
    show n - 1 - 5 = n - 6 by omega]
  linarith

lemma count_val (k : ℕ) (h : 2 ≤ k) (v : Vec) (hv : W (k - 2) = v) :
    count k = total (dpS suf v) := by
  rw [count_eq_W k h, hv]

lemma res_11 : res 11 = 0 := by
  unfold res
  norm_num only
  rw [count_val 11 (by norm_num) _ W9e, count_val 10 (by norm_num) _ W8e,
    count_val 9 (by norm_num) _ W7e, count_val 8 (by norm_num) _ W6e,
    count_val 7 (by norm_num) _ W5e, count_val 6 (by norm_num) _ W4e,
    hV9, hV8, hV7, hV6, hV5, hV4]
  norm_num

lemma res_zero (n : ℕ) (hn : 11 ≤ n) : res n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact res_11
  | succ m hm ih =>
    rw [res_succ (m + 1) (by omega), show m + 1 - 1 = m by omega]
    exact ih

/-! ## Main theorems -/

/-- **OEIS A165374**: `a(2) = 105`. -/
theorem a_two : a 2 = 105 := by
  rw [a_eq_count le_rfl, count_val 2 le_rfl _ W0e, hV0]

/-- **OEIS A165374**: `a(3) = 1622`. -/
theorem a_three : a 3 = 1622 := by
  rw [a_eq_count (by norm_num), count_val 3 (by norm_num) _ W1e, hV1]

/-- **OEIS A165374: `a(n) = 8 a(n-1) - 25 a(n-2) + 38 a(n-3) - 28 a(n-4) + 8 a(n-5)`
for `n ≥ 11`.** -/
theorem A165374_rec (n : ℕ) (hn : 11 ≤ n) :
    (a n : ℤ) = 8 * a (n - 1) - 25 * a (n - 2) + 38 * a (n - 3) - 28 * a (n - 4) +
      8 * a (n - 5) := by
  have h := res_zero n hn
  unfold res at h
  rw [a_eq_count (by omega), a_eq_count (by omega), a_eq_count (by omega),
    a_eq_count (by omega), a_eq_count (by omega), a_eq_count (by omega)]
  linarith

/-- The same recurrence, subtraction-free over `ℕ`. -/
theorem A165374_rec_nat (n : ℕ) (hn : 11 ≤ n) :
    a n + 25 * a (n - 2) + 28 * a (n - 4) = 8 * a (n - 1) + 38 * a (n - 3) + 8 * a (n - 5) := by
  have h := A165374_rec n hn
  zify
  linarith

end A165374

#print axioms A165374.A165374_rec
#print axioms A165374.A165374_rec_nat
#print axioms A165374.a_two
#print axioms A165374.a_three
#print axioms A165374.a_eq_count
#print axioms A165374.alpha_succ
