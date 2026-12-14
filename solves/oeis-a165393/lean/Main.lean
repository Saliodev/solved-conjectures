import Leanproofs.A165393.Bridge
import Leanproofs.A165393.Check3
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A165393: `a(n) = 62 n - 130` for `n ≥ 11`

The state vectors `W k` (after the three first columns and `k` further full columns) satisfy
`W (k+3) = 3 W (k+2) - 3 W (k+1) + W k` for `k ≥ 9` (checked once by the kernel on `k = 9`
and propagated by linearity of the transfer), and `a(n) = total (dpS suf (W (n - 4)))`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165393

open Finset

/-! ## Splitting the specs of width `n` into prefix, middle columns and suffix -/

lemma spec_pre (n k : ℕ) (hn : 4 ≤ n) (hk : k < 9) : spec n k = spec 4 k := by
  unfold spec
  have h3 : k / 3 ≤ 2 := by omega
  have hi : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize k % 3 = i at *
  generalize k / 3 = j at *
  simp only
  split_ifs <;> first | rfl | omega

lemma spec_mid (n k : ℕ) (h1 : 9 ≤ k) (h2 : k < 3 * (n - 1)) :
    spec n k = (allC, decide (k % 3 ≠ 0)) := by
  unfold spec
  have hi : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hj1 : 3 ≤ k / 3 := by omega
  have hj2 : k / 3 + 2 ≤ n := by omega
  generalize k % 3 = i at *
  generalize k / 3 = j at *
  simp only
  split_ifs <;> first | rfl | omega

lemma spec_suf (n t : ℕ) (hn : 4 ≤ n) (ht : t < 12) :
    spec n (3 * (n - 1) + t) = spec 4 (9 + t) := by
  unfold spec
  have e1 : (3 * (n - 1) + t) % 3 = t % 3 := by omega
  have e2 : (9 + t) % 3 = t % 3 := by omega
  have e3 : (3 * (n - 1) + t) / 3 = n - 1 + t / 3 := by omega
  have e4 : (9 + t) / 3 = 3 + t / 3 := by omega
  rw [e1, e2, e3, e4]
  have hi : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hj : t / 3 < 4 := by omega
  generalize t % 3 = i at *
  generalize t / 3 = j at *
  simp only
  split_ifs <;> first | rfl | omega

lemma map_range'_col (n s k : ℕ) (hs : s % 3 = 0) (h1 : 9 ≤ s) (h2 : s + 3 * k ≤ 3 * (n - 1)) :
    (List.range' s (3 * k)).map (spec n) = (List.replicate k col).flatten := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k by ring, ← List.range'_append, List.map_append]
    simp only [Nat.one_mul]
    rw [ih (s + 3) (by omega) (by omega) (by omega), List.replicate_succ, List.flatten_cons]
    congr 1
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, col]
    rw [spec_mid n s (by omega) (by omega), spec_mid n (s + 1) (by omega) (by omega),
      spec_mid n (s + 1 + 1) (by omega) (by omega)]
    simp only [hs]
    congr 2 <;> simp <;> omega

lemma specs_split (n : ℕ) (hn : 4 ≤ n) :
    specs n = pre ++ (List.replicate (n - 4) col).flatten ++ suf := by
  unfold specs pre suf
  rw [show 3 * (n + 3) = 9 + (3 * (n - 4) + 12) by omega, List.range_eq_range',
    ← List.range'_append, ← List.range'_append, List.map_append, List.map_append,
    List.append_assoc]
  simp only [Nat.one_mul, Nat.zero_add]
  congr 1
  · rw [← List.range_eq_range']
    apply List.map_congr_left
    intro k hk
    exact spec_pre n k hn (by simpa using hk)
  · congr 1
    · exact map_range'_col n 9 (n - 4) (by norm_num) le_rfl (by omega)
    · rw [show 9 + 3 * (n - 4) = 3 * (n - 1) by omega]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range']
        simp only [List.length_map, List.length_range'] at h1
        rw [show 3 * (n - 1) + 1 * i = 3 * (n - 1) + i by ring,
          show 9 + 1 * i = 9 + i by ring]
        exact spec_suf n i hn h1

lemma count_eq_W (n : ℕ) (hn : 4 ≤ n) : count n = total (dpS suf (W (n - 4))) := by
  unfold count W
  rw [specs_split n hn, dpS_append, dpS_append, dpS_rep]

/-! ## The linear recurrence of the state vectors -/

lemma W_succ (k : ℕ) : W (k + 1) = dpS col (W k) := by
  unfold W; rw [Function.iterate_succ_apply']

lemma W0e : W 0 = W0l := hW0

lemma col_eq (v : Vec) : dpS col v = adv (allC, true) (adv (allC, true) (adv (allC, false) v)) :=
  rfl

lemma W1e : W 1 = W1l := by
  rw [W_succ 0, W0e, col_eq, hMa0, hMb0, hMc0]

lemma W2e : W 2 = W2l := by
  rw [W_succ 1, W1e, col_eq, hMa1, hMb1, hMc1]

lemma W3e : W 3 = W3l := by
  rw [W_succ 2, W2e, col_eq, hMa2, hMb2, hMc2]

lemma W4e : W 4 = W4l := by
  rw [W_succ 3, W3e, col_eq, hMa3, hMb3, hMc3]

lemma W5e : W 5 = W5l := by
  rw [W_succ 4, W4e, col_eq, hMa4, hMb4, hMc4]

lemma W6e : W 6 = W6l := by
  rw [W_succ 5, W5e, col_eq, hMa5, hMb5, hMc5]

lemma W7e : W 7 = W7l := by
  rw [W_succ 6, W6e, col_eq, hMa6, hMb6, hMc6]

lemma W8e : W 8 = W8l := by
  rw [W_succ 7, W7e, col_eq, hMa7, hMb7, hMc7]

lemma W9e : W 9 = W9l := by
  rw [W_succ 8, W8e, col_eq, hMa8, hMb8, hMc8]

lemma W10e : W 10 = W10l := by
  rw [W_succ 9, W9e, col_eq, hMa9, hMb9, hMc9]

lemma W11e : W 11 = W11l := by
  rw [W_succ 10, W10e, col_eq, hMa10, hMb10, hMc10]

lemma W12e : W 12 = W12l := by
  rw [W_succ 11, W11e, col_eq, hMa11, hMb11, hMc11]

lemma suf_eq : suf = sufA ++ sufB ++ sufC ++ sufD := by decide +kernel

lemma hV7 : total (dpS suf W7l) = 552 := by
  rw [suf_eq, dpS_append, dpS_append, dpS_append, hSa7, hSb7, hSc7, hSd7]

lemma hV8 : total (dpS suf W8l) = 614 := by
  rw [suf_eq, dpS_append, dpS_append, dpS_append, hSa8, hSb8, hSc8, hSd8]

lemma hV9 : total (dpS suf W9l) = 676 := by
  rw [suf_eq, dpS_append, dpS_append, dpS_append, hSa9, hSb9, hSc9, hSd9]

lemma hV10 : total (dpS suf W10l) = 738 := by
  rw [suf_eq, dpS_append, dpS_append, dpS_append, hSa10, hSb10, hSc10, hSd10]

lemma hV11 : total (dpS suf W11l) = 800 := by
  rw [suf_eq, dpS_append, dpS_append, dpS_append, hSa11, hSb11, hSc11, hSd11]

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
    wsum (W (j + 12)) F = 3 * wsum (W (j + 11)) F - 3 * wsum (W (j + 10)) F +
      wsum (W (j + 9)) F := by
  induction j generalizing F with
  | zero =>
    have := recOK_wsum _ _ _ _ hRec F
    rw [W12e, W11e, W10e, W9e]
    linarith
  | succ j ih =>
    have e : ∀ m, wsum (W (m + 1)) F = wsum (W m) (pull col F) := fun m => by
      rw [W_succ m, wsum_dpS]
    have h1 := e (j + 12)
    have h2 := e (j + 11)
    have h3 := e (j + 10)
    have h4 := e (j + 9)
    have h := ih (pull col F)
    rw [show j + 12 + 1 = j + 1 + 12 by omega] at h1
    rw [show j + 11 + 1 = j + 1 + 11 by omega] at h2
    rw [show j + 10 + 1 = j + 1 + 10 by omega] at h3
    rw [show j + 9 + 1 = j + 1 + 9 by omega] at h4
    rw [h1, h2, h3, h4]
    exact h

lemma base_vals (k : ℕ) (h1 : 7 ≤ k) (h2 : k ≤ 11) :
    (total (dpS suf (W k)) : ℤ) = 62 * ((k : ℤ) + 4) - 130 := by
  interval_cases k
  · rw [W7e, hV7]; norm_num
  · rw [W8e, hV8]; norm_num
  · rw [W9e, hV9]; norm_num
  · rw [W10e, hV10]; norm_num
  · rw [W11e, hV11]; norm_num

lemma count_rec (n : ℕ) (hn : 16 ≤ n) :
    (count n : ℤ) = 3 * count (n - 1) - 3 * count (n - 2) + count (n - 3) := by
  rw [count_eq_W n (by omega), count_eq_W (n - 1) (by omega), count_eq_W (n - 2) (by omega),
    count_eq_W (n - 3) (by omega)]
  simp only [total_eq_wsum, wsum_dpS]
  have := W_rec (n - 16) (pull suf (fun _ => 1))
  rw [show n - 16 + 12 = n - 4 by omega, show n - 16 + 11 = n - 1 - 4 by omega,
    show n - 16 + 10 = n - 2 - 4 by omega, show n - 16 + 9 = n - 3 - 4 by omega] at this
  exact this

theorem count_formula (n : ℕ) (hn : 11 ≤ n) : (count n : ℤ) = 62 * n - 130 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 16
    · rw [count_eq_W n (by omega), base_vals (n - 4) (by omega) (by omega)]
      push_cast [show 4 ≤ n by omega]
      ring
    · rw [count_rec n (by omega), ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        ih (n - 3) (by omega) (by omega)]
      push_cast [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      ring

/-- **OEIS A165393: `a(n) = 62 n - 130` for `n ≥ 11`.** -/
theorem A165393_formula (n : ℕ) (hn : 11 ≤ n) : a n = 62 * n - 130 := by
  rw [a_eq_count (by omega)]
  have := count_formula n hn
  omega

/-- Hence the empirical recurrence `a(n) = 2 a(n-1) - a(n-2)` for `n ≥ 13`. -/
theorem A165393_rec (n : ℕ) (hn : 13 ≤ n) :
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) := by
  rw [A165393_formula n (by omega), A165393_formula (n - 1) (by omega),
    A165393_formula (n - 2) (by omega)]
  push_cast [show 62 * n ≥ 130 by omega, show 62 * (n - 1) ≥ 130 by omega,
    show 62 * (n - 2) ≥ 130 by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
  ring

end A165393

#print axioms A165393.A165393_formula
#print axioms A165393.A165393_rec
#print axioms A165393.alpha_succ
#print axioms A165393.a_eq_count
