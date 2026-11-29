/-
  Finch's Conjecture 23 (arXiv:2610.34300v1, §7):
  for k ≡ 2, 3 (mod 4) with N_A(k) = 4, z(k) - μ_A(k) = 6.

  We prove: FALSE for k = 2 (`finch23_false_k2`), TRUE for every k ≥ 3
  (`finch23`, and the literal statement under N_A(k) = 4: `finch23_conjecture`).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases

/-! ## The sequence (recurrence (A)), 1-indexed; index 0 is a dummy (= 0). -/

/-- `x k n`: x_1 = … = x_{k-1} = 0, x_k = 1, x_n = x_{n-1} + x_{n-k}^2 (n ≥ k+1), in ZMod 3.
The branch `k = 0` is a harmless guard needed for termination (k = 0 is never used). -/
def x (k : ℕ) : ℕ → ZMod 3
  | n =>
    if h1 : n < k then 0
    else if h2 : n = k then 1
    else if h3 : k = 0 then 0
    else x k (n - 1) + x k (n - k) ^ 2
termination_by n => n
decreasing_by all_goals omega

theorem x_lt {k n : ℕ} (h : n < k) : x k n = 0 := by
  unfold x; simp [h]

theorem x_self (k : ℕ) : x k k = 1 := by
  unfold x; simp

theorem x_rec {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    x k n = x k (n - 1) + x k (n - k) ^ 2 := by
  rw [x]
  simp [show ¬ n < k by omega, show n ≠ k by omega, show k ≠ 0 by omega]

/-- G = ⌈(k-1)/4⌉ (see `G_eq_ceil`). -/
def G (k : ℕ) : ℕ := (k + 2) / 4

theorem G_eq_ceil (k : ℕ) : (G k : ℤ) = ⌈((k : ℚ) - 1) / 4⌉ := by
  have h1 : 4 * G k ≤ k + 2 := by unfold G; omega
  have h2 : k + 3 ≤ 4 * G k + 4 := by unfold G; omega
  have h1' : (4 * G k : ℚ) ≤ k + 2 := by exact_mod_cast h1
  have h2' : (k + 3 : ℚ) ≤ 4 * G k + 4 := by exact_mod_cast h2
  symm; rw [Int.ceil_eq_iff]; push_cast
  constructor <;> linarith

/-! ## Faithful definitions (Defs 15, 21, 22 and N_A(k) = 4) -/

/-- Def. 15: a run of zeros spaced exactly 4 apart, with `g` gaps, starting at `r ≥ k+1`. -/
abbrev IsRun (k r g : ℕ) : Prop :=
  k + 1 ≤ r ∧ 1 ≤ g ∧ (∀ i, i ≤ g → x k (r + 4 * i) = 0) ∧
  ∀ n, r < n → n < r + 4 * g → (∀ i, n ≠ r + 4 * i) → x k n ≠ 0

/-- Some run with `g` gaps ends at `z`. -/
abbrev RunEndsAt (k g z : ℕ) : Prop := ∃ r, IsRun k r g ∧ r + 4 * g = z

/-- Def. 21: `z` is the capture point (least end of a run with `G k` gaps). -/
abbrev IsCapture (k z : ℕ) : Prop :=
  RunEndsAt k (G k) z ∧ ∀ z', z' < z → ¬ RunEndsAt k (G k) z'

/-- Def. 22: `μ` is the pre-period (least `μ` with `x (n+4) = x n` for all `n > μ`). -/
abbrev IsPreperiod (k μ : ℕ) : Prop :=
  (∀ n, μ < n → x k (n + 4) = x k n) ∧
    ∀ μ', μ' < μ → ¬ (∀ n, μ' < n → x k (n + 4) = x k n)

/-- `x` is eventually periodic with period `p`. -/
def EventuallyPeriodic (k p : ℕ) : Prop := ∃ μ, ∀ n, μ < n → x k (n + p) = x k n

/-- `N_A(k) = 4`: the least eventual period of `x` is exactly 4. -/
def NA_eq_four (k : ℕ) : Prop :=
  EventuallyPeriodic k 4 ∧ ∀ p, 0 < p → p < 4 → ¬ EventuallyPeriodic k p

theorem IsCapture.unique {k z z' : ℕ} (h : IsCapture k z) (h' : IsCapture k z') : z = z' := by
  rcases Nat.lt_trichotomy z z' with hl | he | hg
  · exact absurd h.1 (h'.2 z hl)
  · exact he
  · exact absurd h'.1 (h.2 z' hg)

theorem IsPreperiod.unique {k μ μ' : ℕ} (h : IsPreperiod k μ) (h' : IsPreperiod k μ') :
    μ = μ' := by
  rcases Nat.lt_trichotomy μ μ' with hl | he | hg
  · exact absurd h.1 (h'.2 μ hl)
  · exact he
  · exact absurd h'.1 (h.2 μ' hg)

/-! ## Finite facts in ZMod 3 -/

theorem sq_zero_iff' : ∀ c : ZMod 3, c ^ 2 = 0 ↔ c = 0 := by decide
theorem sq_of_ne : ∀ c : ZMod 3, c ≠ 0 → c ^ 2 = 1 := by decide
theorem sq_eq_of_iff : ∀ a c : ZMod 3, (a = 0 ↔ c = 0) → a ^ 2 = c ^ 2 := by decide
theorem fA : ∀ c : ZMod 3, c ^ 2 ≠ 0 → c ^ 2 = 1 := by decide
theorem fB : ∀ a c : ZMod 3, 0 = a + c ^ 2 → a ≠ 0 → a = 2 := by decide
theorem finite_window : ∀ a b c d : ZMod 3, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
    ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
    (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) ∧ (a = 0 → b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) := by
  set_option synthInstance.maxSize 2048 in
  set_option synthInstance.maxHeartbeats 400000 in
  decide

theorem xs (k n a c : ℕ) (hk : 1 ≤ k) (hn : k + 1 ≤ n) (ha : a + 1 = n) (hc : c + k = n) :
    x k n = x k a + x k c ^ 2 := by
  rw [x_rec hk hn, show n - 1 = a by omega, show n - k = c by omega]

/-! ## The general case (G ≥ 2, i.e. k ≥ 6): Steps 0–3 of the proof -/

theorem core (k s g : ℕ) (hk : 6 ≤ k) (hkg : k + 2 = 4 * g ∨ k + 1 = 4 * g)
    (hrun : IsRun k s g) (hmin : ∀ z', z' < s + 4 * g → ¬ RunEndsAt k g z') :
    IsPreperiod k (s + 4 * g - 6) := by
  obtain ⟨hs, hg1, hzero, hnz⟩ := hrun
  have hk1 : 1 ≤ k := by omega
  have hg : 2 ≤ g := by omega
  have R : ∀ n a c, k + 1 ≤ n → a + 1 = n → c + k = n → x k n = x k a + x k c ^ 2 :=
    fun n a c hn ha hc => xs k n a c hk1 hn ha hc
  have Z : ∀ i, i ≤ g → ∀ m, m = s + 4 * i → x k m = 0 := by
    intro i hi m hm; subst hm; exact hzero i hi
  have NZ : ∀ n, s < n → n < s + 4 * g → n % 4 ≠ s % 4 → x k n ≠ 0 := by
    intro n h1 h2 h3; apply hnz n h1 h2; intro i hi; omega
  have zs : x k s = 0 := Z 0 (by omega) _ (by omega)
  have z0 : x k (s + 4 * g) = 0 := Z g le_rfl _ rfl
  have z4 : x k (s + 4 * g - 4) = 0 := Z (g - 1) (by omega) _ (by omega)
  have z8 : x k (s + 4 * g - 8) = 0 := Z (g - 2) (by omega) _ (by omega)
  -- the run starts late: s ≥ 2k - 1
  have hs2 : 2 * k ≤ s + 1 := by
    by_contra hlt
    have e := R (s + 1) s (s + 1 - k) (by omega) (by omega) (by omega)
    rw [zs, x_lt (show s + 1 - k < k by omega)] at e
    exact NZ (s + 1) (by omega) (by omega) (by omega) (by rw [e]; decide)
  have after : ∀ t u, k ≤ t → u = t + 1 → x k t = 0 → x k u ≠ 0 → x k u = 1 := by
    intro t u ht hu h0 hne
    have e := R u t (u - k) (by omega) (by omega) (by omega)
    rw [h0, zero_add] at e
    rw [e] at hne ⊢
    exact fA _ hne
  have before : ∀ t u, k ≤ t → u = t + 1 → x k u = 0 → x k t ≠ 0 → x k t = 2 := by
    intro t u ht hu h0 hne
    have e := R u t (u - k) (by omega) (by omega) (by omega)
    rw [h0] at e
    exact fB _ _ e hne
  have v1 : x k (s + 4 * g - 1) = 2 :=
    before _ (s + 4 * g) (by omega) (by omega) z0 (NZ _ (by omega) (by omega) (by omega))
  have v3 : x k (s + 4 * g - 3) = 1 :=
    after (s + 4 * g - 4) _ (by omega) (by omega) z4 (NZ _ (by omega) (by omega) (by omega))
  have v5 : x k (s + 4 * g - 5) = 2 :=
    before _ (s + 4 * g - 4) (by omega) (by omega) z4 (NZ _ (by omega) (by omega) (by omega))
  have v7 : x k (s + 4 * g - 7) = 1 :=
    after (s + 4 * g - 8) _ (by omega) (by omega) z8 (NZ _ (by omega) (by omega) (by omega))
  -- a zero at s-4 (with nonzeros at s-3, s-2, s-1) would give an earlier run ending at z-4
  have shift : x k (s - 4) = 0 → x k (s - 3) ≠ 0 → x k (s - 2) ≠ 0 → x k (s - 1) ≠ 0 →
      False := by
    intro h4 h3 h2 h1
    apply hmin (s + 4 * g - 4) (by omega)
    refine ⟨s - 4, ⟨by omega, hg1, ?_, ?_⟩, by omega⟩
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using h4
      · exact Z (i - 1) (by omega) _ (by omega)
    · intro n h1' h2' h3'
      by_cases hn : n < s
      · have : n = s - 3 ∨ n = s - 2 ∨ n = s - 1 := by omega
        rcases this with rfl | rfl | rfl <;> assumption
      · have hns : n ≠ s := fun h => h3' 1 (by omega)
        apply hnz n (by omega) (by omega)
        intro i hi; exact h3' (i + 1) (by omega)
  -- key lemma: minimality forces β_{G-1} ≠ β_{G-2}; also b_{s-1} = b_{s-2} = 1
  have key : x k (s + 4 * g - 2) ≠ x k (s + 4 * g - 6) ∧ x k (s - 1) ≠ 0 ∧
      x k (s - 2) ≠ 0 := by
    rcases hkg with h2 | h3
    · -- k ≡ 2 (mod 4), k = 4G - 2
      have e2 := R (s + 4 * g - 2) (s + 4 * g - 3) s (by omega) (by omega) (by omega)
      have e3 := R (s + 4 * g - 3) (s + 4 * g - 4) (s - 1) (by omega) (by omega) (by omega)
      have e4 := R (s + 4 * g - 4) (s + 4 * g - 5) (s - 2) (by omega) (by omega) (by omega)
      have e5 := R (s + 4 * g - 5) (s + 4 * g - 6) (s - 3) (by omega) (by omega) (by omega)
      have e6 := R (s + 4 * g - 6) (s + 4 * g - 7) (s - 4) (by omega) (by omega) (by omega)
      rw [v3, zs] at e2
      rw [v3, z4] at e3
      rw [z4, v5] at e4
      rw [v5] at e5
      rw [v7] at e6
      have hs1 : x k (s - 1) ≠ 0 := by
        intro h; rw [h] at e3; exact absurd e3 (by decide)
      have hs2' : x k (s - 2) ≠ 0 := by
        intro h; rw [h] at e4; exact absurd e4 (by decide)
      have hs4 : x k (s - 4) ≠ 0 := by
        intro h
        rw [h] at e6
        apply shift h _ hs2' hs1
        intro h3; rw [h3, e6] at e5; exact absurd e5 (by decide)
      rw [sq_of_ne _ hs4] at e6
      refine ⟨?_, hs1, hs2'⟩
      rw [e2, e6]; decide
    · -- k ≡ 3 (mod 4), k = 4G - 1
      have e1 := R (s + 4 * g - 1) (s + 4 * g - 2) s (by omega) (by omega) (by omega)
      have e2 := R (s + 4 * g - 2) (s + 4 * g - 3) (s - 1) (by omega) (by omega) (by omega)
      have e3 := R (s + 4 * g - 3) (s + 4 * g - 4) (s - 2) (by omega) (by omega) (by omega)
      have e4 := R (s + 4 * g - 4) (s + 4 * g - 5) (s - 3) (by omega) (by omega) (by omega)
      have e5 := R (s + 4 * g - 5) (s + 4 * g - 6) (s - 4) (by omega) (by omega) (by omega)
      rw [v1, zs] at e1
      have w2 : x k (s + 4 * g - 2) = 2 := by linear_combination -e1
      rw [w2, v3] at e2
      rw [v3, z4] at e3
      rw [z4, v5] at e4
      rw [v5] at e5
      have hs1 : x k (s - 1) ≠ 0 := by
        intro h; rw [h] at e2; exact absurd e2 (by decide)
      have hs2' : x k (s - 2) ≠ 0 := by
        intro h; rw [h] at e3; exact absurd e3 (by decide)
      have hs3 : x k (s - 3) ≠ 0 := by
        intro h; rw [h] at e4; exact absurd e4 (by decide)
      have h6 : x k (s + 4 * g - 6) ≠ 2 := by
        intro h
        rw [h] at e5
        apply shift _ hs3 hs2' hs1
        have : x k (s - 4) ^ 2 = 0 := by linear_combination -e5
        exact (sq_zero_iff' _).1 this
      refine ⟨?_, hs1, hs2'⟩
      rw [w2]; intro h; exact h6 h.symm
  obtain ⟨hne, hs1, hs2'⟩ := key
  have pat : ∀ m, s ≤ m → m ≤ s + 4 * g → (x k m = 0 ↔ m % 4 = s % 4) := by
    intro m h1 h2
    constructor
    · intro h0
      by_contra hm
      exact NZ m (by omega) (by omega) hm h0
    · intro hm; exact Z ((m - s) / 4) (by omega) _ (by omega)
  -- Step 3: from z - 5 on, x is 4-periodic
  have P : ∀ n, s + 4 * g - 5 ≤ n → x k (n + 4) = x k n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    rcases (show n = s + 4 * g - 5 ∨ n = s + 4 * g - 4 ∨ s + 4 * g - 3 ≤ n by omega)
      with h | h | h
    · subst h; rw [show s + 4 * g - 5 + 4 = s + 4 * g - 1 by omega, v1, v5]
    · subst h; rw [show s + 4 * g - 4 + 4 = s + 4 * g by omega, z0, z4]
    · have e1 := R (n + 4) (n + 3) (n + 4 - k) (by omega) (by omega) (by omega)
      have e2 := R n (n - 1) (n - k) (by omega) (by omega) (by omega)
      have i1 := ih (n - 1) (by omega) (by omega)
      rw [show n - 1 + 4 = n + 3 by omega] at i1
      have hb : x k (n + 4 - k) ^ 2 = x k (n - k) ^ 2 := by
        by_cases hm : n - k + 4 ≤ s + 4 * g
        · by_cases hm2 : s ≤ n - k
          · apply sq_eq_of_iff
            rw [pat (n + 4 - k) (by omega) (by omega), pat (n - k) hm2 (by omega)]
            constructor <;> intro <;> omega
          · have : n - k = s - 1 ∨ n - k = s - 2 := by omega
            rcases this with h' | h'
            · rw [h', show n + 4 - k = s + 3 by omega, sq_of_ne _ hs1,
                sq_of_ne _ (NZ (s + 3) (by omega) (by omega) (by omega))]
            · rw [h', show n + 4 - k = s + 2 by omega, sq_of_ne _ hs2',
                sq_of_ne _ (NZ (s + 2) (by omega) (by omega) (by omega))]
        · have := ih (n - k) (by omega) (by omega)
          rw [show n - k + 4 = n + 4 - k by omega] at this
          rw [this]
      rw [e1, e2, i1, hb]
  refine ⟨fun n hn => P n (by omega), ?_⟩
  intro μ' hμ' hper
  have := hper (s + 4 * g - 6) (by omega)
  rw [show s + 4 * g - 6 + 4 = s + 4 * g - 2 by omega] at this
  exact hne this

/-! ## k = 3 (G = 1): explicit computation (no `native_decide`) -/

theorem x3_vals : x 3 1 = 0 ∧ x 3 2 = 0 ∧ x 3 3 = 1 ∧ x 3 4 = 1 ∧ x 3 5 = 1 ∧ x 3 6 = 2 ∧
    x 3 7 = 0 ∧ x 3 8 = 1 ∧ x 3 9 = 2 ∧ x 3 10 = 2 ∧ x 3 11 = 0 ∧ x 3 12 = 1 := by
  have h1 : x 3 1 = 0 := x_lt (by norm_num)
  have h2 : x 3 2 = 0 := x_lt (by norm_num)
  have h3 : x 3 3 = 1 := x_self 3
  have h4 : x 3 4 = 1 := by rw [xs 3 4 3 1 (by norm_num) (by norm_num) rfl rfl, h3, h1]; decide
  have h5 : x 3 5 = 1 := by rw [xs 3 5 4 2 (by norm_num) (by norm_num) rfl rfl, h4, h2]; decide
  have h6 : x 3 6 = 2 := by rw [xs 3 6 5 3 (by norm_num) (by norm_num) rfl rfl, h5, h3]; decide
  have h7 : x 3 7 = 0 := by rw [xs 3 7 6 4 (by norm_num) (by norm_num) rfl rfl, h6, h4]; decide
  have h8 : x 3 8 = 1 := by rw [xs 3 8 7 5 (by norm_num) (by norm_num) rfl rfl, h7, h5]; decide
  have h9 : x 3 9 = 2 := by rw [xs 3 9 8 6 (by norm_num) (by norm_num) rfl rfl, h8, h6]; decide
  have h10 : x 3 10 = 2 := by
    rw [xs 3 10 9 7 (by norm_num) (by norm_num) rfl rfl, h9, h7]; decide
  have h11 : x 3 11 = 0 := by
    rw [xs 3 11 10 8 (by norm_num) (by norm_num) rfl rfl, h10, h8]; decide
  have h12 : x 3 12 = 1 := by
    rw [xs 3 12 11 9 (by norm_num) (by norm_num) rfl rfl, h11, h9]; decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem per3 : ∀ n, 6 ≤ n → x 3 (n + 4) = x 3 n := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, -, h10, h11, h12⟩ := x3_vals
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n by omega) with rfl | rfl | rfl | h
  · show x 3 10 = x 3 6; rw [h10, h6]
  · show x 3 11 = x 3 7; rw [h11, h7]
  · show x 3 12 = x 3 8; rw [h12, h8]
  · have e1 := xs 3 (n + 4) (n + 3) (n + 1) (by norm_num) (by omega) rfl rfl
    have e2 := xs 3 n (n - 1) (n - 3) (by norm_num) (by omega) (by omega) (by omega)
    have i1 := ih (n - 1) (by omega) (by omega)
    have i3 := ih (n - 3) (by omega) (by omega)
    rw [show n - 1 + 4 = n + 3 by omega] at i1
    rw [show n - 3 + 4 = n + 1 by omega] at i3
    rw [e1, e2, i1, i3]

theorem capture3 : IsCapture 3 11 := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := x3_vals
  show RunEndsAt 3 1 11 ∧ ∀ z', z' < 11 → ¬ RunEndsAt 3 1 z'
  refine ⟨⟨7, ⟨by norm_num, le_refl _, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h7
    · exact h11
  · intro n hn1 hn2 _
    rcases (show n = 8 ∨ n = 9 ∨ n = 10 by omega) with rfl | rfl | rfl
    · rw [h8]; decide
    · rw [h9]; decide
    · rw [h10]; decide
  · rintro z' hz' ⟨r, ⟨hr, -, hzero, -⟩, hrz⟩
    have h0 : x 3 r = 0 := by simpa using hzero 0 (Nat.zero_le _)
    rcases (show r = 4 ∨ r = 5 ∨ r = 6 by omega) with rfl | rfl | rfl
    · rw [h4] at h0; exact absurd h0 (by decide)
    · rw [h5] at h0; exact absurd h0 (by decide)
    · rw [h6] at h0; exact absurd h0 (by decide)

theorem preperiod3 : IsPreperiod 3 5 := by
  obtain ⟨-, -, -, -, h5, -, -, -, h9, -, -, -⟩ := x3_vals
  refine ⟨fun n hn => per3 n (by omega), ?_⟩
  intro μ' hμ' hper
  have h : x 3 9 = x 3 5 := hper 5 (by omega)
  rw [h9, h5] at h; exact absurd h (by decide)

/-! ## k = 2: the counterexample -/

theorem x2_vals : x 2 1 = 0 ∧ x 2 2 = 1 ∧ x 2 3 = 1 ∧ x 2 4 = 2 ∧ x 2 5 = 0 ∧ x 2 6 = 1 ∧
    x 2 7 = 1 ∧ x 2 8 = 2 ∧ x 2 9 = 0 := by
  have h1 : x 2 1 = 0 := x_lt (by norm_num)
  have h2 : x 2 2 = 1 := x_self 2
  have h3 : x 2 3 = 1 := by rw [xs 2 3 2 1 (by norm_num) (by norm_num) rfl rfl, h2, h1]; decide
  have h4 : x 2 4 = 2 := by rw [xs 2 4 3 2 (by norm_num) (by norm_num) rfl rfl, h3, h2]; decide
  have h5 : x 2 5 = 0 := by rw [xs 2 5 4 3 (by norm_num) (by norm_num) rfl rfl, h4, h3]; decide
  have h6 : x 2 6 = 1 := by rw [xs 2 6 5 4 (by norm_num) (by norm_num) rfl rfl, h5, h4]; decide
  have h7 : x 2 7 = 1 := by rw [xs 2 7 6 5 (by norm_num) (by norm_num) rfl rfl, h6, h5]; decide
  have h8 : x 2 8 = 2 := by rw [xs 2 8 7 6 (by norm_num) (by norm_num) rfl rfl, h7, h6]; decide
  have h9 : x 2 9 = 0 := by rw [xs 2 9 8 7 (by norm_num) (by norm_num) rfl rfl, h8, h7]; decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem per2 : ∀ n, 1 ≤ n → x 2 (n + 4) = x 2 n := by
  obtain ⟨h1, h2, -, -, h5, h6, -, -, -⟩ := x2_vals
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · show x 2 5 = x 2 1; rw [h5, h1]
  · show x 2 6 = x 2 2; rw [h6, h2]
  · have e1 := xs 2 (n + 4) (n + 3) (n + 2) (by norm_num) (by omega) rfl rfl
    have e2 := xs 2 n (n - 1) (n - 2) (by norm_num) (by omega) (by omega) (by omega)
    have i1 := ih (n - 1) (by omega) (by omega)
    have i2 := ih (n - 2) (by omega) (by omega)
    rw [show n - 1 + 4 = n + 3 by omega] at i1
    rw [show n - 2 + 4 = n + 2 by omega] at i2
    rw [e1, e2, i1, i2]

/-- The 4-cycle (0, 1, 1, 2) of k = 2, by residue of the index mod 4. -/
def f2 (r : ℕ) : ZMod 3 := if r = 1 then 0 else if r = 0 then 2 else 1

theorem form2 : ∀ n, 1 ≤ n → x 2 n = f2 (n % 4) := by
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -⟩ := x2_vals
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide
  · rw [show n = n - 4 + 4 by omega, per2 (n - 4) (by omega), ih (n - 4) (by omega) (by omega)]
    congr 1; omega

theorem NA2 : NA_eq_four 2 := by
  refine ⟨⟨0, fun n hn => per2 n (by omega)⟩, ?_⟩
  rintro p hp hp4 ⟨μ, hper⟩
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl
  · have h := hper (4 * μ + 7) (by omega)
    rw [form2 (4 * μ + 7 + 1) (by omega), form2 (4 * μ + 7) (by omega),
      show (4 * μ + 7 + 1) % 4 = 0 by omega, show (4 * μ + 7) % 4 = 3 by omega] at h
    exact absurd h (by decide)
  · have h := hper (4 * μ + 5) (by omega)
    rw [form2 (4 * μ + 5 + 2) (by omega), form2 (4 * μ + 5) (by omega),
      show (4 * μ + 5 + 2) % 4 = 3 by omega, show (4 * μ + 5) % 4 = 1 by omega] at h
    exact absurd h (by decide)
  · have h := hper (4 * μ + 5) (by omega)
    rw [form2 (4 * μ + 5 + 3) (by omega), form2 (4 * μ + 5) (by omega),
      show (4 * μ + 5 + 3) % 4 = 0 by omega, show (4 * μ + 5) % 4 = 1 by omega] at h
    exact absurd h (by decide)

theorem capture2 : IsCapture 2 9 := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9⟩ := x2_vals
  show RunEndsAt 2 1 9 ∧ ∀ z', z' < 9 → ¬ RunEndsAt 2 1 z'
  refine ⟨⟨5, ⟨by norm_num, le_refl _, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h5
    · exact h9
  · intro n hn1 hn2 _
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 by omega) with rfl | rfl | rfl
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h8]; decide
  · rintro z' hz' ⟨r, ⟨hr, -, hzero, -⟩, hrz⟩
    have h0 : x 2 r = 0 := by simpa using hzero 0 (Nat.zero_le _)
    rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
    · rw [h3] at h0; exact absurd h0 (by decide)
    · rw [h4] at h0; exact absurd h0 (by decide)

theorem preperiod2 : IsPreperiod 2 0 :=
  ⟨fun n hn => per2 n (by omega), fun μ' h => absurd h (Nat.not_lt_zero _)⟩

/-- **Part (a).** Conjecture 23 fails for k = 2: N_A(2) = 4, the capture point is 9,
the pre-period is 0, and 9 ≠ 0 + 6. -/
theorem finch23_false_k2 :
    NA_eq_four 2 ∧ IsCapture 2 9 ∧ IsPreperiod 2 0 ∧
      ¬ (∀ z μ, IsCapture 2 z → IsPreperiod 2 μ → z = μ + 6) :=
  ⟨NA2, capture2, preperiod2, fun h => absurd (h 9 0 capture2 preperiod2) (by norm_num)⟩

/-! ## N_A(k) = 4 implies that a capture point exists ("only if" of Prop. 13) -/

theorem capture_exists (k : ℕ) (hk : 2 ≤ k) (hNA : NA_eq_four k) : ∃ z, IsCapture k z := by
  obtain ⟨⟨μ0, hper⟩, hnp⟩ := hNA
  have hk1 : 1 ≤ k := by omega
  have shift4 : ∀ a, μ0 < a → ∀ i, x k (a + 4 * i) = x k a := by
    intro a ha i
    induction i with
    | zero => simp
    | succ i ih => rw [show a + 4 * (i + 1) = (a + 4 * i) + 4 by ring, hper _ (by omega), ih]
  have win : ∀ m, μ0 < m →
      (x k m = 0 ∨ x k (m + 1) = 0 ∨ x k (m + 2) = 0 ∨ x k (m + 3) = 0) ∧
      (x k m = 0 → x k (m + 1) ≠ 0 ∧ x k (m + 2) ≠ 0 ∧ x k (m + 3) ≠ 0) := by
    intro m hm
    have e1 := xs k (m + k) (m + k - 1) m hk1 (by omega) (by omega) (by omega)
    have e2 := xs k (m + k + 1) (m + k) (m + 1) hk1 (by omega) (by omega) (by omega)
    have e3 := xs k (m + k + 2) (m + k + 1) (m + 2) hk1 (by omega) (by omega) (by omega)
    have e4 := xs k (m + k + 3) (m + k + 2) (m + 3) hk1 (by omega) (by omega) (by omega)
    have ep := hper (m + k - 1) (by omega)
    rw [show m + k - 1 + 4 = m + k + 3 by omega] at ep
    have hsum : x k m ^ 2 + x k (m + 1) ^ 2 + x k (m + 2) ^ 2 + x k (m + 3) ^ 2 = 0 := by
      linear_combination ep - e1 - e2 - e3 - e4
    have hnz : ¬ (x k m = 0 ∧ x k (m + 1) = 0 ∧ x k (m + 2) = 0 ∧ x k (m + 3) = 0) := by
      rintro ⟨h0, h1, h2, h3⟩
      have hall : ∀ j, m ≤ j → x k j = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
        intro hj
        rcases (show j = m ∨ j = m + 1 ∨ j = m + 2 ∨ j = m + 3 ∨ m + 4 ≤ j by omega)
          with h | h | h | h | h
        · rw [h]; exact h0
        · rw [h]; exact h1
        · rw [h]; exact h2
        · rw [h]; exact h3
        · rw [show j = (j - 4) + 4 by omega, hper (j - 4) (by omega)]
          exact ih _ (by omega) (by omega)
      apply hnp 1 (by norm_num) (by norm_num)
      exact ⟨m, fun n hn => by rw [hall (n + 1) (by omega), hall n (by omega)]⟩
    exact finite_window _ _ _ _ hsum hnz
  obtain ⟨hw1, -⟩ := win (μ0 + k + 1) (by omega)
  have : ∃ m0, μ0 + k + 1 ≤ m0 ∧ x k m0 = 0 := by
    rcases hw1 with h | h | h | h
    exacts [⟨_, le_refl _, h⟩, ⟨_, by omega, h⟩, ⟨_, by omega, h⟩, ⟨_, by omega, h⟩]
  obtain ⟨m0, hm0, hz0⟩ := this
  obtain ⟨-, hw2⟩ := win m0 (by omega)
  obtain ⟨n1, n2, n3⟩ := hw2 hz0
  have hG : 1 ≤ G k := by unfold G; omega
  have hrun : RunEndsAt k (G k) (m0 + 4 * G k) := by
    refine ⟨m0, ⟨by omega, hG, ?_, ?_⟩, rfl⟩
    · intro i _; rw [shift4 m0 (by omega) i]; exact hz0
    · intro n h1 h2 h3
      have hr : n = (m0 + (n - m0) % 4) + 4 * ((n - m0) / 4) := by omega
      rw [hr, shift4 (m0 + (n - m0) % 4) (by omega) ((n - m0) / 4)]
      have : (n - m0) % 4 = 1 ∨ (n - m0) % 4 = 2 ∨ (n - m0) % 4 = 3 := by
        have := h3 ((n - m0) / 4); omega
      rcases this with h | h | h <;> rw [h] <;> assumption
  classical
  exact ⟨Nat.find ⟨_, hrun⟩, Nat.find_spec ⟨_, hrun⟩, fun z' hz' => Nat.find_min ⟨_, hrun⟩ hz'⟩

/-! ## Part (b): the main theorems for k ≥ 3 -/

/-- For k ≥ 3, k ≡ 2, 3 (mod 4): if z is the capture point, then z - 6 is the pre-period. -/
theorem preperiod_of_capture (k : ℕ) (hk : 3 ≤ k) (hmod : k % 4 = 2 ∨ k % 4 = 3) (z : ℕ)
    (hz : IsCapture k z) : IsPreperiod k (z - 6) := by
  by_cases h3 : k = 3
  · subst h3
    rw [hz.unique capture3]; exact preperiod3
  · obtain ⟨⟨s, hrun, hsz⟩, hmin⟩ := hz
    have hkg : k + 2 = 4 * G k ∨ k + 1 = 4 * G k := by unfold G; omega
    rw [← hsz]
    exact core k s (G k) (by omega) hkg hrun (by rw [hsz]; exact hmin)

/-- **Part (b), main theorem.** -/
theorem finch23 (k : ℕ) (hk : 3 ≤ k) (hmod : k % 4 = 2 ∨ k % 4 = 3) (z μ : ℕ)
    (hz : IsCapture k z) (hμ : IsPreperiod k μ) : z = μ + 6 := by
  have h := hμ.unique (preperiod_of_capture k hk hmod z hz)
  obtain ⟨⟨r, hrun, hrz⟩, -⟩ := hz
  have h1 := hrun.1
  have h2 := hrun.2.1
  omega

/-- **Part (b), literal form of Conjecture 23** for k ≥ 3, under the paper's hypothesis
N_A(k) = 4: the capture point and pre-period exist (and are unique, by `IsCapture.unique`,
`IsPreperiod.unique`), and z - μ = 6. -/
theorem finch23_conjecture (k : ℕ) (hk : 3 ≤ k) (hmod : k % 4 = 2 ∨ k % 4 = 3)
    (hNA : NA_eq_four k) : ∃ z μ, IsCapture k z ∧ IsPreperiod k μ ∧ z - μ = 6 := by
  obtain ⟨z, hz⟩ := capture_exists k (by omega) hNA
  have hp := preperiod_of_capture k hk hmod z hz
  have := finch23 k hk hmod z (z - 6) hz hp
  exact ⟨z, z - 6, hz, hp, by omega⟩

#print axioms finch23
#print axioms finch23_conjecture
#print axioms finch23_false_k2
#print axioms G_eq_ceil
