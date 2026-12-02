import Mathlib

/-!
# Hardin's recurrences for OEIS A317890, A317891, A317892

`T n k` = number of `n × k` Boolean arrays with entry `(0,0)` false in which every cell
differs from 2, 3 or 4 of its neighbours (up, down, left, right, `(r-1,c+1)`, `(r+1,c-1)`).
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Hardin

/-! ## The honest combinatorial definition -/

/-- The six neighbour offsets `(dr, dc)`. -/
def offsets : List (ℤ × ℤ) := [(-1, 0), (1, 0), (0, -1), (0, 1), (-1, 1), (1, -1)]

/-- Value of the cell `(i, j)` of `A`, if it lies inside the array. -/
def cell {n k : ℕ} (A : Fin n → Fin k → Bool) (i j : ℤ) : Option Bool :=
  if h : 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < k then
    some (A ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩) else none

/-- Number of neighbours of `(r, c)` whose value differs from `A r c`. -/
def diffCount {n k : ℕ} (A : Fin n → Fin k → Bool) (r : Fin n) (c : Fin k) : ℕ :=
  (offsets.filter (fun d => cell A (r + d.1) (c + d.2) = some (!A r c))).length

/-- `T n k`: the number of `n × k` Boolean arrays with `(0,0)` false in which every cell
differs from 2, 3 or 4 of its neighbours. -/
def T (n k : ℕ) : ℕ :=
  (univ.filter (fun A : Fin n → Fin k → Bool =>
    (∀ (h1 : 0 < n) (h2 : 0 < k), A ⟨0, h1⟩ ⟨0, h2⟩ = false) ∧
    ∀ r c, diffCount A r c ∈ ({2, 3, 4} : Finset ℕ))).card

/-! ## Generic transfer-matrix theory for sequences of rows -/

section Generic
variable {α : Type*} [Fintype α] [DecidableEq α]

def prevP {n : ℕ} (p : Option α) (A : Fin n → α) (r : Fin n) : Option α :=
  if h : (r : ℕ) = 0 then p else some (A ⟨r - 1, by omega⟩)

def nextE {n : ℕ} (A : Fin n → α) (r : Fin n) : Option α :=
  if h : (r : ℕ) + 1 < n then some (A ⟨r + 1, h⟩) else none

variable (q : Option α → α → Option α → Bool) (first : α → Bool)

def tailOK : (m : ℕ) → Option α → α → (Fin m → α) → Bool
  | 0, p, c, _ => q p c none
  | m + 1, p, c, t => q p c (some (t 0)) && tailOK m (some c) (t 0) (Fin.tail t)

def cnt (n : ℕ) : ℕ :=
  (univ.filter (fun A : Fin n → α => (∀ h : 0 < n, first (A ⟨0, h⟩) = true) ∧
      ∀ r, q (prevP none A r) (A r) (nextE A r) = true)).card

lemma prevP_zero {m : ℕ} (p : Option α) (A : Fin (m + 1) → α) : prevP p A 0 = p := by
  simp [prevP]

lemma prevP_succ {m : ℕ} (p : Option α) (A : Fin (m + 2) → α) (i : Fin (m + 1)) :
    prevP p A i.succ = prevP (some (A 0)) (Fin.tail A) i := by
  unfold prevP
  rcases i with ⟨i, hi⟩
  by_cases h : i = 0
  · subst h; simp
  · simp [h, Fin.tail]
    congr 1; ext; simp; omega

lemma nextE_zero {m : ℕ} (A : Fin (m + 2) → α) : nextE A 0 = some (Fin.tail A 0) := by
  simp [nextE, Fin.tail]

lemma nextE_succ {m : ℕ} (A : Fin (m + 2) → α) (i : Fin (m + 1)) :
    nextE A i.succ = nextE (Fin.tail A) i := by
  unfold nextE
  rcases i with ⟨i, hi⟩
  simp only [Fin.succ_mk, Fin.tail]
  by_cases h : i + 1 < m + 1
  · rw [dif_pos (by omega), dif_pos h]
  · rw [dif_neg (by omega), dif_neg h]

lemma seqOK : ∀ (m : ℕ) (p : Option α) (A : Fin (m + 1) → α),
    (∀ r, q (prevP p A r) (A r) (nextE A r) = true) ↔
      tailOK q m p (A 0) (Fin.tail A) = true := by
  intro m
  induction m with
  | zero =>
    intro p A
    simp [Fin.forall_fin_one, tailOK, prevP, nextE]
  | succ m ih =>
    intro p A
    rw [Fin.forall_fin_succ]
    simp only [prevP_zero, nextE_zero, prevP_succ, nextE_succ]
    have := ih (some (A 0)) (Fin.tail A)
    simp only [Fin.tail] at this ⊢
    rw [this]
    simp [tailOK, Fin.tail]

def G (m : ℕ) (p : Option α) (c : α) : ℕ :=
  (univ.filter (fun t : Fin m → α => tailOK q m p c t = true)).card

lemma card_cons (m : ℕ) (P : α → (Fin m → α) → Bool) :
    (univ.filter (fun t : Fin (m + 1) → α => P (t 0) (Fin.tail t) = true)).card =
      ∑ x, (univ.filter (fun u : Fin m → α => P x u = true)).card := by
  simp only [card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

lemma G_succ (m : ℕ) (p : Option α) (c : α) :
    G q (m + 1) p c = ∑ x, if q p c (some x) then G q m (some c) x else 0 := by
  unfold G
  rw [show (univ.filter (fun t : Fin (m + 1) → α => tailOK q (m + 1) p c t = true)) =
      univ.filter (fun t : Fin (m + 1) → α =>
        (fun x u => q p c (some x) && tailOK q m (some c) x u) (t 0) (Fin.tail t) = true) from
      by rfl, card_cons m (fun x u => q p c (some x) && tailOK q m (some c) x u)]
  refine sum_congr rfl fun x _ => ?_
  cases q p c (some x) <;> simp

lemma cnt_succ (m : ℕ) : cnt q first (m + 1) = ∑ c, if first c then G q m none c else 0 := by
  unfold cnt G
  rw [show (univ.filter (fun A : Fin (m + 1) → α => (∀ h : 0 < m + 1, first (A ⟨0, h⟩) = true) ∧
      ∀ r, q (prevP none A r) (A r) (nextE A r) = true)) =
      univ.filter (fun A : Fin (m + 1) → α =>
        (fun x u => first x && tailOK q m none x u) (A 0) (Fin.tail A) = true) from ?_,
    card_cons m (fun x u => first x && tailOK q m none x u)]
  · refine sum_congr rfl fun x _ => ?_
    cases first x <;> simp
  · refine filter_congr fun A _ => ?_
    rw [seqOK]
    simp [Fin.zero_eta]

/-- `a(m+2)` as a bilinear expression in the vector `G m (some ·) ·`. -/
lemma cnt_two (m : ℕ) : cnt q first (m + 2) =
    ∑ c, ∑ x, if (first c && q none c (some x)) then G q m (some c) x else 0 := by
  rw [cnt_succ]
  refine sum_congr rfl fun c _ => ?_
  cases first c <;> simp [G_succ]

/-! ### Linear recurrence of the state vectors -/

def stepZ (v : α → α → ℤ) (p c : α) : ℤ := ∑ x, if q (some p) c (some x) then v c x else 0

def Hz (m : ℕ) (p c : α) : ℤ := (G q m (some p) c : ℤ)

lemma Hz_succ (m : ℕ) : Hz q (m + 1) = stepZ q (Hz q m) := by
  funext p c
  simp only [Hz, stepZ, G_succ]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma stepZ_lin (s : Finset ℕ) (d : ℕ → ℤ) (f : ℕ → α → α → ℤ) :
    stepZ q (fun p c => ∑ i ∈ s, d i * f i p c) = fun p c => ∑ i ∈ s, d i * stepZ q (f i) p c := by
  funext p c
  simp only [stepZ, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma vec_rec (Q : ℕ) (d : ℕ → ℤ)
    (hrel : Hz q Q = fun p c => ∑ i ∈ range Q, d i * Hz q i p c) :
    ∀ m, Hz q (m + Q) = fun p c => ∑ i ∈ range Q, d i * Hz q (m + i) p c := by
  intro m
  induction m with
  | zero => simpa using hrel
  | succ m ih =>
    rw [show m + 1 + Q = (m + Q) + 1 by omega, Hz_succ, ih, stepZ_lin]
    funext p c
    refine sum_congr rfl fun i _ => ?_
    rw [show m + 1 + i = (m + i) + 1 by omega, Hz_succ]

def LamZ (v : α → α → ℤ) : ℤ :=
  ∑ c, ∑ x, if (first c && q none c (some x)) then v c x else 0

lemma cnt_two_Z (m : ℕ) : (cnt q first (m + 2) : ℤ) = LamZ q first (Hz q m) := by
  rw [cnt_two]; push_cast
  simp only [LamZ, Hz]
  try (refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_; split_ifs <;> simp)

lemma LamZ_lin (s : Finset ℕ) (d : ℕ → ℤ) (f : ℕ → α → α → ℤ) :
    LamZ q first (fun p c => ∑ i ∈ s, d i * f i p c) = ∑ i ∈ s, d i * LamZ q first (f i) := by
  simp only [LamZ, mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma scalar_rec (Q : ℕ) (d : ℕ → ℤ)
    (hrel : Hz q Q = fun p c => ∑ i ∈ range Q, d i * Hz q i p c) :
    ∀ j, 2 ≤ j → (cnt q first (j + Q) : ℤ) = ∑ i ∈ range Q, d i * (cnt q first (j + i) : ℤ) := by
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  rw [show m + 2 + Q = (m + Q) + 2 by omega, cnt_two_Z, vec_rec q Q d hrel, LamZ_lin]
  refine sum_congr rfl fun i _ => ?_
  rw [show m + 2 + i = (m + i) + 2 by omega, cnt_two_Z]

end Generic

/-! ## Scalar recurrence lemmas -/

lemma rec_zero (s : ℕ → ℤ) (Q : ℕ) (d : ℕ → ℤ) (M N : ℕ) (hMN : M ≤ N)
    (hrec : ∀ m, M ≤ m → s (m + Q) = ∑ i ∈ range Q, d i * s (m + i))
    (hz : ∀ i < Q, s (N + i) = 0) : ∀ m, N ≤ m → s m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m < N + Q
    · have := hz (m - N) (by omega)
      rwa [show N + (m - N) = m by omega] at this
    · rw [show m = (m - Q) + Q by omega, hrec (m - Q) (by omega)]
      apply sum_eq_zero
      intro i hi
      simp only [mem_range] at hi
      rw [ih (m - Q + i) (by omega) (by omega)]
      simp

/-- `b(n) = a(n) - ∑_{l<L} c_l a(n-1-l)`. -/
def bseq (a : ℕ → ℤ) (L : ℕ) (cc : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n - ∑ l ∈ range L, cc l * a (n - 1 - l)

lemma bseq_rec (a : ℕ → ℤ) (Q : ℕ) (d : ℕ → ℤ) (L : ℕ) (cc : ℕ → ℤ)
    (ha : ∀ j, 2 ≤ j → a (j + Q) = ∑ i ∈ range Q, d i * a (j + i)) :
    ∀ m, L + 2 ≤ m → bseq a L cc (m + Q) = ∑ i ∈ range Q, d i * bseq a L cc (m + i) := by
  intro m hm
  simp only [bseq]
  rw [ha m (by omega)]
  have h1 : ∀ l ∈ range L, cc l * a (m + Q - 1 - l) =
      ∑ i ∈ range Q, d i * (cc l * a (m + i - 1 - l)) := by
    intro l hl
    simp only [mem_range] at hl
    rw [show m + Q - 1 - l = (m - 1 - l) + Q by omega, ha _ (by omega), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show m - 1 - l + i = m + i - 1 - l by omega]; ring
  rw [sum_congr rfl h1, sum_comm]
  simp only [mul_sub, sum_sub_distrib, mul_sum]

lemma bseq_congr (a a' : ℕ → ℤ) (L : ℕ) (cc : ℕ → ℤ) (n : ℕ) (hn : L + 2 ≤ n)
    (h : ∀ j, 2 ≤ j → a j = a' j) : bseq a L cc n = bseq a' L cc n := by
  simp only [bseq]
  rw [h n (by omega)]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  simp only [mem_range] at hl
  rw [h _ (by omega)]

/-! ## Rows, windows, and the bridge from cells to rows -/

/-- Enumeration of all rows `Fin k → Bool`. -/
def rows : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (rows k).flatMap (fun r => [Fin.cons false r, Fin.cons true r])

lemma mem_rows : ∀ (k : ℕ) (r : Fin k → Bool), r ∈ rows k := by
  intro k
  induction k with
  | zero => intro r; simp [rows]; funext i; exact i.elim0
  | succ k ih =>
    intro r
    simp only [rows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail r, ih _, ?_⟩
    rw [← Fin.cons_self_tail r]
    cases r 0 <;> simp

def rowAt {k : ℕ} (p : Option (Fin k → Bool)) (c : Fin k → Bool) (x : Option (Fin k → Bool))
    (di : ℤ) : Option (Fin k → Bool) :=
  if di = -1 then p else if di = 0 then some c else if di = 1 then x else none

def wcell {k : ℕ} (p : Option (Fin k → Bool)) (c : Fin k → Bool) (x : Option (Fin k → Bool))
    (di j : ℤ) : Option Bool :=
  match rowAt p c x di with
  | none => none
  | some r => if h : 0 ≤ j ∧ j < k then some (r ⟨j.toNat, by omega⟩) else none

def wcount {k : ℕ} (p : Option (Fin k → Bool)) (c : Fin k → Bool) (x : Option (Fin k → Bool))
    (j : Fin k) : ℕ :=
  (offsets.filter (fun d => wcell p c x d.1 (j + d.2) = some (!c j))).length

/-- Row-window condition: every cell of the middle row `c` is good. -/
def qk (k : ℕ) (p : Option (Fin k → Bool)) (c : Fin k → Bool) (x : Option (Fin k → Bool)) : Bool :=
  decide (∀ j : Fin k, wcount p c x j ∈ ({2, 3, 4} : Finset ℕ))

def firstk (k : ℕ) (r : Fin k → Bool) : Bool := decide (∀ h : 0 < k, r ⟨0, h⟩ = false)

lemma cell_eq {n k : ℕ} (A : Fin n → Fin k → Bool) (r : Fin n) (di j : ℤ)
    (hdi : di = -1 ∨ di = 0 ∨ di = 1) :
    cell A (r + di) j = wcell (prevP none A r) (A r) (nextE A r) di j := by
  rcases r with ⟨r, hr⟩
  rcases hdi with rfl | rfl | rfl
  · simp only [wcell, rowAt, prevP, cell]
    by_cases h0 : r = 0
    · subst h0; simp
    · simp only [if_true, dif_neg h0]
      by_cases hj : 0 ≤ j ∧ j < k
      · rw [dif_pos ⟨by omega, by omega, hj.1, hj.2⟩, dif_pos hj]
        congr 2; ext; simp; omega
      · rw [dif_neg (by tauto), dif_neg hj]
  · simp only [wcell, rowAt, cell]
    norm_num
    by_cases hj : 0 ≤ j ∧ j < k <;> simp_all
  · simp only [wcell, rowAt, nextE, cell]
    norm_num
    by_cases h1 : r + 1 < n
    · rw [dif_pos h1]
      by_cases hj : 0 ≤ j ∧ j < k
      · rw [dif_pos ⟨by omega, by omega, hj.1, hj.2⟩]
        simp [hj]
      · rw [dif_neg (by tauto)]
        simp [hj]
    · rw [dif_neg h1, dif_neg (by omega)]

lemma diffCount_eq {n k : ℕ} (A : Fin n → Fin k → Bool) (r : Fin n) (c : Fin k) :
    diffCount A r c = wcount (prevP none A r) (A r) (nextE A r) c := by
  unfold diffCount wcount
  congr 1
  apply List.filter_congr
  intro d hd
  have : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by
    simp [offsets] at hd; rcases hd with h | h | h | h | h | h <;> simp [h]
  rw [cell_eq A r d.1 _ this]

theorem T_eq_cnt (n k : ℕ) : T n k = cnt (qk k) (firstk k) n := by
  unfold T cnt
  congr 1
  refine filter_congr fun A _ => ?_
  apply and_congr
  · simp [firstk]
  · simp [qk, diffCount_eq]

/-! ## Computation on explicit tables -/

def dot (bs : List Bool) (v : List ℕ) : ℕ :=
  (List.zipWith (fun b x => if b then x else 0) bs v).sum

def stepT (qt : List (List (List Bool))) (t : List (List ℕ)) : List (List ℕ) :=
  qt.map (fun qi => List.zipWith dot qi t)

def lam (wt : List (List Bool)) (t : List (List ℕ)) : ℕ := (List.zipWith dot wt t).sum

def ent (t : List (List ℕ)) (i j : ℕ) : ℕ := (t.getD i []).getD j 0

section Tables
variable {α : Type*} [Fintype α] [DecidableEq α] (L : List α)

lemma dot_map (f : α → Bool) (g : α → ℕ) :
    dot (L.map f) (L.map g) = (L.map (fun x => if f x then g x else 0)).sum := by
  simp [dot, List.zipWith_map, List.zipWith_self]

lemma sum_univ_list (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (f : α → ℕ) :
    ∑ x, f x = (L.map f).sum := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x; simp [hall]

variable (q : Option α → α → Option α → Bool) (first : α → Bool)

def tabOf (m : ℕ) : List (List ℕ) := L.map (fun p => L.map (fun c => G q m (some p) c))

lemma stepT_tabOf (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (m : ℕ) :
    stepT (L.map (fun p => L.map (fun c => L.map (fun x => q (some p) c (some x)))))
      (tabOf L q m) = tabOf L q (m + 1) := by
  simp only [stepT, tabOf, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp, List.zipWith_map, List.zipWith_self, dot_map]
  refine List.map_congr_left fun c _ => ?_
  rw [G_succ, sum_univ_list L hnd hall]

lemma lam_tabOf (hnd : L.Nodup) (hall : ∀ x, x ∈ L) (m : ℕ) :
    lam (L.map (fun c => L.map (fun x => first c && q none c (some x)))) (tabOf L q m) =
      cnt q first (m + 2) := by
  rw [cnt_two, sum_univ_list L hnd hall]
  simp only [lam, tabOf, List.zipWith_map, List.zipWith_self, dot_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [sum_univ_list L hnd hall]

lemma ent_tabOf (m i j : ℕ) (hi : i < L.length) (hj : j < L.length) :
    ent (tabOf L q m) i j = G q m (some L[i]) L[j] := by
  simp [ent, tabOf, List.getD_eq_getElem?_getD, hi, hj]

lemma tabOf_zero : tabOf L q 0 = L.map (fun p => L.map (fun c => if q (some p) c none then 1 else 0)) := by
  simp only [tabOf]
  refine List.map_congr_left fun p _ => List.map_congr_left fun c _ => ?_
  simp only [G, tailOK]
  by_cases h : q (some p) c none = true <;> simp [h]

/-- From a table-level check of the vector relation and the window of `b`, deduce the
scalar recurrence. -/
theorem main_from_tables (hnd : L.Nodup) (hall : ∀ x, x ∈ L)
    (qt : List (List (List Bool))) (t0 : List (List ℕ)) (wt : List (List Bool))
    (hqt : qt = L.map (fun p => L.map (fun c => L.map (fun x => q (some p) c (some x)))))
    (ht0 : t0 = L.map (fun p => L.map (fun c => if q (some p) c none then 1 else 0)))
    (hwt : wt = L.map (fun c => L.map (fun x => first c && q none c (some x))))
    (Q : ℕ) (d : ℕ → ℤ) (Lc : ℕ) (cc : ℕ → ℤ) (n0 N : ℕ) (hN : n0 + 1 ≤ N) (hn0 : Lc + 1 ≤ n0)
    (hrelT : ∀ i < L.length, ∀ j < L.length,
      (ent ((stepT qt)^[Q] t0) i j : ℤ) = ∑ s ∈ range Q, d s * (ent ((stepT qt)^[s] t0) i j : ℤ))
    (hbT : ∀ n, n0 < n → n < N + Q →
      bseq (fun j => (lam wt ((stepT qt)^[j - 2] t0) : ℤ)) Lc cc n = 0) :
    ∀ n, n0 < n → bseq (fun j => (cnt q first j : ℤ)) Lc cc n = 0 := by
  have hiter : ∀ m, (stepT qt)^[m] t0 = tabOf L q m := by
    intro m
    induction m with
    | zero => simp [ht0, tabOf_zero]
    | succ m ih => rw [Function.iterate_succ_apply', ih, hqt, stepT_tabOf L q hnd hall]
  have hlam : ∀ j, 2 ≤ j → (lam wt ((stepT qt)^[j - 2] t0) : ℤ) = (cnt q first j : ℤ) := by
    intro j hj
    rw [hiter, hwt, lam_tabOf L q first hnd hall, show j - 2 + 2 = j by omega]
  have hrel : Hz q Q = fun p c => ∑ i ∈ range Q, d i * Hz q i p c := by
    funext p c
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall p)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall c)
    have := hrelT i hi j hj
    simp only [hiter, ent_tabOf L q _ i j hi hj] at this
    simpa [Hz] using this
  have hsc := scalar_rec q first Q d hrel
  have hb := bseq_rec (fun j => (cnt q first j : ℤ)) Q d Lc cc hsc
  have hb' : ∀ n, n0 < n → bseq (fun j => (cnt q first j : ℤ)) Lc cc n = 0 := by
    intro n hn
    by_cases h : n < N
    · rw [← bseq_congr _ _ Lc cc n (by omega) hlam]; exact hbT n hn (by omega)
    · refine rec_zero _ Q d (Lc + 2) N (by omega) hb ?_ n (by omega)
      intro i hi
      rw [← bseq_congr _ _ Lc cc _ (by omega) hlam]
      exact hbT _ (by omega) (by omega)
  exact hb'

end Tables

end Hardin

namespace Hardin

def qtab2 : List (List (List Bool)) :=
[[[false,false,false,false], [false,true,true,true], [false,true,false,true], [true,true,true,false]],
 [[false,false,false,true], [false,true,true,true], [true,true,true,true], [true,false,true,false]],
 [[false,true,false,true], [true,true,true,true], [true,true,true,false], [true,false,false,false]],
 [[false,true,true,true], [true,false,true,false], [true,true,true,false], [false,false,false,false]]]

def t0tab2 : List (List ℕ) :=
[[0,0,0,0], [0,0,1,0], [0,1,0,0], [0,0,0,0]]

def wtab2 : List (List Bool) :=
[[false,false,false,false], [false,false,false,false], [false,true,false,false], [false,false,false,false]]

/-- minimal vector recurrence `H_5 = Σ_{i<Q} d_i H_i`, Q = 5 -/
def dvec2 : List ℤ := [1, 3, 2, 1, 2]

/-- Hardin's coefficients c_1 .. c_5 for A317890 -/
def coef2 : List ℤ := [2, 1, 2, 3, 1]

lemma rows2_nodup : (rows 2).Nodup := by decide +kernel

lemma hqt2 : qtab2 = (rows 2).map (fun p => (rows 2).map (fun c =>
    (rows 2).map (fun x => qk 2 (some p) c (some x)))) := by decide +kernel

lemma ht02 : t0tab2 = (rows 2).map (fun p => (rows 2).map (fun c =>
    if qk 2 (some p) c none then 1 else 0)) := by decide +kernel

lemma hwt2 : wtab2 = (rows 2).map (fun c => (rows 2).map (fun x =>
    firstk 2 c && qk 2 none c (some x))) := by decide +kernel

lemma rel2 : ∀ i < 4, ∀ j < 4, (ent ((stepT qtab2)^[5] t0tab2) i j : ℤ) =
    ∑ s ∈ Finset.range 5, dvec2.getD s 0 * (ent ((stepT qtab2)^[s] t0tab2) i j : ℤ) := by
  decide +kernel

lemma win2 : ∀ n < 12, 6 < n →
    bseq (fun j => (lam wtab2 ((stepT qtab2)^[j - 2] t0tab2) : ℤ)) 5
      (fun l => coef2.getD l 0) n = 0 := by
  decide +kernel

/-- Hardin's recurrence for A317890 (column k = 2), valid for n > 6. -/
theorem A317890 (n : ℕ) (hn : 6 < n) :
    (T n 2 : ℤ) = ∑ l ∈ Finset.range 5, coef2.getD l 0 * (T (n - 1 - l) 2 : ℤ) := by
  have h := main_from_tables (rows 2) (qk 2) (firstk 2) rows2_nodup (mem_rows 2)
    qtab2 t0tab2 wtab2 hqt2 ht02 hwt2 5 (fun s => dvec2.getD s 0) 5
    (fun l => coef2.getD l 0) 6 7 (by norm_num) (by norm_num)
    (fun i hi j hj => rel2 i (by simpa [show (rows 2).length = 4 by decide +kernel] using hi) j
      (by simpa [show (rows 2).length = 4 by decide +kernel] using hj))
    (fun n h1 h2 => win2 n h2 h1) n hn
  simp only [bseq, ← T_eq_cnt] at h
  linarith

end Hardin


namespace Hardin

def qtab3 : List (List (List Bool)) :=
[[[false,false,false,false,false,false,false,false], [false,false,false,false,false,false,true,true], [false,false,false,true,false,false,false,true], [false,false,true,true,false,true,true,true], [false,false,false,false,false,false,false,false], [true,true,true,true,true,true,true,true], [false,true,false,true,false,true,false,false], [true,true,true,true,true,true,false,false]],
 [[false,false,false,false,false,false,false,true], [false,false,false,false,false,false,true,true], [false,false,false,true,false,false,false,true], [false,false,true,false,false,false,true,false], [false,true,false,true,false,true,false,true], [true,true,true,true,true,true,true,true], [false,true,true,true,false,true,false,false], [true,false,true,false,true,false,false,false]],
 [[false,false,false,false,false,false,false,true], [false,false,false,false,false,false,true,true], [false,false,true,true,false,true,true,true], [false,false,true,false,true,false,true,false], [false,true,false,true,false,true,false,true], [true,true,true,false,true,true,true,false], [true,true,true,true,true,true,false,false], [true,false,true,false,true,false,false,false]],
 [[false,false,false,false,false,false,true,true], [false,false,false,false,false,false,true,false], [false,false,true,true,false,true,true,true], [false,false,false,false,false,false,false,false], [true,true,true,true,true,true,true,true], [true,false,true,false,true,false,true,false], [true,true,true,true,true,true,false,false], [false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false], [false,false,true,true,true,true,true,true], [false,true,false,true,false,true,false,true], [true,true,true,true,true,true,true,true], [false,false,false,false,false,false,false,false], [true,true,true,false,true,true,false,false], [false,true,false,false,false,false,false,false], [true,true,false,false,false,false,false,false]],
 [[false,false,false,true,false,true,false,true], [false,false,true,true,true,true,true,true], [false,true,true,true,false,true,true,true], [true,false,true,false,true,false,true,false], [false,true,false,true,false,true,false,false], [true,true,true,false,true,true,false,false], [true,true,false,false,false,false,false,false], [true,false,false,false,false,false,false,false]],
 [[false,false,false,true,false,true,false,true], [false,false,true,false,true,true,true,false], [true,true,true,true,true,true,true,true], [true,false,true,false,true,false,true,false], [false,true,false,false,false,true,false,false], [true,false,false,false,true,false,false,false], [true,true,false,false,false,false,false,false], [true,false,false,false,false,false,false,false]],
 [[false,false,true,true,true,true,true,true], [false,false,true,false,true,false,true,false], [true,true,true,true,true,true,true,true], [false,false,false,false,false,false,false,false], [true,true,true,false,true,true,false,false], [true,false,false,false,true,false,false,false], [true,true,false,false,false,false,false,false], [false,false,false,false,false,false,false,false]]]

def t0tab3 : List (List ℕ) :=
[[0,0,0,0,0,1,0,0], [0,0,0,0,0,1,0,0], [0,0,0,0,0,1,0,0], [0,0,0,0,1,0,0,0], [0,0,0,1,0,0,0,0], [0,0,1,0,0,0,0,0], [0,0,1,0,0,0,0,0], [0,0,1,0,0,0,0,0]]

def wtab3 : List (List Bool) :=
[[false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false], [false,false,false,true,false,true,false,true], [false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false], [false,true,false,false,false,false,false,false], [false,false,false,false,false,false,false,false]]

/-- minimal vector recurrence `H_18 = Σ_{i<Q} d_i H_i`, Q = 18 -/
def dvec3 : List ℤ := [0, 0, 2, -1, -9, -21, -18, 4, 10, 6, -21, -7, -17, 3, -10, 8, 0, 4]

/-- Hardin's coefficients c_1 .. c_16 for A317891 -/
def coef3 : List ℤ := [4, 0, 8, -10, 3, -17, -7, -21, 6, 10, 4, -18, -21, -9, -1, 2]

lemma rows3_nodup : (rows 3).Nodup := by decide +kernel

lemma hqt3 : qtab3 = (rows 3).map (fun p => (rows 3).map (fun c =>
    (rows 3).map (fun x => qk 3 (some p) c (some x)))) := by decide +kernel

lemma ht03 : t0tab3 = (rows 3).map (fun p => (rows 3).map (fun c =>
    if qk 3 (some p) c none then 1 else 0)) := by decide +kernel

lemma hwt3 : wtab3 = (rows 3).map (fun c => (rows 3).map (fun x =>
    firstk 3 c && qk 3 none c (some x))) := by decide +kernel

lemma rel3 : ∀ i < 8, ∀ j < 8, (ent ((stepT qtab3)^[18] t0tab3) i j : ℤ) =
    ∑ s ∈ Finset.range 18, dvec3.getD s 0 * (ent ((stepT qtab3)^[s] t0tab3) i j : ℤ) := by
  decide +kernel

lemma win3 : ∀ n < 37, 18 < n →
    bseq (fun j => (lam wtab3 ((stepT qtab3)^[j - 2] t0tab3) : ℤ)) 16
      (fun l => coef3.getD l 0) n = 0 := by
  decide +kernel

/-- Hardin's recurrence for A317891 (column k = 3), valid for n > 18. -/
theorem A317891 (n : ℕ) (hn : 18 < n) :
    (T n 3 : ℤ) = ∑ l ∈ Finset.range 16, coef3.getD l 0 * (T (n - 1 - l) 3 : ℤ) := by
  have h := main_from_tables (rows 3) (qk 3) (firstk 3) rows3_nodup (mem_rows 3)
    qtab3 t0tab3 wtab3 hqt3 ht03 hwt3 18 (fun s => dvec3.getD s 0) 16
    (fun l => coef3.getD l 0) 18 19 (by norm_num) (by norm_num)
    (fun i hi j hj => rel3 i (by simpa [show (rows 3).length = 8 by decide +kernel] using hi) j
      (by simpa [show (rows 3).length = 8 by decide +kernel] using hj))
    (fun n h1 h2 => win3 n h2 h1) n hn
  simp only [bseq, ← T_eq_cnt] at h
  linarith

end Hardin


namespace Hardin

def qtab4 : List (List (List Bool)) :=
[[[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true], [false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true], [false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false], [true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false], [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true], [false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true], [false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false], [false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true], [false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true], [false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false], [false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false], [false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false], [false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false], [true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false], [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,true], [false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false], [false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true], [false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false], [false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true], [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true], [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false], [false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false], [false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,false], [true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false], [true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true], [false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false], [false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,true,true,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,true,true,true,true,true,true,false,false,true,true,false,false,false,false], [false,false,true,false,true,false,true,false,false,false,true,false,false,false,false,false], [true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,false], [false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true], [false,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true], [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false], [true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,false], [false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false], [false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true], [false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,false], [false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true], [false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true], [false,true,true,true,false,true,false,false,false,true,true,true,false,true,false,false], [true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false], [true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,false], [true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false], [true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false], [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false], [false,false,false,false,false,true,false,false,false,false,false,false,false,true,false,false], [false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false], [false,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false], [false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false], [true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false], [true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false], [false,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false], [true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,false,false,false,false], [true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false], [false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,true,true,true,false,false,false,true,false,true,true,true,false], [false,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false], [false,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true], [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false], [true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,true,true,true,false,true,true,true,false,false,false,false,false], [true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true], [false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true], [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false], [false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false], [false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true], [false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,true], [false,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false], [false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true], [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true], [false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true], [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false], [false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,false], [false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false], [false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false], [false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false], [false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,true,false,true,false,false,false,true,false,true,false,true], [false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true], [false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,true], [false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false], [false,false,false,true,false,true,false,true,false,false,false,true,false,true,false,true], [false,false,true,false,true,true,true,false,false,false,true,false,true,true,true,false], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true], [true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false], [true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false], [false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,false], [true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false], [false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,true,true,true,false,false,true,true,false,true,true,true], [false,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false], [false,false,false,false,false,true,true,true,false,true,true,true,false,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true], [false,false,true,false,true,false,true,false,false,false,true,false,true,false,true,false], [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,true,true,false,true,true,true,false,true,true,true,false,false,false,false], [true,false,true,false,true,false,true,false,true,false,true,false,false,false,false,false], [false,true,true,true,false,true,false,false,false,true,true,true,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true], [false,false,false,false,false,true,false,false,false,true,false,true,false,true,false,false], [false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false], [false,true,false,true,false,true,false,false,false,true,false,true,false,true,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,true,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false], [false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false], [true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true], [false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true], [false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false], [false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false], [true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false], [true,false,true,false,true,false,false,false,true,false,true,false,true,false,false,false], [false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false], [true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false], [false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false], [true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false], [false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true], [false,false,false,false,true,true,true,false,true,true,true,false,true,true,true,false], [false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false], [false,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false], [false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false], [true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,true,true,false,false], [true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false], [false,true,false,true,false,true,false,false,false,true,false,true,false,false,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,false,false,false,false], [true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false], [true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false], [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]],
 [[false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true], [false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false], [false,false,false,false,true,true,false,false,true,true,true,true,true,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false], [true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false], [true,true,true,false,true,true,false,false,true,true,true,false,true,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,true,true,true,false,false,true,true,true,true,false,false,false,false], [true,false,true,false,true,false,false,false,true,false,true,false,false,false,false,false], [true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]]]

def t0tab4 : List (List ℕ) :=
[[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0], [0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0], [0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0], [0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0], [0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,0], [0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0], [0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0], [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]]

def wtab4 : List (List Bool) :=
[[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,false,true,false,true,false,true,false,true,false,true,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false], [false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]]

/-- minimal vector recurrence `H_56 = Σ_{i<Q} d_i H_i`, Q = 56 -/
def dvec4 : List ℤ := [0, 0, -4, 0, 19, 2, -97, -238, -702, -2889, -2291, 6375, 14338, 30807, 53163, 36378, -57429, -148723, -268599, -344668, -323108, -95273, 149323, 563084, 765523, 885867, 734341, 618689, 220028, 98400, -184844, -331428, -505737, -395274, -239000, -44694, 96950, 91139, 143971, 77495, -14557, 3549, -6771, -28179, -5257, 5083, -3384, 2495, 1231, -169, -125, 144, -221, 92, -31, 10]

/-- Hardin's coefficients c_1 .. c_54 for A317892 -/
def coef4 : List ℤ := [10, -31, 92, -221, 144, -125, -169, 1231, 2495, -3384, 5083, -5257, -28179, -6771, 3549, -14557, 77495, 143971, 91139, 96950, -44694, -239000, -395274, -505737, -331428, -184844, 98400, 220028, 618689, 734341, 885867, 765523, 563084, 149323, -95273, -323108, -344668, -268599, -148723, -57429, 36378, 53163, 30807, 14338, 6375, -2291, -2889, -702, -238, -97, 2, 19, 0, -4]

lemma rows4_nodup : (rows 4).Nodup := by decide +kernel

lemma hqt4 : qtab4 = (rows 4).map (fun p => (rows 4).map (fun c =>
    (rows 4).map (fun x => qk 4 (some p) c (some x)))) := by decide +kernel

lemma ht04 : t0tab4 = (rows 4).map (fun p => (rows 4).map (fun c =>
    if qk 4 (some p) c none then 1 else 0)) := by decide +kernel

lemma hwt4 : wtab4 = (rows 4).map (fun c => (rows 4).map (fun x =>
    firstk 4 c && qk 4 none c (some x))) := by decide +kernel

lemma rel4 : ∀ i < 16, ∀ j < 16, (ent ((stepT qtab4)^[56] t0tab4) i j : ℤ) =
    ∑ s ∈ Finset.range 56, dvec4.getD s 0 * (ent ((stepT qtab4)^[s] t0tab4) i j : ℤ) := by
  decide +kernel

lemma win4 : ∀ n < 113, 56 < n →
    bseq (fun j => (lam wtab4 ((stepT qtab4)^[j - 2] t0tab4) : ℤ)) 54
      (fun l => coef4.getD l 0) n = 0 := by
  decide +kernel

/-- Hardin's recurrence for A317892 (column k = 4), valid for n > 56. -/
theorem A317892 (n : ℕ) (hn : 56 < n) :
    (T n 4 : ℤ) = ∑ l ∈ Finset.range 54, coef4.getD l 0 * (T (n - 1 - l) 4 : ℤ) := by
  have h := main_from_tables (rows 4) (qk 4) (firstk 4) rows4_nodup (mem_rows 4)
    qtab4 t0tab4 wtab4 hqt4 ht04 hwt4 56 (fun s => dvec4.getD s 0) 54
    (fun l => coef4.getD l 0) 56 57 (by norm_num) (by norm_num)
    (fun i hi j hj => rel4 i (by simpa [show (rows 4).length = 16 by decide +kernel] using hi) j
      (by simpa [show (rows 4).length = 16 by decide +kernel] using hj))
    (fun n h1 h2 => win4 n h2 h1) n hn
  simp only [bseq, ← T_eq_cnt] at h
  linarith

end Hardin


#print axioms Hardin.A317890
#print axioms Hardin.A317891
#print axioms Hardin.A317892
