import Leanproofs.A165381.Step
import Leanproofs.A165381.Count
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A165381: the honest count and the bridge to the automaton

`a n` is the number of colourings `c` of the cells of the slanted `n × 4` array
(row `i < n` occupies the columns `j` with `i ≤ j ≤ i + 3`) with four colours such that the
four corners are fixed (`(0,0)`, `(0,3)`, `(n-1,n-1)`, `(n-1,n+2)` get the colours `1,2,3,4`),
every colour class is connected (same-colour horizontal/vertical paths), and every cell has
at most three neighbours of its own colour.  Colours `0,1,2,3` of `Fin 4` stand for the
colours `1,2,3,4` of the OEIS entry.

Main result here: `a_eq_count : 2 ≤ n → a n = count n`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165381

open Relation Finset

/-! ## The honest definition -/

/-- Cells of the slanted array: row `i < n`, column `j` with `i ≤ j ≤ i + 3`. -/
abbrev Cell (n : ℕ) := {p : Fin n × Fin (n + 3) // (p.1 : ℕ) ≤ p.2 ∧ (p.2 : ℕ) ≤ p.1 + 3}

/-- Horizontal or vertical neighbours: `(i, j ± 1)` or `(i ± 1, j)`. -/
def gridAdj {n : ℕ} (p q : Cell n) : Prop :=
  ((p.1.1 : ℕ) = q.1.1 ∧ ((p.1.2 : ℕ) + 1 = q.1.2 ∨ (q.1.2 : ℕ) + 1 = p.1.2)) ∨
  ((p.1.2 : ℕ) = q.1.2 ∧ ((p.1.1 : ℕ) + 1 = q.1.1 ∨ (q.1.1 : ℕ) + 1 = p.1.1))

/-- Neighbours of the same colour. -/
def monoGraph {n : ℕ} (c : Cell n → Fin 4) : SimpleGraph (Cell n) where
  Adj p q := gridAdj p q ∧ c p = c q
  symm := ⟨fun p q h => ⟨by unfold gridAdj at *; omega, h.2.symm⟩⟩
  loopless := ⟨fun p h => by unfold gridAdj at h; omega⟩

open scoped Classical in
/-- **OEIS A165381**, honest definition. -/
noncomputable def a (n : ℕ) : ℕ :=
  (univ.filter (fun c : Cell n → Fin 4 =>
    (∀ p : Cell n, (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 0 → c p = 0) ∧
    (∀ p : Cell n, (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 3 → c p = 1) ∧
    (∀ p : Cell n, (p.1.1 : ℕ) + 1 = n ∧ (p.1.2 : ℕ) + 1 = n → c p = 2) ∧
    (∀ p : Cell n, (p.1.1 : ℕ) + 1 = n ∧ (p.1.2 : ℕ) = n + 2 → c p = 3) ∧
    (∀ p q, c p = c q → (monoGraph c).Reachable p q) ∧
    (∀ p, (univ.filter (fun q => (monoGraph c).Adj p q)).card ≤ 3))).card

/-! ## Sweep indices -/

variable {n : ℕ}

/-- Sweep index of a cell (row-major). -/
def idx (p : Cell n) : ℕ := 4 * (p.1.1 : ℕ) + ((p.1.2 : ℕ) - p.1.1)

def cellAt (n k : ℕ) : Option (Cell n) :=
  if h : k / 4 < n then
    some ⟨(⟨k / 4, h⟩, ⟨k / 4 + k % 4, by omega⟩), by simp only; omega⟩ else none

lemma cellAt_idx (p : Cell n) : cellAt n (idx p) = some p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  have hi := i.isLt
  simp only at h
  have h1 : (4 * (i : ℕ) + ((j : ℕ) - i)) / 4 = i := by omega
  have h2 : (4 * (i : ℕ) + ((j : ℕ) - i)) % 4 = (j : ℕ) - i := by omega
  unfold cellAt idx
  simp only
  rw [dif_pos (by rw [h1]; exact hi)]
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext; simp only; exact h1
  · apply Fin.ext; simp only; rw [h1, h2]; omega

lemma cellAt_some {k : ℕ} {p : Cell n} (h : cellAt n k = some p) : k = idx p := by
  unfold cellAt at h
  split_ifs at h with hk
  cases h
  simp only [idx]
  omega

lemma cellAt_none {k : ℕ} (h : cellAt n k = none) : 4 * n ≤ k := by
  unfold cellAt at h
  split_ifs at h with hk
  omega

lemma idx_inj {p q : Cell n} (h : idx p = idx q) : p = q := by
  have := cellAt_idx p
  rw [h, cellAt_idx q] at this
  exact (Option.some.inj this).symm

lemma idx_lt (p : Cell n) : idx p < 4 * n := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  have hi := i.isLt
  simp only [idx] at h ⊢
  omega

/-- The sweep sequence of a colouring (shifted by `3`: indices `0,1,2` are padding). -/
def wc (c : Cell n → Fin 4) (j : ℕ) : Option (Fin 4) :=
  if 3 ≤ j then (cellAt n (j - 3)).map c else none

lemma wc_idx (c : Cell n → Fin 4) (p : Cell n) : wc c (idx p + 3) = some (c p) := by
  simp [wc, cellAt_idx]

lemma wc_some {c : Cell n → Fin 4} {j : ℕ} (h : wc c j ≠ none) : ∃ p : Cell n, j = idx p + 3 := by
  unfold wc at h
  split_ifs at h with hj
  · cases hc : cellAt n (j - 3) with
    | none => rw [hc] at h; simp at h
    | some p => exact ⟨p, by have := cellAt_some hc; omega⟩
  · simp at h

lemma adjI_idx (p q : Cell n) : adjI (idx p + 3) (idx q + 3) ↔ gridAdj p q := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  obtain ⟨⟨i', j'⟩, h'⟩ := q
  have := i.isLt; have := i'.isLt
  simp only [idx, adjI, gridAdj] at h h' ⊢
  omega

lemma E_wc (c : Cell n → Fin 4) (u v : ℕ) : E (wc c) u v ↔
    ∃ p q, u = idx p + 3 ∧ v = idx q + 3 ∧ (monoGraph c).Adj p q := by
  constructor
  · rintro ⟨hadj, hne, heq⟩
    obtain ⟨p, rfl⟩ := wc_some hne
    obtain ⟨q, rfl⟩ := wc_some (heq ▸ hne)
    rw [wc_idx, wc_idx] at heq
    exact ⟨p, q, rfl, rfl, (adjI_idx p q).1 hadj, Option.some.inj heq⟩
  · rintro ⟨p, q, rfl, rfl, hpq, hc⟩
    refine ⟨(adjI_idx p q).2 hpq, by simp [wc_idx], by simp [wc_idx, hc]⟩

/-- Reachability transfers. -/
lemma reach_iff (c : Cell n → Fin 4) (p q : Cell n) :
    (monoGraph c).Reachable p q ↔ R (wc c) (4 * n + 3 + 3) (idx p + 3) (idx q + 3) := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | @tail b d _ hbc ih =>
      refine ih.tail ⟨by have := idx_lt b; omega, by have := idx_lt d; omega,
        (E_wc c _ _).2 ⟨_, _, rfl, rfl, hbc⟩⟩
  · intro h
    have key : ∀ v, R (wc c) (4 * n + 3 + 3) (idx p + 3) v →
        ∃ q', v = idx q' + 3 ∧ ReflTransGen (monoGraph c).Adj p q' := by
      intro v hv
      induction hv with
      | refl => exact ⟨p, rfl, ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨q', rfl, hq'⟩ := ih
        obtain ⟨p1, q1, h1, rfl, hadj⟩ := (E_wc c _ _).1 hbc.2.2
        have : q' = p1 := idx_inj (by omega)
        subst this
        exact ⟨q1, rfl, hq'.tail hadj⟩
    obtain ⟨q', hq, hr⟩ := key _ h
    have : q = q' := idx_inj (by omega)
    subst this
    exact hr

open scoped Classical in
lemma deg_eq (c : Cell n → Fin 4) (p : Cell n) :
    (univ.filter (fun q => (monoGraph c).Adj p q)).card =
      pdeg (wc c) (4 * n + 3 + 3) (idx p + 3) := by
  unfold pdeg
  refine Finset.card_bij (fun q _ => idx q + 3) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    simp only [mem_filter, mem_range]
    exact ⟨by have := idx_lt q; omega, (E_wc c _ _).2 ⟨p, q, rfl, rfl, hq⟩⟩
  · intro q1 _ q2 _ h
    exact idx_inj (by simpa using h)
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    obtain ⟨p1, q1, h1, rfl, hadj⟩ := (E_wc c _ _).1 hy.2
    have : p = p1 := idx_inj (by omega)
    subst this
    exact ⟨q1, by simpa using hadj, rfl⟩

lemma pdeg_zero_of_none (w : ℕ → Option (Fin 4)) (m u : ℕ) (h : w u = none) : pdeg w m u = 0 := by
  classical
  unfold pdeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ hE
  exact hE.2.1 h

open scoped Classical in
/-- The final validity test in the index world is the honest one. -/
lemma valid_iff (c : Cell n → Fin 4) :
    (DegOK (wc c) (4 * n + 3 + 3) ∧ ¬ Bad (wc c) (4 * n + 3 + 3)) ↔
    ((∀ p q, c p = c q → (monoGraph c).Reachable p q) ∧
      (∀ p, (univ.filter (fun q => (monoGraph c).Adj p q)).card ≤ 3)) := by
  classical
  have hdead : ∀ p : Cell n, dead (wc c) (4 * n + 3 + 3) (idx p + 3) := by
    intro p v hv
    rcases R_some hv with h | h
    · have := idx_lt p; omega
    · obtain ⟨q, rfl⟩ := wc_some h
      have := idx_lt q; omega
  constructor
  · rintro ⟨hdeg, hbad⟩
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · rw [reach_iff]
      by_contra hR
      exact hbad ⟨idx p + 3, idx q + 3, by have := idx_lt p; omega, by have := idx_lt q; omega,
        by simp [wc_idx], by simp [wc_idx, hpq], hR, hdead p⟩
    · rw [deg_eq]; exact hdeg _ (by have := idx_lt p; omega)
  · rintro ⟨hconn, hdeg⟩
    refine ⟨fun u _ => ?_, ?_⟩
    · by_cases hu : wc c u = none
      · rw [pdeg_zero_of_none _ _ _ hu]; omega
      · obtain ⟨p, rfl⟩ := wc_some hu
        rw [← deg_eq]; exact hdeg p
    · rintro ⟨u, v, _, _, hu, huv, hR, _⟩
      obtain ⟨p, rfl⟩ := wc_some hu
      obtain ⟨q, rfl⟩ := wc_some (huv ▸ hu)
      rw [wc_idx, wc_idx] at huv
      exact hR ((reach_iff c p q).1 (hconn p q (Option.some.inj huv)))

/-! ## From the honest state to the run of the automaton -/

lemma alpha_zero (w : ℕ → Option (Fin 4)) (hw : ∀ u < 3, w u = none) :
    alpha w 0 = some init := by
  classical
  have hR : ∀ u v, u < 3 → v < 3 → u ≠ v → ¬ R w 3 u v := by
    intro u v _ hv huv hR
    rcases R_some hR with h | h
    · exact huv h
    · exact h (hw v hv)
  have hK : ∀ a, ¬ Kset w 3 a := by
    rintro a ⟨u, hu, hwu, _⟩
    rw [hw u hu] at hwu; cases hwu
  have hdeg : ∀ u < 3, pdeg w 3 u = 0 := fun u hu => pdeg_zero_of_none w 3 u (hw u hu)
  unfold alpha
  rw [if_pos]
  · simp only [ast, init, Option.some.injEq, St.mk.injEq]
    refine ⟨hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hdeg 0 (by omega),
      hdeg 1 (by omega), hdeg 2 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hR 0 1 (by omega) (by omega) (by omega)
    · simpa using hR 0 2 (by omega) (by omega) (by omega)
    · simpa using hR 1 2 (by omega) (by omega) (by omega)
    all_goals simpa using hK _
  · refine ⟨fun u hu => by rw [hdeg u hu]; omega, ?_⟩
    rintro ⟨u, v, hu, _, hwu, _⟩
    exact hwu (hw u hu)

lemma alpha_run (w : ℕ → Option (Fin 4)) (hw : ∀ u < 3, w u = none) (q : ℕ) :
    alpha w q = runV (some init) ((List.range q).map (fun k => (w (k + 3), k % 4))) := by
  induction q with
  | zero => simp [alpha_zero w hw, runV]
  | succ q ih =>
    rw [alpha_succ, ih, List.range_succ, List.map_append, runV_append]
    rfl

/-! ## Specs and fillings -/

lemma specs_length (n : ℕ) : (specs n).length = 4 * n + 3 := by simp [specs]

lemma specs_get (n : ℕ) (i : Fin (specs n).length) : (specs n).get i = spec n i := by
  rw [List.get_eq_getElem]; simp [specs]

lemma specs_nodup (n : ℕ) : ∀ sp ∈ specs n, sp.1.Nodup := by
  intro sp hsp
  simp only [specs, List.mem_map, List.mem_range] at hsp
  obtain ⟨k, _, rfl⟩ := hsp
  unfold spec
  simp only
  split_ifs <;> simp [allC]

/-- The filling of the sweep positions given by a colouring. -/
def toG (c : Cell n → Fin 4) (k : Fin (specs n).length) : Option (Fin 4) := (cellAt n k).map c

lemma wc_toG (c : Cell n → Fin 4) (k : ℕ) (hk : k < (specs n).length) :
    wc c (k + 3) = toG c ⟨k, hk⟩ := by
  simp [wc, toG]

lemma run_toG (c : Cell n → Fin 4) :
    runV (some init) (pairs (specs n) (toG c)) = alpha (wc c) (4 * n + 3) := by
  rw [alpha_run (wc c) (fun u hu => by simp [wc]; omega)]
  congr 1
  apply List.ext_getElem
  · simp only [pairs, List.length_ofFn, List.length_map, List.length_range, specs_length]
  · intro i h1 h2
    simp only [pairs, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [wc_toG c i (by simpa [pairs] using h1), specs_get]
    simp [spec]

/-- The colouring of a filling. -/
def toC (g : Fin (specs n).length → Option (Fin 4)) (p : Cell n) : Fin 4 :=
  (g ⟨idx p, by rw [specs_length]; have := idx_lt p; omega⟩).getD 0

lemma toC_toG (c : Cell n → Fin 4) : toC (toG c) = c := by
  funext p
  simp [toC, toG, cellAt_idx]

lemma spec_absent (k : ℕ) (h : cellAt n k = none) : (spec n k).1 = [none] := by
  have := cellAt_none h
  unfold spec
  simp only
  rw [if_neg (by omega)]

lemma spec_present_some {k : ℕ} {p : Cell n} (h : cellAt n k = some p) {x : Option (Fin 4)}
    (hx : x ∈ (spec n k).1) : x ≠ none := by
  have hk := cellAt_some h
  have := idx_lt p
  unfold spec at hx
  simp only at hx
  rw [if_pos (by omega)] at hx
  split_ifs at hx
  all_goals simp only [allC, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals (rcases hx with hx | hx | hx | hx <;> first | (rw [hx]; simp) | simp)

lemma toG_toC (g : Fin (specs n).length → Option (Fin 4)) (hg : okFill (specs n) g) :
    toG (toC g) = g := by
  funext k
  have hk := hg k
  rw [specs_get] at hk
  unfold toG
  cases h : cellAt n k with
  | none =>
    rw [spec_absent _ h] at hk
    simp at hk; simp [hk]
  | some p =>
    have := spec_present_some h hk
    have hkp := cellAt_some h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 this
    simp only [Option.map_some, toC]
    have : (⟨idx p, by rw [specs_length]; have := idx_lt p; omega⟩ : Fin (specs n).length) = k := by
      ext; exact hkp.symm
    rw [this, hx]; rfl

/-- Corner conditions are exactly admissibility of the filling. -/
lemma okFill_toG (hn : 2 ≤ n) (c : Cell n → Fin 4) : okFill (specs n) (toG c) ↔
    ((∀ p : Cell n, (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 0 → c p = 0) ∧
    (∀ p : Cell n, (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 3 → c p = 1) ∧
    (∀ p : Cell n, (p.1.1 : ℕ) + 1 = n ∧ (p.1.2 : ℕ) + 1 = n → c p = 2) ∧
    (∀ p : Cell n, (p.1.1 : ℕ) + 1 = n ∧ (p.1.2 : ℕ) = n + 2 → c p = 3)) := by
  have key : ∀ p : Cell n, (spec n (idx p)).1 =
      (if (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 0 then [some 0]
       else if (p.1.1 : ℕ) = 0 ∧ (p.1.2 : ℕ) = 3 then [some 1]
       else if (p.1.1 : ℕ) + 1 = n ∧ (p.1.2 : ℕ) + 1 = n then [some 2]
       else if (p.1.1 : ℕ) + 1 = n ∧ (p.1.2 : ℕ) = n + 2 then [some 3]
       else allC) := by
    intro p
    have hlt := idx_lt p
    obtain ⟨⟨i, j⟩, h⟩ := p
    have hi := i.isLt
    simp only [idx] at h hlt ⊢
    have h1 : (4 * (i : ℕ) + ((j : ℕ) - i)) / 4 = i := by omega
    have h2 : (4 * (i : ℕ) + ((j : ℕ) - i)) % 4 = (j : ℕ) - i := by omega
    unfold spec
    simp only [h1, h2]
    rw [if_pos hlt]
    split_ifs <;> first | rfl | omega
  constructor
  · intro hg
    have hp : ∀ p : Cell n, c p ∈ ((spec n (idx p)).1.filterMap id) := by
      intro p
      have := hg ⟨idx p, by rw [specs_length]; have := idx_lt p; omega⟩
      rw [specs_get] at this
      simp only [toG, cellAt_idx, Option.map_some] at this
      simpa using this
    refine ⟨fun p hp0 => ?_, fun p hp0 => ?_, fun p hp0 => ?_, fun p hp0 => ?_⟩ <;>
      have := hp p <;> rw [key] at this
    · rw [if_pos hp0] at this; simpa using this
    · rw [if_neg (by omega), if_pos hp0] at this; simpa using this
    · rw [if_neg (by omega), if_neg (by omega), if_pos hp0] at this; simpa using this
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hp0] at this
      simpa using this
  · rintro ⟨c1, c2, c3, c4⟩ k
    rw [specs_get]
    unfold toG
    cases h : cellAt n k with
    | none => rw [spec_absent _ h]; simp
    | some p =>
      rw [cellAt_some h, key]
      simp only [Option.map_some]
      split_ifs with h1 h2 h3 h4
      · simp [c1 p h1]
      · simp [c2 p h2]
      · simp [c3 p h3]
      · simp [c4 p h4]
      · have := (c p).isLt
        simp only [allC, List.mem_cons, Option.some.injEq, Fin.ext_iff, List.not_mem_nil]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
        omega

open scoped Classical in
lemma count_eq_card (n : ℕ) : (count n : ℤ) =
    ((univ.filter (fun g : Fin (specs n).length → Option (Fin 4) =>
      okFill (specs n) g ∧ runV (some init) (pairs (specs n) g) ≠ none)).card : ℤ) := by
  rw [count, total_eq_wsum, wsum_dpS, v0, wsum_cons]
  simp only [wsum, List.map_nil, List.sum_nil, add_zero, Nat.cast_one, one_mul]
  rw [pull_eq _ (specs_nodup n), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases h1 : okFill (specs n) g
  · cases h : runV (some init) (pairs (specs n) g) <;> simp [h1, h, Fo]
  · simp [h1]

/-- **The honest count equals the automaton count.** -/
theorem a_eq_count (hn : 2 ≤ n) : a n = count n := by
  classical
  have h := count_eq_card n
  have : a n = (univ.filter (fun g : Fin (specs n).length → Option (Fin 4) =>
      okFill (specs n) g ∧ runV (some init) (pairs (specs n) g) ≠ none)).card := by
    unfold a
    refine Finset.card_nbij' toG toC ?_ ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hc ⊢
      refine ⟨(okFill_toG hn c).2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩, ?_⟩
      rw [run_toG]
      unfold alpha
      rw [if_pos ((valid_iff c).2 hc.2.2.2.2)]
      simp
    · intro g hg
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hg ⊢
      have hc := (okFill_toG hn (toC g)).1 (by rw [toG_toC g hg.1]; exact hg.1)
      refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
      apply (valid_iff (toC g)).1
      have := hg.2
      rw [← toG_toC g hg.1, run_toG] at this
      unfold alpha at this
      by_contra hv
      rw [if_neg hv] at this
      exact this rfl
    · intro c _; exact toC_toG c
    · intro g hg
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hg
      exact toG_toC g hg.1
  rw [this]
  exact_mod_cast h.symm

end A165381
