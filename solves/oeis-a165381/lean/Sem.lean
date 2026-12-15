import Leanproofs.A165381.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

/-!
# A165381: semantics of the automaton

`w : ℕ → Option (Fin 4)` is a cell sequence in sweep order (index `u`; the real cell with
sweep index `t` sits at `u = t + 3`, indices `0,1,2` are padding; `none` = absent cell).  `R w m` is same-colour reachability inside the prefix
`[0, m)`.  `alpha w p` is the honest abstract state of the prefix `[0, p + 3)`; the main
theorem `alpha_succ` says that it evolves by `step`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165381

open Relation Finset

variable (w : ℕ → Option (Fin 4))

/-- Grid adjacency of (shifted) sweep indices: horizontal `±1` (not across a row start),
vertical `±3` (not from position `3`). -/
def adjI (u v : ℕ) : Prop :=
  (v = u + 1 ∧ v % 4 ≠ 3) ∨ (u = v + 1 ∧ u % 4 ≠ 3) ∨ (v = u + 3 ∧ v % 4 ≠ 2) ∨ (u = v + 3 ∧ u % 4 ≠ 2)

/-- Same-colour edge. -/
def E (u v : ℕ) : Prop := adjI u v ∧ w u ≠ none ∧ w u = w v

/-- Same-colour edge inside the prefix `[0, m)`. -/
def Em (m u v : ℕ) : Prop := u < m ∧ v < m ∧ E w u v

/-- Same-colour reachability inside the prefix `[0, m)`. -/
def R (m : ℕ) : ℕ → ℕ → Prop := ReflTransGen (Em w m)

open scoped Classical in
/-- Number of same-colour neighbours of `u` inside the prefix `[0, m)`. -/
noncomputable def pdeg (m u : ℕ) : ℕ := ((range m).filter (fun y => E w u y)).card

def DegOK (m : ℕ) : Prop := ∀ u < m, pdeg w m u ≤ 3

/-- The component of `u` in the prefix `[0, m)` does not meet the last three cells. -/
def dead (m u : ℕ) : Prop := ∀ v, R w m u v → v + 3 < m

def Bad (m : ℕ) : Prop :=
  ∃ u v, u < m ∧ v < m ∧ w u ≠ none ∧ w u = w v ∧ ¬ R w m u v ∧ dead w m u

def Kset (m : ℕ) (a : Fin 4) : Prop := ∃ u < m, w u = some a ∧ dead w m u

open scoped Classical in
/-- Honest abstract data of the prefix `[0, p + 3)` (slots are the cells `p, p+1, p+2`). -/
noncomputable def ast (p : ℕ) : St :=
  ⟨w p, w (p + 1), w (p + 2),
    pdeg w (p + 3) p, pdeg w (p + 3) (p + 1), pdeg w (p + 3) (p + 2),
    decide (R w (p + 3) p (p + 1)), decide (R w (p + 3) p (p + 2)),
    decide (R w (p + 3) (p + 1) (p + 2)),
    decide (Kset w (p + 3) 0), decide (Kset w (p + 3) 1), decide (Kset w (p + 3) 2),
    decide (Kset w (p + 3) 3)⟩

open scoped Classical in
/-- Honest abstract state of the prefix `[0, p + 3)` (`none` = already invalid). -/
noncomputable def alpha (p : ℕ) : Option St :=
  if DegOK w (p + 3) ∧ ¬ Bad w (p + 3) then some (ast w p) else none

/-! ## Basic facts -/

variable {w}

open scoped Classical

lemma adjI_symm {u v : ℕ} (h : adjI u v) : adjI v u := by
  unfold adjI at *; omega

lemma adjI_irrefl (u : ℕ) : ¬ adjI u u := by
  unfold adjI; omega

lemma E_symm {u v : ℕ} (h : E w u v) : E w v u :=
  ⟨adjI_symm h.1, h.2.2 ▸ h.2.1, h.2.2.symm⟩

lemma E_irrefl (u : ℕ) : ¬ E w u u := fun h => adjI_irrefl u h.1

lemma Em_symm {m u v : ℕ} (h : Em w m u v) : Em w m v u := ⟨h.2.1, h.1, E_symm h.2.2⟩

lemma R_symm {m u v : ℕ} (h : R w m u v) : R w m v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (Em_symm hbc) ih

lemma R_trans {m u v x : ℕ} (h1 : R w m u v) (h2 : R w m v x) : R w m u x :=
  ReflTransGen.trans h1 h2

lemma R_refl (m u : ℕ) : R w m u u := ReflTransGen.refl

lemma R_cases {m u v : ℕ} (h : R w m u v) : u = v ∨ (u < m ∧ v < m) := by
  induction h with
  | refl => left; rfl
  | tail _ hbc ih =>
    right
    rcases ih with rfl | ⟨h1, _⟩
    · exact ⟨hbc.1, hbc.2.1⟩
    · exact ⟨h1, hbc.2.1⟩

lemma R_col {m u v : ℕ} (h : R w m u v) : w u = w v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.2.2.2.2

lemma R_some {m u v : ℕ} (h : R w m u v) : u = v ∨ w v ≠ none := by
  induction h with
  | refl => left; rfl
  | tail _ hbc _ => right; rw [← hbc.2.2.2.2]; exact hbc.2.2.2.1

lemma R_mono {m m' u v : ℕ} (hm : m ≤ m') (h : R w m u v) : R w m' u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨by have := hbc.1; omega, by have := hbc.2.1; omega, hbc.2.2⟩

lemma R_lt {m u v : ℕ} (h : R w m u v) (huv : u ≠ v) : u < m ∧ v < m := by
  rcases R_cases h with h | h
  · exact absurd h huv
  · exact h

/-- Adding the vertex `m`. -/
lemma R_succ (m u v : ℕ) : R w (m + 1) u v ↔ R w m u v ∨
    ((u = m ∨ ∃ y < m, E w m y ∧ R w m u y) ∧ (v = m ∨ ∃ y < m, E w m y ∧ R w m v y)) := by
  constructor
  · intro h
    induction h with
    | refl => left; exact R_refl _ _
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hc, hE⟩ := hbc
      by_cases hb' : b < m
      · by_cases hc' : c < m
        · have hbc' : R w m b c := ReflTransGen.single ⟨hb', hc', hE⟩
          rcases ih with ih | ⟨hu, hv⟩
          · left; exact R_trans ih hbc'
          · right
            refine ⟨hu, ?_⟩
            rcases hv with rfl | ⟨y, hy, hEy, hRy⟩
            · omega
            · exact Or.inr ⟨y, hy, hEy, R_trans (R_symm hbc') hRy⟩
        · have hcm : c = m := by omega
          subst hcm
          right
          refine ⟨?_, Or.inl rfl⟩
          rcases ih with ih | ⟨hu, _⟩
          · exact Or.inr ⟨b, hb', E_symm hE, ih⟩
          · exact hu
      · have hbm : b = m := by omega
        subst hbm
        have hc' : c < b := by
          rcases Nat.lt_or_ge c b with h | h
          · exact h
          · exact absurd (show c = b by omega ▸ hE) (E_irrefl b)
        right
        rcases ih with ih | ⟨hu, _⟩
        · rcases R_cases ih with rfl | ⟨_, h⟩
          · exact ⟨Or.inl rfl, Or.inr ⟨c, hc', hE, R_refl _ _⟩⟩
          · omega
        · exact ⟨hu, Or.inr ⟨c, hc', hE, R_refl _ _⟩⟩
  · have key : ∀ x, (x = m ∨ ∃ y < m, E w m y ∧ R w m x y) → R w (m + 1) x m := by
      rintro x (rfl | ⟨y, hy, hEy, hRy⟩)
      · exact R_refl _ _
      · exact ReflTransGen.tail (R_mono (by omega) hRy) ⟨by omega, by omega, E_symm hEy⟩
    rintro (h | ⟨hu, hv⟩)
    · exact R_mono (by omega) h
    · exact R_trans (key u hu) (R_symm (key v hv))

/-! ## Degrees -/

lemma pdeg_succ (m u : ℕ) : pdeg w (m + 1) u = pdeg w m u + b2n (decide (E w u m)) := by
  classical
  unfold pdeg
  rw [range_add_one, filter_insert]
  by_cases h : E w u m
  · rw [if_pos h, card_insert_of_notMem (by simp)]
    simp [b2n, h]
  · rw [if_neg h]; simp [b2n, h]

lemma pdeg_le_succ (m u : ℕ) : pdeg w m u ≤ pdeg w (m + 1) u := by
  rw [pdeg_succ]; omega

lemma E_new {m y : ℕ} (hy : y < m) (h : E w m y) : (y + 3 = m ∧ m % 4 ≠ 2) ∨ (y + 1 = m ∧ m % 4 ≠ 3) := by
  have := h.1; unfold adjI at this; omega

lemma E_new' {m y : ℕ} (hy : y < m) (h : E w y m) : (y + 3 = m ∧ m % 4 ≠ 2) ∨ (y + 1 = m ∧ m % 4 ≠ 3) :=
  E_new hy (E_symm h)

lemma pdeg_new (p : ℕ) : pdeg w (p + 3) (p + 3) =
    b2n (decide (E w (p + 3) p)) + b2n (decide (E w (p + 3) (p + 2))) := by
  classical
  unfold pdeg
  have : (range (p + 3)).filter (fun y => E w (p + 3) y) =
      ({p, p + 2} : Finset ℕ).filter (fun y => E w (p + 3) y) := by
    ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hy, hE⟩
      refine ⟨?_, hE⟩
      rcases E_new hy hE with h | h <;> omega
    · rintro ⟨hy, hE⟩; exact ⟨by omega, hE⟩
  rw [this, filter_insert, filter_singleton]
  by_cases h1 : E w (p + 3) p <;> by_cases h2 : E w (p + 3) (p + 2) <;>
    simp [h1, h2, b2n]

/-! ## Notation for one step at `m = p + 3` -/

/-- `u` gets connected to the new cell `p + 3`. -/
def Aat (p u : ℕ) : Prop :=
  (E w (p + 3) p ∧ R w (p + 3) u p) ∨ (E w (p + 3) (p + 2) ∧ R w (p + 3) u (p + 2))

lemma Aw_iff (p u : ℕ) (hu : u ≠ p + 3) :
    (u = p + 3 ∨ ∃ y < p + 3, E w (p + 3) y ∧ R w (p + 3) u y) ↔ Aat (w := w) p u := by
  unfold Aat
  constructor
  · rintro (h | ⟨y, hy, hE, hR⟩)
    · exact absurd h hu
    · rcases E_new hy hE with h | h
      · have : y = p := by omega
        subst this; exact Or.inl ⟨hE, hR⟩
      · have : y = p + 2 := by omega
        subst this; exact Or.inr ⟨hE, hR⟩
  · rintro (⟨hE, hR⟩ | ⟨hE, hR⟩)
    · exact Or.inr ⟨p, by omega, hE, hR⟩
    · exact Or.inr ⟨p + 2, by omega, hE, hR⟩

lemma R_step (p u v : ℕ) (hu : u ≠ p + 3) (hv : v ≠ p + 3) :
    R w (p + 4) u v ↔ R w (p + 3) u v ∨ (Aat (w := w) p u ∧ Aat (w := w) p v) := by
  rw [show p + 4 = p + 3 + 1 by omega, R_succ, Aw_iff p u hu, Aw_iff p v hv]

lemma R_step_new (p u : ℕ) (hu : u ≠ p + 3) :
    R w (p + 4) u (p + 3) ↔ Aat (w := w) p u := by
  rw [show p + 4 = p + 3 + 1 by omega, R_succ, Aw_iff p u hu]
  constructor
  · rintro (h | ⟨h, _⟩)
    · rcases R_cases h with h | ⟨_, h⟩
      · exact absurd h hu
      · omega
    · exact h
  · intro h; exact Or.inr ⟨h, Or.inl rfl⟩

lemma dead_iff (p : ℕ) : dead w (p + 4) p ↔
    ¬ R w (p + 4) p (p + 1) ∧ ¬ R w (p + 4) p (p + 2) ∧ ¬ R w (p + 4) p (p + 3) := by
  constructor
  · intro h
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> have := h _ h' <;> omega
  · rintro ⟨h1, h2, h3⟩ v hv
    rcases R_cases hv with rfl | ⟨_, hv'⟩
    · omega
    · by_contra hc
      have : v = p ∨ v = p + 1 ∨ v = p + 2 ∨ v = p + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · omega
      · exact h1 hv
      · exact h2 hv
      · exact h3 hv

lemma dead_lt {m u : ℕ} (h : dead w m u) : u + 3 < m := h u (R_refl _ _)

/-- A component dead at `p + 3` stays the same. -/
lemma R_of_dead {p u v : ℕ} (hd : dead w (p + 3) u) :
    R w (p + 4) u v ↔ R w (p + 3) u v := by
  have hu := dead_lt hd
  have hA : ¬ Aat (w := w) p u := by
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> have := hd _ h <;> omega
  by_cases hv : v = p + 3
  · subst hv
    rw [R_step_new p u (by omega)]
    constructor
    · intro h; exact absurd h hA
    · intro h; have := hd _ h; omega
  · rw [R_step p u v (by omega) hv]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h hA
    · exact Or.inl

lemma dead_succ_of_dead {p u : ℕ} (hd : dead w (p + 3) u) : dead w (p + 4) u := by
  intro v hv
  have := hd v ((R_of_dead hd).1 hv)
  omega

lemma not_dead_new (p : ℕ) : ¬ dead w (p + 4) (p + 3) := by
  intro h; have := dead_lt h; omega

/-- A live old cell that dies at `p + 4` was connected to the slot `p`. -/
lemma dead_succ_cases {p u : ℕ} (hu : u < p + 3) (hd4 : dead w (p + 4) u)
    (hd3 : ¬ dead w (p + 3) u) : R w (p + 3) u p ∧ dead w (p + 4) p := by
  have hR : R w (p + 3) u p := by
    by_contra hRp
    apply hd3
    intro v hv
    by_contra hc
    rcases R_cases hv with rfl | ⟨_, hv'⟩
    · have : u = p ∨ u = p + 1 ∨ u = p + 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact hRp hv
      · have := hd4 _ (R_refl _ _); omega
      · have := hd4 _ (R_refl _ _); omega
    · have : v = p ∨ v = p + 1 ∨ v = p + 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact hRp hv
      · have := hd4 _ (R_mono (by omega) hv); omega
      · have := hd4 _ (R_mono (by omega) hv); omega
  refine ⟨hR, fun v hv => hd4 v (R_trans (R_mono (by omega) hR) hv)⟩

/-- A live old cell is connected to a frontier slot. -/
lemma live_cases {p u : ℕ} (hu : u < p + 3) (hd3 : ¬ dead w (p + 3) u) :
    R w (p + 3) u p ∨ R w (p + 3) u (p + 1) ∨ R w (p + 3) u (p + 2) := by
  by_contra hc
  push_neg at hc
  apply hd3
  intro v hv
  by_contra hv'
  rcases R_cases hv with rfl | ⟨_, hv2⟩
  · have : u = p ∨ u = p + 1 ∨ u = p + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hc.1 hv
    · exact hc.2.1 hv
    · exact hc.2.2 hv
  · have : v = p ∨ v = p + 1 ∨ v = p + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hc.1 hv
    · exact hc.2.1 hv
    · exact hc.2.2 hv

lemma Kset_succ (p : ℕ) (a : Fin 4) : Kset w (p + 4) a ↔
    Kset w (p + 3) a ∨ (w p = some a ∧ dead w (p + 4) p) := by
  constructor
  · rintro ⟨u, hu, hwu, hd⟩
    have hu3 : u < p + 3 := by
      rcases Nat.lt_or_ge u (p + 3) with h | h
      · exact h
      · exfalso; have : u = p + 3 := by omega
        subst this; exact not_dead_new p hd
    by_cases hd3 : dead w (p + 3) u
    · exact Or.inl ⟨u, hu3, hwu, hd3⟩
    · obtain ⟨hR, hdp⟩ := dead_succ_cases hu3 hd hd3
      exact Or.inr ⟨(R_col hR) ▸ hwu, hdp⟩
  · rintro (⟨u, hu, hwu, hd⟩ | ⟨hwp, hd⟩)
    · exact ⟨u, by omega, hwu, dead_succ_of_dead hd⟩
    · exact ⟨p, by omega, hwp, hd⟩

/-- The new-bad conditions. -/
def NewBad (p : ℕ) : Prop :=
  (∃ a, w (p + 3) = some a ∧ Kset w (p + 3) a) ∨
  (dead w (p + 4) p ∧ ∃ a, w p = some a ∧
    (Kset w (p + 3) a ∨ w (p + 1) = some a ∨ w (p + 2) = some a ∨ w (p + 3) = some a))

lemma Bad_succ (p : ℕ) : Bad w (p + 4) ↔ Bad w (p + 3) ∨ NewBad (w := w) p := by
  constructor
  · rintro ⟨u, v, hu, hv, hwu, huv, hR, hd⟩
    have hu3 : u < p + 3 := by
      rcases Nat.lt_or_ge u (p + 3) with h | h
      · exact h
      · exfalso; have : u = p + 3 := by omega
        subst this; exact not_dead_new p hd
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hwu
    by_cases hd3 : dead w (p + 3) u
    · by_cases hv3 : v = p + 3
      · subst hv3
        exact Or.inr (Or.inl ⟨a, huv ▸ ha, u, hu3, ha, hd3⟩)
      · left
        exact ⟨u, v, hu3, by omega, hwu, huv, fun h => hR ((R_of_dead hd3).2 h), hd3⟩
    · obtain ⟨hRu, hdp⟩ := dead_succ_cases hu3 hd hd3
      have hwp : w p = some a := (R_col hRu) ▸ ha
      right; right
      refine ⟨hdp, a, hwp, ?_⟩
      by_cases hv3 : v = p + 3
      · subst hv3; exact Or.inr (Or.inr (Or.inr (huv ▸ ha)))
      · have hv3' : v < p + 3 := by omega
        by_cases hdv : dead w (p + 3) v
        · exact Or.inl ⟨v, hv3', huv ▸ ha, hdv⟩
        · rcases live_cases hv3' hdv with h | h | h
          · exact absurd (R_mono (by omega) (R_trans hRu (R_symm h))) hR
          · exact Or.inr (Or.inl ((R_col h) ▸ huv ▸ ha))
          · exact Or.inr (Or.inr (Or.inl ((R_col h) ▸ huv ▸ ha)))
  · rintro (⟨u, v, hu, hv, hwu, huv, hR, hd⟩ | ⟨a, hx, u, hu, hwu, hd⟩ |
      ⟨hdp, a, hwp, ⟨u, hu, hwu, hd⟩ | h | h | h⟩)
    · exact ⟨u, v, by omega, by omega, hwu, huv, fun h => hR ((R_of_dead hd).1 h),
        dead_succ_of_dead hd⟩
    · refine ⟨u, p + 3, by omega, by omega, by simp [hwu], hwu.trans hx.symm, ?_,
        dead_succ_of_dead hd⟩
      intro h
      have := dead_lt hd
      rcases R_cases ((R_of_dead hd).1 h) with h' | ⟨_, h'⟩ <;> omega
    · refine ⟨u, p, by omega, by omega, by simp [hwu], hwu.trans hwp.symm, ?_,
        dead_succ_of_dead hd⟩
      intro h
      have := hd _ ((R_of_dead hd).1 h)
      omega
    · exact ⟨p, p + 1, by omega, by omega, by simp [hwp], hwp.trans h.symm,
        ((dead_iff p).1 hdp).1, hdp⟩
    · exact ⟨p, p + 2, by omega, by omega, by simp [hwp], hwp.trans h.symm,
        ((dead_iff p).1 hdp).2.1, hdp⟩
    · exact ⟨p, p + 3, by omega, by omega, by simp [hwp], hwp.trans h.symm,
        ((dead_iff p).1 hdp).2.2, hdp⟩

lemma E_far {p u : ℕ} (hu : u < p + 3) (h1 : u ≠ p) (h2 : u ≠ p + 2) : ¬ E w u (p + 3) := by
  intro h
  rcases E_new' hu h with h | h <;> omega

lemma pdeg4_1 (p : ℕ) : pdeg w (p + 4) (p + 1) = pdeg w (p + 3) (p + 1) := by
  have e1 : ¬ E w (p + 1) (p + 3) := fun h => by have := h.1; unfold adjI at this; omega
  rw [pdeg_succ (p + 3) (p + 1)]; simp [e1, b2n]

lemma pdeg4_2 (p : ℕ) : pdeg w (p + 4) (p + 2) =
    pdeg w (p + 3) (p + 2) + b2n (decide (E w (p + 3) (p + 2))) := by
  rw [pdeg_succ (p + 3) (p + 2)]
  congr 2
  exact decide_eq_decide.2 ⟨E_symm, E_symm⟩

lemma pdeg4_3 (p : ℕ) : pdeg w (p + 4) (p + 3) =
    b2n (decide (E w (p + 3) p)) + b2n (decide (E w (p + 3) (p + 2))) := by
  rw [pdeg_succ (p + 3) (p + 3), pdeg_new]; simp [E_irrefl, b2n]

lemma DegOK_succ (p : ℕ) : DegOK w (p + 4) ↔ DegOK w (p + 3) ∧
    pdeg w (p + 3) p + b2n (decide (E w (p + 3) p)) ≤ 3 ∧
    pdeg w (p + 3) (p + 2) + b2n (decide (E w (p + 3) (p + 2))) ≤ 3 := by
  have e0 : pdeg w (p + 4) p = pdeg w (p + 3) p + b2n (decide (E w (p + 3) p)) := by
    rw [pdeg_succ]
    congr 2
    exact decide_eq_decide.2 ⟨E_symm, E_symm⟩
  have e2 : pdeg w (p + 4) (p + 2) =
      pdeg w (p + 3) (p + 2) + b2n (decide (E w (p + 3) (p + 2))) := by
    rw [pdeg_succ]
    congr 2
    exact decide_eq_decide.2 ⟨E_symm, E_symm⟩
  constructor
  · intro h
    refine ⟨fun u hu => le_trans (pdeg_le_succ _ _) (h u (by omega)), ?_, ?_⟩
    · rw [← e0]; exact h p (by omega)
    · rw [← e2]; exact h (p + 2) (by omega)
  · rintro ⟨h, h0, h2⟩ u hu
    by_cases hu3 : u = p + 3
    · subst hu3
      rw [pdeg_succ, pdeg_new]
      simp [E_irrefl, b2n]
      split_ifs <;> omega
    by_cases hp : u = p
    · subst hp; rw [e0]; exact h0
    by_cases hp2 : u = p + 2
    · subst hp2; rw [e2]; exact h2
    rw [pdeg_succ]
    simp [E_far (show u < p + 3 by omega) hp hp2, b2n]
    exact h u (by omega)

end A165381
