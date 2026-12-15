import Leanproofs.A165374.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

/-!
# A165374: semantics of the automaton

`w : ℕ → Option (Fin 4)` is a cell sequence in sweep order (index `u`; the real cell with
sweep index `t` sits at `u = t + 4`, indices `0..3` are padding; `none` = absent cell).
`R w m` is same-colour reachability inside the prefix `[0, m)`.  `alpha w q` is the honest
abstract state of the prefix `[0, q + 4)`; the main theorem `alpha_succ` (in `Step.lean`)
says that it evolves by `step`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165374

open Relation Finset

variable (w : ℕ → Option (Fin 4))

/-- Grid adjacency of (shifted) sweep indices: horizontal `±1` (not across a row start),
vertical `±4` (not from position `4`). -/
def adjI (u v : ℕ) : Prop :=
  (v = u + 1 ∧ v % 5 ≠ 4) ∨ (u = v + 1 ∧ u % 5 ≠ 4) ∨
  (v = u + 4 ∧ v % 5 ≠ 3) ∨ (u = v + 4 ∧ u % 5 ≠ 3)

/-- Same-colour edge. -/
def E (u v : ℕ) : Prop := adjI u v ∧ w u ≠ none ∧ w u = w v

/-- Same-colour edge inside the prefix `[0, m)`. -/
def Em (m u v : ℕ) : Prop := u < m ∧ v < m ∧ E w u v

/-- Same-colour reachability inside the prefix `[0, m)`. -/
def R (m : ℕ) : ℕ → ℕ → Prop := ReflTransGen (Em w m)

/-- The component of `u` in the prefix `[0, m)` does not meet the last four cells. -/
def dead (m u : ℕ) : Prop := ∀ v, R w m u v → v + 4 < m

def Bad (m : ℕ) : Prop :=
  ∃ u v, u < m ∧ v < m ∧ w u ≠ none ∧ w u = w v ∧ ¬ R w m u v ∧ dead w m u

def Kset (m : ℕ) (a : Fin 4) : Prop := ∃ u < m, w u = some a ∧ dead w m u

open scoped Classical in
/-- Honest abstract data of the prefix `[0, q + 4)` (slots are the cells `q, …, q+3`). -/
noncomputable def ast (q : ℕ) : St :=
  ⟨w q, w (q + 1), w (q + 2), w (q + 3),
    decide (R w (q + 4) q (q + 1)), decide (R w (q + 4) q (q + 2)),
    decide (R w (q + 4) q (q + 3)), decide (R w (q + 4) (q + 1) (q + 2)),
    decide (R w (q + 4) (q + 1) (q + 3)), decide (R w (q + 4) (q + 2) (q + 3)),
    decide (Kset w (q + 4) 0), decide (Kset w (q + 4) 1), decide (Kset w (q + 4) 2),
    decide (Kset w (q + 4) 3)⟩

open scoped Classical in
/-- Honest abstract state of the prefix `[0, q + 4)` (`none` = already invalid). -/
noncomputable def alpha (q : ℕ) : Option St :=
  if ¬ Bad w (q + 4) then some (ast w q) else none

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

lemma E_new {m y : ℕ} (hy : y < m) (h : E w m y) :
    (y + 1 = m ∧ m % 5 ≠ 4) ∨ (y + 4 = m ∧ m % 5 ≠ 3) := by
  have := h.1; unfold adjI at this; omega

/-! ## Notation for one step at `m = q + 4` -/

/-- `u` gets connected to the new cell `q + 4`. -/
def Aat (q u : ℕ) : Prop :=
  (E w (q + 4) (q + 3) ∧ R w (q + 4) u (q + 3)) ∨ (E w (q + 4) q ∧ R w (q + 4) u q)

lemma Aw_iff (q u : ℕ) (hu : u ≠ q + 4) :
    (u = q + 4 ∨ ∃ y < q + 4, E w (q + 4) y ∧ R w (q + 4) u y) ↔ Aat (w := w) q u := by
  unfold Aat
  constructor
  · rintro (h | ⟨y, hy, hE, hR⟩)
    · exact absurd h hu
    · rcases E_new hy hE with h | h
      · have : y = q + 3 := by omega
        subst this; exact Or.inl ⟨hE, hR⟩
      · have : y = q := by omega
        subst this; exact Or.inr ⟨hE, hR⟩
  · rintro (⟨hE, hR⟩ | ⟨hE, hR⟩)
    · exact Or.inr ⟨q + 3, by omega, hE, hR⟩
    · exact Or.inr ⟨q, by omega, hE, hR⟩

lemma R_step (q u v : ℕ) (hu : u ≠ q + 4) (hv : v ≠ q + 4) :
    R w (q + 5) u v ↔ R w (q + 4) u v ∨ (Aat (w := w) q u ∧ Aat (w := w) q v) := by
  rw [show q + 5 = q + 4 + 1 by omega, R_succ, Aw_iff q u hu, Aw_iff q v hv]

lemma R_step_new (q u : ℕ) (hu : u ≠ q + 4) :
    R w (q + 5) u (q + 4) ↔ Aat (w := w) q u := by
  rw [show q + 5 = q + 4 + 1 by omega, R_succ, Aw_iff q u hu]
  constructor
  · rintro (h | ⟨h, _⟩)
    · rcases R_cases h with h | ⟨_, h⟩
      · exact absurd h hu
      · omega
    · exact h
  · intro h; exact Or.inr ⟨h, Or.inl rfl⟩

lemma dead_iff (q : ℕ) : dead w (q + 5) q ↔
    ¬ R w (q + 5) q (q + 1) ∧ ¬ R w (q + 5) q (q + 2) ∧ ¬ R w (q + 5) q (q + 3) ∧
      ¬ R w (q + 5) q (q + 4) := by
  constructor
  · intro h
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> have := h _ h' <;> omega
  · rintro ⟨h1, h2, h3, h4⟩ v hv
    rcases R_cases hv with rfl | ⟨_, hv'⟩
    · omega
    · by_contra hc
      have : v = q ∨ v = q + 1 ∨ v = q + 2 ∨ v = q + 3 ∨ v = q + 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact h1 hv
      · exact h2 hv
      · exact h3 hv
      · exact h4 hv

lemma dead_lt {m u : ℕ} (h : dead w m u) : u + 4 < m := h u (R_refl _ _)

/-- A component dead at `q + 4` stays the same. -/
lemma R_of_dead {q u v : ℕ} (hd : dead w (q + 4) u) :
    R w (q + 5) u v ↔ R w (q + 4) u v := by
  have hu := dead_lt hd
  have hA : ¬ Aat (w := w) q u := by
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> have := hd _ h <;> omega
  by_cases hv : v = q + 4
  · subst hv
    rw [R_step_new q u (by omega)]
    constructor
    · intro h; exact absurd h hA
    · intro h; have := hd _ h; omega
  · rw [R_step q u v (by omega) hv]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact h
      · exact absurd h hA
    · exact Or.inl

lemma dead_succ_of_dead {q u : ℕ} (hd : dead w (q + 4) u) : dead w (q + 5) u := by
  intro v hv
  have := hd v ((R_of_dead hd).1 hv)
  omega

lemma not_dead_new (q : ℕ) : ¬ dead w (q + 5) (q + 4) := by
  intro h; have := dead_lt h; omega

/-- A live old cell that dies at `q + 5` was connected to the slot `q`. -/
lemma dead_succ_cases {q u : ℕ} (hu : u < q + 4) (hd5 : dead w (q + 5) u)
    (hd4 : ¬ dead w (q + 4) u) : R w (q + 4) u q ∧ dead w (q + 5) q := by
  have hR : R w (q + 4) u q := by
    by_contra hRq
    apply hd4
    intro v hv
    by_contra hc
    rcases R_cases hv with rfl | ⟨_, hv'⟩
    · have : u = q ∨ u = q + 1 ∨ u = q + 2 ∨ u = q + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact hRq hv
      all_goals have := hd5 _ (R_refl _ _); omega
    · have : v = q ∨ v = q + 1 ∨ v = q + 2 ∨ v = q + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact hRq hv
      all_goals have := hd5 _ (R_mono (by omega) hv); omega
  refine ⟨hR, fun v hv => hd5 v (R_trans (R_mono (by omega) hR) hv)⟩

/-- A live old cell is connected to a frontier slot. -/
lemma live_cases {q u : ℕ} (hu : u < q + 4) (hd4 : ¬ dead w (q + 4) u) :
    R w (q + 4) u q ∨ R w (q + 4) u (q + 1) ∨ R w (q + 4) u (q + 2) ∨ R w (q + 4) u (q + 3) := by
  by_contra hc
  push_neg at hc
  apply hd4
  intro v hv
  by_contra hv'
  rcases R_cases hv with rfl | ⟨_, hv2⟩
  · have : u = q ∨ u = q + 1 ∨ u = q + 2 ∨ u = q + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact hc.1 hv
    · exact hc.2.1 hv
    · exact hc.2.2.1 hv
    · exact hc.2.2.2 hv
  · have : v = q ∨ v = q + 1 ∨ v = q + 2 ∨ v = q + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact hc.1 hv
    · exact hc.2.1 hv
    · exact hc.2.2.1 hv
    · exact hc.2.2.2 hv

lemma Kset_succ (q : ℕ) (a : Fin 4) : Kset w (q + 5) a ↔
    Kset w (q + 4) a ∨ (w q = some a ∧ dead w (q + 5) q) := by
  constructor
  · rintro ⟨u, hu, hwu, hd⟩
    have hu4 : u < q + 4 := by
      rcases Nat.lt_or_ge u (q + 4) with h | h
      · exact h
      · exfalso; have : u = q + 4 := by omega
        subst this; exact not_dead_new q hd
    by_cases hd4 : dead w (q + 4) u
    · exact Or.inl ⟨u, hu4, hwu, hd4⟩
    · obtain ⟨hR, hdq⟩ := dead_succ_cases hu4 hd hd4
      exact Or.inr ⟨(R_col hR) ▸ hwu, hdq⟩
  · rintro (⟨u, hu, hwu, hd⟩ | ⟨hwq, hd⟩)
    · exact ⟨u, by omega, hwu, dead_succ_of_dead hd⟩
    · exact ⟨q, by omega, hwq, hd⟩

/-- The new-bad conditions. -/
def NewBad (q : ℕ) : Prop :=
  (∃ a, w (q + 4) = some a ∧ Kset w (q + 4) a) ∨
  (dead w (q + 5) q ∧ ∃ a, w q = some a ∧
    (Kset w (q + 4) a ∨ w (q + 1) = some a ∨ w (q + 2) = some a ∨ w (q + 3) = some a ∨
      w (q + 4) = some a))

lemma Bad_succ (q : ℕ) : Bad w (q + 5) ↔ Bad w (q + 4) ∨ NewBad (w := w) q := by
  constructor
  · rintro ⟨u, v, hu, hv, hwu, huv, hR, hd⟩
    have hu4 : u < q + 4 := by
      rcases Nat.lt_or_ge u (q + 4) with h | h
      · exact h
      · exfalso; have : u = q + 4 := by omega
        subst this; exact not_dead_new q hd
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hwu
    by_cases hd4 : dead w (q + 4) u
    · by_cases hv4 : v = q + 4
      · subst hv4
        exact Or.inr (Or.inl ⟨a, huv ▸ ha, u, hu4, ha, hd4⟩)
      · left
        exact ⟨u, v, hu4, by omega, hwu, huv, fun h => hR ((R_of_dead hd4).2 h), hd4⟩
    · obtain ⟨hRu, hdq⟩ := dead_succ_cases hu4 hd hd4
      have hwq : w q = some a := (R_col hRu) ▸ ha
      right; right
      refine ⟨hdq, a, hwq, ?_⟩
      by_cases hv4 : v = q + 4
      · subst hv4; exact Or.inr (Or.inr (Or.inr (Or.inr (huv ▸ ha))))
      · have hv4' : v < q + 4 := by omega
        by_cases hdv : dead w (q + 4) v
        · exact Or.inl ⟨v, hv4', huv ▸ ha, hdv⟩
        · rcases live_cases hv4' hdv with h | h | h | h
          · exact absurd (R_mono (by omega) (R_trans hRu (R_symm h))) hR
          · exact Or.inr (Or.inl ((R_col h) ▸ huv ▸ ha))
          · exact Or.inr (Or.inr (Or.inl ((R_col h) ▸ huv ▸ ha)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((R_col h) ▸ huv ▸ ha))))
  · rintro (⟨u, v, hu, hv, hwu, huv, hR, hd⟩ | ⟨a, hx, u, hu, hwu, hd⟩ |
      ⟨hdq, a, hwq, ⟨u, hu, hwu, hd⟩ | h | h | h | h⟩)
    · exact ⟨u, v, by omega, by omega, hwu, huv, fun h => hR ((R_of_dead hd).1 h),
        dead_succ_of_dead hd⟩
    · refine ⟨u, q + 4, by omega, by omega, by simp [hwu], hwu.trans hx.symm, ?_,
        dead_succ_of_dead hd⟩
      intro h
      have := dead_lt hd
      rcases R_cases ((R_of_dead hd).1 h) with h' | ⟨_, h'⟩ <;> omega
    · refine ⟨u, q, by omega, by omega, by simp [hwu], hwu.trans hwq.symm, ?_,
        dead_succ_of_dead hd⟩
      intro h
      have := hd _ ((R_of_dead hd).1 h)
      omega
    · exact ⟨q, q + 1, by omega, by omega, by simp [hwq], hwq.trans h.symm,
        ((dead_iff q).1 hdq).1, hdq⟩
    · exact ⟨q, q + 2, by omega, by omega, by simp [hwq], hwq.trans h.symm,
        ((dead_iff q).1 hdq).2.1, hdq⟩
    · exact ⟨q, q + 3, by omega, by omega, by simp [hwq], hwq.trans h.symm,
        ((dead_iff q).1 hdq).2.2.1, hdq⟩
    · exact ⟨q, q + 4, by omega, by omega, by simp [hwq], hwq.trans h.symm,
        ((dead_iff q).1 hdq).2.2.2, hdq⟩

end A165374
