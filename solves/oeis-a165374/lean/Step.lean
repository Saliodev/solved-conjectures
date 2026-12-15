import Leanproofs.A165374.Sem

/-!
# A165374: the automaton computes the honest abstract state

Main result: `alpha_succ`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165374

open Relation Finset

open scoped Classical

variable {w : ℕ → Option (Fin 4)} (q : ℕ)

local notation "S" => ast w q
local notation "X" => w (q + 4)
local notation "P" => q % 5

lemma bool_eq {b : Bool} {Q : Prop} [Decidable Q] (h : b = true ↔ Q) : b = decide Q := by
  cases b <;> simp_all

@[simp] lemma ast_c0 : (ast w q).c0 = w q := rfl
@[simp] lemma ast_c1 : (ast w q).c1 = w (q + 1) := rfl
@[simp] lemma ast_c2 : (ast w q).c2 = w (q + 2) := rfl
@[simp] lemma ast_c3 : (ast w q).c3 = w (q + 3) := rfl
@[simp] lemma ast_r01 : (ast w q).r01 = decide (R w (q + 4) q (q + 1)) := rfl
@[simp] lemma ast_r02 : (ast w q).r02 = decide (R w (q + 4) q (q + 2)) := rfl
@[simp] lemma ast_r03 : (ast w q).r03 = decide (R w (q + 4) q (q + 3)) := rfl
@[simp] lemma ast_r12 : (ast w q).r12 = decide (R w (q + 4) (q + 1) (q + 2)) := rfl
@[simp] lemma ast_r13 : (ast w q).r13 = decide (R w (q + 4) (q + 1) (q + 3)) := rfl
@[simp] lemma ast_r23 : (ast w q).r23 = decide (R w (q + 4) (q + 2) (q + 3)) := rfl
@[simp] lemma ast_k0 : (ast w q).k0 = decide (Kset w (q + 4) 0) := rfl
@[simp] lemma ast_k1 : (ast w q).k1 = decide (Kset w (q + 4) 1) := rfl
@[simp] lemma ast_k2 : (ast w q).k2 = decide (Kset w (q + 4) 2) := rfl
@[simp] lemma ast_k3 : (ast w q).k3 = decide (Kset w (q + 4) 3) := rfl

lemma L_eL : eL S X P = decide (E w (q + 4) (q + 3)) := by
  apply bool_eq
  have hadj : adjI (q + 4) (q + 3) ↔ q % 5 ≠ 0 := by unfold adjI; omega
  simp only [eL, ast_c3, Bool.and_eq_true, Option.isSome_iff_ne_none, beq_iff_eq, E,
    decide_eq_true_eq, hadj]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h2, h0, h1.symm⟩
  · rintro ⟨h2, h0, h1⟩; exact ⟨⟨h0, h1.symm⟩, h2⟩

lemma L_eU : eU S X P = decide (E w (q + 4) q) := by
  apply bool_eq
  have hadj : adjI (q + 4) q ↔ q % 5 ≠ 4 := by unfold adjI; omega
  simp only [eU, ast_c0, Bool.and_eq_true, Option.isSome_iff_ne_none, beq_iff_eq, E,
    decide_eq_true_eq, hadj]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h2, h0, h1.symm⟩
  · rintro ⟨h2, h0, h1⟩; exact ⟨⟨h0, h1.symm⟩, h2⟩

lemma L_A0 : A0 S X P = decide (Aat (w := w) q q) := by
  apply bool_eq
  simp only [A0, L_eL, L_eU, ast_r03, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Aat]
  have := R_refl (w := w) (q + 4) q
  tauto

lemma L_A1 : A1 S X P = decide (Aat (w := w) q (q + 1)) := by
  apply bool_eq
  simp only [A1, L_eL, L_eU, ast_r01, ast_r13, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Aat]
  have h1 : R w (q + 4) q (q + 1) ↔ R w (q + 4) (q + 1) q := ⟨R_symm, R_symm⟩
  rw [h1]

lemma L_A2 : A2 S X P = decide (Aat (w := w) q (q + 2)) := by
  apply bool_eq
  simp only [A2, L_eL, L_eU, ast_r02, ast_r23, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Aat]
  have h1 : R w (q + 4) q (q + 2) ↔ R w (q + 4) (q + 2) q := ⟨R_symm, R_symm⟩
  rw [h1]

lemma L_A3 : A3 S X P = decide (Aat (w := w) q (q + 3)) := by
  apply bool_eq
  simp only [A3, L_eL, L_eU, ast_r03, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Aat]
  have h1 : R w (q + 4) q (q + 3) ↔ R w (q + 4) (q + 3) q := ⟨R_symm, R_symm⟩
  have := R_refl (w := w) (q + 4) (q + 3)
  rw [h1]; tauto

lemma L_p01 : p01 S X P = decide (R w (q + 5) q (q + 1)) := by
  apply bool_eq
  rw [R_step q q (q + 1) (by omega) (by omega)]
  simp only [p01, L_A0, L_A1, ast_r01, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p02 : p02 S X P = decide (R w (q + 5) q (q + 2)) := by
  apply bool_eq
  rw [R_step q q (q + 2) (by omega) (by omega)]
  simp only [p02, L_A0, L_A2, ast_r02, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p03 : p03 S X P = decide (R w (q + 5) q (q + 3)) := by
  apply bool_eq
  rw [R_step q q (q + 3) (by omega) (by omega)]
  simp only [p03, L_A0, L_A3, ast_r03, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p12 : p12 S X P = decide (R w (q + 5) (q + 1) (q + 2)) := by
  apply bool_eq
  rw [R_step q (q + 1) (q + 2) (by omega) (by omega)]
  simp only [p12, L_A1, L_A2, ast_r12, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p13 : p13 S X P = decide (R w (q + 5) (q + 1) (q + 3)) := by
  apply bool_eq
  rw [R_step q (q + 1) (q + 3) (by omega) (by omega)]
  simp only [p13, L_A1, L_A3, ast_r13, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p23 : p23 S X P = decide (R w (q + 5) (q + 2) (q + 3)) := by
  apply bool_eq
  rw [R_step q (q + 2) (q + 3) (by omega) (by omega)]
  simp only [p23, L_A2, L_A3, ast_r23, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_A1' : A1 S X P = decide (R w (q + 5) (q + 1) (q + 4)) := by
  rw [L_A1]; exact decide_eq_decide.2 (R_step_new q (q + 1) (by omega)).symm

lemma L_A2' : A2 S X P = decide (R w (q + 5) (q + 2) (q + 4)) := by
  rw [L_A2]; exact decide_eq_decide.2 (R_step_new q (q + 2) (by omega)).symm

lemma L_A3' : A3 S X P = decide (R w (q + 5) (q + 3) (q + 4)) := by
  rw [L_A3]; exact decide_eq_decide.2 (R_step_new q (q + 3) (by omega)).symm

lemma L_dies : dies S X P = decide (w q ≠ none ∧ dead w (q + 5) q) := by
  apply bool_eq
  rw [dead_iff]
  simp only [dies, L_p01, L_p02, L_p03, L_A0, ast_c0, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Option.isSome_iff_ne_none]
  rw [← R_step_new q q (by omega)]
  tauto

lemma getK_ast (a : Fin 4) : (ast w q).getK a = decide (Kset w (q + 4) a) := by
  rcases a with ⟨_ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

lemma L_xK : xK S X = decide (∃ a, w (q + 4) = some a ∧ Kset w (q + 4) a) := by
  unfold xK
  cases h : w (q + 4) with
  | none => simp
  | some a => show (ast w q).getK a = _; rw [getK_ast]; simp

lemma L_cK : cK S = decide (∃ a, w q = some a ∧ Kset w (q + 4) a) := by
  unfold cK
  show (match w q with | some a => (ast w q).getK a | none => false) = _
  cases h : w q with
  | none => simp
  | some a => show (ast w q).getK a = _; rw [getK_ast]; simp

lemma L_badD : badD S X P = decide (dead w (q + 5) q ∧ ∃ a, w q = some a ∧
    (Kset w (q + 4) a ∨ w (q + 1) = some a ∨ w (q + 2) = some a ∨ w (q + 3) = some a ∨
      w (q + 4) = some a)) := by
  apply bool_eq
  simp only [badD, L_dies, L_cK, ast_c0, ast_c1, ast_c2, ast_c3, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, hd⟩, h⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
    refine ⟨hd, a, ha, ?_⟩
    rcases h with (((⟨b, hb, hK⟩ | h) | h) | h) | h
    · rw [ha] at hb; cases hb; exact Or.inl hK
    · exact Or.inr (Or.inl (h.trans ha))
    · exact Or.inr (Or.inr (Or.inl (h.trans ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans ha))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans ha))))
  · rintro ⟨hd, a, ha, h⟩
    refine ⟨⟨by simp [ha], hd⟩, ?_⟩
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a, ha, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (h.trans ha.symm))))
    · exact Or.inl (Or.inl (Or.inr (h.trans ha.symm)))
    · exact Or.inl (Or.inr (h.trans ha.symm))
    · exact Or.inr (h.trans ha.symm)

lemma L_cond (hv : ¬ Bad w (q + 4)) : cond S X P = decide (Bad w (q + 5)) := by
  apply bool_eq
  rw [Bad_succ]
  simp only [cond, L_xK, L_badD, Bool.or_eq_true, decide_eq_true_eq, NewBad]
  constructor
  · rintro h; exact Or.inr h
  · rintro (h | h)
    · exact absurd h hv
    · exact h

lemma L_nxt : nxt S X P = ast w (q + 1) := by
  unfold nxt
  rw [L_p12, L_p13, L_p23, L_A1', L_A2', L_A3', L_dies]
  simp only [ast_c0, ast_c1, ast_c2, ast_c3, ast_k0, ast_k1, ast_k2, ast_k3]
  unfold ast
  rw [show q + 1 + 4 = q + 5 from rfl, show q + 1 + 1 = q + 2 from rfl,
    show q + 1 + 2 = q + 3 from rfl, show q + 1 + 3 = q + 4 from rfl]
  congr 1
  all_goals
    apply bool_eq
    rw [Kset_succ]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro (h | ⟨⟨_, h1⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h2, h1⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨by simp [h1], h2⟩, h1⟩

/-- **The automaton computes the honest abstract state.** -/
theorem alpha_succ : alpha w (q + 1) =
    (alpha w q).bind (fun s => step s (w (q + 4)) (q % 5)) := by
  unfold alpha
  rw [show q + 1 + 4 = q + 5 from rfl]
  by_cases hv : ¬ Bad w (q + 4)
  · rw [if_pos hv, Option.bind_some, step, L_cond q hv, L_nxt q]
    by_cases h5 : Bad w (q + 5)
    · rw [if_neg (not_not.2 h5)]; simp [h5]
    · rw [if_pos h5]; simp [h5]
  · rw [if_neg hv, Option.bind_none, if_neg]
    intro h5; apply h5
    exact (Bad_succ q).2 (Or.inl (not_not.1 hv))

end A165374
