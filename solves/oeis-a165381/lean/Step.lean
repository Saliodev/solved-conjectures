import Leanproofs.A165381.Sem

/-!
# A165381: the automaton computes the honest abstract state

Main result: `alpha_succ`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165381

open Relation Finset

open scoped Classical

variable {w : ℕ → Option (Fin 4)} (p : ℕ)

local notation "S" => ast w p
local notation "X" => w (p + 3)
local notation "P" => p % 4

lemma bool_eq {b : Bool} {Q : Prop} [Decidable Q] (h : b = true ↔ Q) : b = decide Q := by
  cases b <;> simp_all

@[simp] lemma ast_c0 : (ast w p).c0 = w p := rfl
@[simp] lemma ast_c1 : (ast w p).c1 = w (p + 1) := rfl
@[simp] lemma ast_c2 : (ast w p).c2 = w (p + 2) := rfl
@[simp] lemma ast_d0 : (ast w p).d0 = pdeg w (p + 3) p := rfl
@[simp] lemma ast_d1 : (ast w p).d1 = pdeg w (p + 3) (p + 1) := rfl
@[simp] lemma ast_d2 : (ast w p).d2 = pdeg w (p + 3) (p + 2) := rfl
@[simp] lemma ast_r01 : (ast w p).r01 = decide (R w (p + 3) p (p + 1)) := rfl
@[simp] lemma ast_r02 : (ast w p).r02 = decide (R w (p + 3) p (p + 2)) := rfl
@[simp] lemma ast_r12 : (ast w p).r12 = decide (R w (p + 3) (p + 1) (p + 2)) := rfl
@[simp] lemma ast_k0 : (ast w p).k0 = decide (Kset w (p + 3) 0) := rfl
@[simp] lemma ast_k1 : (ast w p).k1 = decide (Kset w (p + 3) 1) := rfl
@[simp] lemma ast_k2 : (ast w p).k2 = decide (Kset w (p + 3) 2) := rfl
@[simp] lemma ast_k3 : (ast w p).k3 = decide (Kset w (p + 3) 3) := rfl

lemma L_eL : e0 S X P = decide (E w (p + 3) p) := by
  apply bool_eq
  have hadj : adjI (p + 3) p ↔ p % 4 ≠ 3 := by unfold adjI; omega
  simp only [e0, ast_c0, Bool.and_eq_true, Option.isSome_iff_ne_none, beq_iff_eq, E,
    decide_eq_true_eq, hadj]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h2, h0, h1.symm⟩
  · rintro ⟨h2, h0, h1⟩; exact ⟨⟨h0, h1.symm⟩, h2⟩

lemma L_eU : e2 S X P = decide (E w (p + 3) (p + 2)) := by
  apply bool_eq
  have hadj : adjI (p + 3) (p + 2) ↔ p % 4 ≠ 0 := by unfold adjI; omega
  simp only [e2, ast_c2, Bool.and_eq_true, Option.isSome_iff_ne_none, beq_iff_eq, E,
    decide_eq_true_eq, hadj]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h2, h0, h1.symm⟩
  · rintro ⟨h2, h0, h1⟩; exact ⟨⟨h0, h1.symm⟩, h2⟩

lemma L_A0 : A0 S X P = decide (Aat (w := w) p p) := by
  apply bool_eq
  simp only [A0, L_eL, L_eU, ast_r02, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Aat]
  have := R_refl (w := w) (p + 3) p
  tauto

lemma L_A1 : A1 S X P = decide (Aat (w := w) p (p + 1)) := by
  apply bool_eq
  simp only [A1, L_eL, L_eU, ast_r01, ast_r12, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Aat]
  have h1 : R w (p + 3) p (p + 1) ↔ R w (p + 3) (p + 1) p := ⟨R_symm, R_symm⟩
  rw [h1]

lemma L_A2 : A2 S X P = decide (Aat (w := w) p (p + 2)) := by
  apply bool_eq
  simp only [A2, L_eL, L_eU, ast_r02, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Aat]
  have h1 : R w (p + 3) p (p + 2) ↔ R w (p + 3) (p + 2) p := ⟨R_symm, R_symm⟩
  have := R_refl (w := w) (p + 3) (p + 2)
  rw [h1]; tauto

lemma L_p01 : p01 S X P = decide (R w (p + 4) p (p + 1)) := by
  apply bool_eq
  rw [R_step p p (p + 1) (by omega) (by omega)]
  simp only [p01, L_A0, L_A1, ast_r01, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p02 : p02 S X P = decide (R w (p + 4) p (p + 2)) := by
  apply bool_eq
  rw [R_step p p (p + 2) (by omega) (by omega)]
  simp only [p02, L_A0, L_A2, ast_r02, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_p12 : p12 S X P = decide (R w (p + 4) (p + 1) (p + 2)) := by
  apply bool_eq
  rw [R_step p (p + 1) (p + 2) (by omega) (by omega)]
  simp only [p12, L_A1, L_A2, ast_r12, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma L_A1' : A1 S X P = decide (R w (p + 4) (p + 1) (p + 3)) := by
  rw [L_A1]; exact decide_eq_decide.2 (R_step_new p (p + 1) (by omega)).symm

lemma L_A2' : A2 S X P = decide (R w (p + 4) (p + 2) (p + 3)) := by
  rw [L_A2]; exact decide_eq_decide.2 (R_step_new p (p + 2) (by omega)).symm

lemma L_dies : dies S X P = decide (w p ≠ none ∧ dead w (p + 4) p) := by
  apply bool_eq
  rw [dead_iff]
  simp only [dies, L_p01, L_p02, L_A0, ast_c0, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Option.isSome_iff_ne_none]
  rw [← R_step_new p p (by omega)]
  tauto

lemma getK_ast (a : Fin 4) : (ast w p).getK a = decide (Kset w (p + 3) a) := by
  rcases a with ⟨_ | _ | _ | _ | k, hk⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

lemma L_xK : xK S X = decide (∃ a, w (p + 3) = some a ∧ Kset w (p + 3) a) := by
  unfold xK
  cases h : w (p + 3) with
  | none => simp
  | some a => show (ast w p).getK a = _; rw [getK_ast]; simp

lemma L_cK : cK S = decide (∃ a, w p = some a ∧ Kset w (p + 3) a) := by
  unfold cK
  show (match w p with | some a => (ast w p).getK a | none => false) = _
  cases h : w p with
  | none => simp
  | some a => show (ast w p).getK a = _; rw [getK_ast]; simp

lemma L_badD : badD S X P = decide (dead w (p + 4) p ∧ ∃ a, w p = some a ∧
    (Kset w (p + 3) a ∨ w (p + 1) = some a ∨ w (p + 2) = some a ∨ w (p + 3) = some a)) := by
  apply bool_eq
  simp only [badD, L_dies, L_cK, ast_c0, ast_c1, ast_c2, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hne, hd⟩, h⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
    refine ⟨hd, a, ha, ?_⟩
    rcases h with ((⟨b, hb, hK⟩ | h) | h) | h
    · rw [ha] at hb; cases hb; exact Or.inl hK
    · exact Or.inr (Or.inl (h.trans ha))
    · exact Or.inr (Or.inr (Or.inl (h.trans ha)))
    · exact Or.inr (Or.inr (Or.inr (h.trans ha)))
  · rintro ⟨hd, a, ha, h⟩
    refine ⟨⟨by simp [ha], hd⟩, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨a, ha, h⟩))
    · exact Or.inl (Or.inl (Or.inr (h.trans ha.symm)))
    · exact Or.inl (Or.inr (h.trans ha.symm))
    · exact Or.inr (h.trans ha.symm)

lemma L_cond (hv : DegOK w (p + 3) ∧ ¬ Bad w (p + 3)) :
    cond S X P = decide (¬ (DegOK w (p + 4) ∧ ¬ Bad w (p + 4))) := by
  apply bool_eq
  rw [DegOK_succ, Bad_succ]
  simp only [cond, L_xK, L_badD, L_eL, L_eU, ast_d0, ast_d2, Bool.or_eq_true,
    decide_eq_true_eq, NewBad]
  have h1 := hv.1; have h2 := hv.2
  simp only [not_and_or, not_not, not_le]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | h | h) | h | h | h)
    · exact absurd h1 h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact absurd h h2
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))

lemma L_nxt : nxt S X P = ast w (p + 1) := by
  unfold nxt
  rw [L_eL, L_eU, L_p12, L_A1', L_A2', L_dies]
  simp only [ast_c0, ast_c1, ast_c2, ast_d1, ast_d2, ast_k0, ast_k1, ast_k2, ast_k3]
  unfold ast
  rw [show p + 1 + 3 = p + 4 from rfl, show p + 1 + 1 = p + 2 from rfl,
    show p + 1 + 2 = p + 3 from rfl, pdeg4_1, pdeg4_2, pdeg4_3]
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
theorem alpha_succ : alpha w (p + 1) =
    (alpha w p).bind (fun s => step s (w (p + 3)) (p % 4)) := by
  unfold alpha
  rw [show p + 1 + 3 = p + 4 from rfl]
  by_cases hv : DegOK w (p + 3) ∧ ¬ Bad w (p + 3)
  · rw [if_pos hv, Option.bind_some, step, L_cond p hv, L_nxt p]
    by_cases h4 : DegOK w (p + 4) ∧ ¬ Bad w (p + 4)
    · rw [if_pos h4]; simp [h4]
    · rw [if_neg h4]; simp [h4]
  · rw [if_neg hv, Option.bind_none, if_neg]
    intro h4; apply hv
    exact ⟨((DegOK_succ p).1 h4.1).1, fun hb => h4.2 ((Bad_succ p).2 (Or.inl hb))⟩

end A165381
