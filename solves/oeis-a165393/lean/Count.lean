import Leanproofs.A165393.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A165393: counting through the state vectors

`wsum v F` is the weighted sum of a state vector.  `pull S F` is the backward transfer of a
weight function along a list of position specs; `wsum_dpS` relates it to the forward
computation `dpS`, and `pull_eq` gives its combinatorial meaning (a sum over all fillings).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace A165393

open Finset

/-- Run the automaton along a list of (value, vertical flag) pairs. -/
def runV : Option St → List (Option (Fin 4) × Bool) → Option St
  | o, [] => o
  | o, (x, b) :: l => runV (o.bind (fun s => step s x b)) l

lemma runV_none (l : List (Option (Fin 4) × Bool)) : runV none l = none := by
  induction l with
  | nil => rfl
  | cons q l ih => obtain ⟨x, b⟩ := q; exact ih

lemma runV_append (o : Option St) (l1 l2 : List (Option (Fin 4) × Bool)) :
    runV o (l1 ++ l2) = runV (runV o l1) l2 := by
  induction l1 generalizing o with
  | nil => rfl
  | cons q l ih => obtain ⟨x, b⟩ := q; exact ih _

def Fo (F : St → ℤ) : Option St → ℤ
  | none => 0
  | some s => F s

def wsum (v : Vec) (F : St → ℤ) : ℤ := (v.map (fun e => (e.cnt : ℤ) * F e.st)).sum

lemma wsum_cons (q : Ent) (v : Vec) (F : St → ℤ) :
    wsum (q :: v) F = (q.cnt : ℤ) * F q.st + wsum v F := by
  simp [wsum]

lemma wsum_addE (s : St) (k c : ℕ) (v : Vec) (F : St → ℤ) :
    wsum (addE s k c v) F = wsum v F + (c : ℤ) * F s := by
  induction v with
  | nil => simp [addE, wsum]
  | cons q v ih =>
    obtain ⟨k', t, d⟩ := q
    unfold addE
    split_ifs with h
    · obtain ⟨_, h⟩ := h
      subst h; simp [wsum_cons]; ring
    · rw [wsum_cons, wsum_cons, ih]; ring

lemma wsum_addAll (v : Vec) (l : List (Option St × ℕ)) (F : St → ℤ) :
    wsum (addAll v l) F = wsum v F + (l.map (fun q => (q.2 : ℤ) * Fo F q.1)).sum := by
  induction l generalizing v with
  | nil => simp [addAll]
  | cons q l ih =>
    obtain ⟨o, c⟩ := q
    simp only [addAll, List.foldl_cons] at ih ⊢
    rw [ih]
    cases o with
    | none => simp [Fo]
    | some s => simp only [wsum_addE, Fo, List.map_cons, List.sum_cons]; ring

/-- Backward transfer of a weight function. -/
def pull : List Spec → (St → ℤ) → (St → ℤ)
  | [], F => F
  | sp :: S, F => fun s => (sp.1.map (fun x => Fo (pull S F) (step s x sp.2))).sum

lemma wsum_adv (sp : Spec) (v : Vec) (F : St → ℤ) :
    wsum (adv sp v) F = wsum v (fun s => (sp.1.map (fun x => Fo F (step s x sp.2))).sum) := by
  have key : ∀ (acc : Vec), wsum (v.foldl (fun acc e =>
      addAll acc (sp.1.map (fun x => (step e.st x sp.2, e.cnt)))) acc) F =
      wsum acc F + wsum v (fun s => (sp.1.map (fun x => Fo F (step s x sp.2))).sum) := by
    induction v with
    | nil => intro acc; simp [wsum]
    | cons q v ih =>
      intro acc
      rw [List.foldl_cons, ih, wsum_addAll, wsum_cons]
      simp only [List.map_map, Function.comp_def]
      rw [List.sum_map_mul_left]
      ring
  unfold adv
  rw [key]; simp [wsum]

lemma wsum_dpS (S : List Spec) (v : Vec) (F : St → ℤ) :
    wsum (dpS S v) F = wsum v (pull S F) := by
  induction S generalizing v with
  | nil => rfl
  | cons sp S ih =>
    show wsum (dpS S (adv sp v)) F = _
    rw [ih, wsum_adv]
    rfl

lemma dpS_append (S1 S2 : List Spec) (v : Vec) : dpS (S1 ++ S2) v = dpS S2 (dpS S1 v) := by
  simp [dpS, List.foldl_append]

lemma dpS_rep (S : List Spec) (k : ℕ) (v : Vec) :
    dpS (List.replicate k S).flatten v = (dpS S)^[k] v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, dpS_append, ih, Function.iterate_succ_apply]

lemma total_eq_wsum (v : Vec) : (total v : ℤ) = wsum v (fun _ => 1) := by
  induction v with
  | nil => simp [total, wsum]
  | cons q v ih =>
    rw [wsum_cons, ← ih]; simp [total]

/-! ## Combinatorial meaning of `pull` -/

/-- Admissible fillings of the positions of `S`. -/
def okFill (S : List Spec) (g : Fin S.length → Option (Fin 4)) : Prop :=
  ∀ i, g i ∈ (S.get i).1

def pairs (S : List Spec) (g : Fin S.length → Option (Fin 4)) : List (Option (Fin 4) × Bool) :=
  List.ofFn (fun i => (g i, (S.get i).2))

lemma sum_list_nodup {β : Type*} [Fintype β] [DecidableEq β] (L : List β) (hL : L.Nodup)
    (f : β → ℤ) : ∑ x, (if x ∈ L then f x else 0) = (L.map f).sum := by
  rw [← List.sum_toFinset f hL, ← Finset.sum_filter]
  congr 1; ext x; simp

lemma sum_cons_fun {k : ℕ} (P : Option (Fin 4) → (Fin k → Option (Fin 4)) → ℤ) :
    ∑ g : Fin (k + 1) → Option (Fin 4), P (g 0) (Fin.tail g) =
      ∑ x, ∑ u : Fin k → Option (Fin 4), P x u := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Option (Fin 4))).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

open scoped Classical in
lemma pull_eq (S : List Spec) (hS : ∀ sp ∈ S, sp.1.Nodup) (F : St → ℤ) (s : St) :
    pull S F s = ∑ g : Fin S.length → Option (Fin 4),
      if okFill S g then Fo F (runV (some s) (pairs S g)) else 0 := by
  induction S generalizing s with
  | nil =>
    simp [pull, okFill, pairs, runV, Fo]
  | cons sp S ih =>
    have hS' : ∀ sp ∈ S, sp.1.Nodup := fun sp h => hS sp (List.mem_cons_of_mem _ h)
    have h0 : sp.1.Nodup := hS sp (List.mem_cons_self)
    show (sp.1.map (fun x => Fo (pull S F) (step s x sp.2))).sum =
      ∑ g : Fin (S.length + 1) → Option (Fin 4),
        (if okFill (sp :: S) g then Fo F (runV (some s) (pairs (sp :: S) g)) else 0)
    have hsplit : ∀ g : Fin (S.length + 1) → Option (Fin 4),
        (if okFill (sp :: S) g then Fo F (runV (some s) (pairs (sp :: S) g)) else 0) =
        (fun x u => if x ∈ sp.1 then
          (if okFill S u then Fo F (runV ((some s).bind (fun t => step t x sp.2)) (pairs S u))
            else 0) else 0) (g 0) (Fin.tail g) := by
      intro g
      have hok : okFill (sp :: S) g ↔ g 0 ∈ sp.1 ∧ okFill S (Fin.tail g) := by
        unfold okFill
        change (∀ i : Fin (S.length + 1), g i ∈ ((sp :: S).get i).1) ↔ _
        rw [Fin.forall_fin_succ]
        rfl
      have hp : pairs (sp :: S) g = (g 0, sp.2) :: pairs S (Fin.tail g) := by
        unfold pairs
        change List.ofFn (fun i : Fin (S.length + 1) => (g i, ((sp :: S).get i).2)) = _
        rw [List.ofFn_succ]
        rfl
      simp only [hok, hp, runV]
      split_ifs <;> tauto
    rw [Finset.sum_congr rfl (fun g _ => hsplit g)]
    rw [sum_cons_fun (fun x u => if x ∈ sp.1 then
          (if okFill S u then Fo F (runV ((some s).bind (fun t => step t x sp.2)) (pairs S u))
            else 0) else 0)]
    rw [← sum_list_nodup _ h0]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hx
    · cases h : step s x sp.2 with
      | none =>
        simp [Fo, Option.bind, h, runV_none]
      | some t =>
        show pull S F t = _
        rw [ih hS' t, Option.bind_some, h]
    · simp

end A165393
