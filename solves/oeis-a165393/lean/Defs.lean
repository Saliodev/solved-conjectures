import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Iterate

/-!
# A165393: the cell-by-cell transfer automaton (computational core)

Cells of the slanted `3 × n` strip are swept in column-major order.  The automaton state
describes the last three swept cells (the "frontier" slots `0,1,2`, oldest first):
their colours (`none` = absent cell), their same-colour degrees so far, which of them are
joined by a same-colour path inside the swept part, and the set `K` of colours that already
own a finished ("dead") component.
-/


namespace A165393

/-- Automaton state. -/
structure St where
  c0 : Option (Fin 4)
  c1 : Option (Fin 4)
  c2 : Option (Fin 4)
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  r01 : Bool
  r02 : Bool
  r12 : Bool
  k0 : Bool
  k1 : Bool
  k2 : Bool
  k3 : Bool
  deriving DecidableEq, Repr

def St.getK (s : St) (a : Fin 4) : Bool :=
  match a with
  | ⟨0, _⟩ => s.k0
  | ⟨1, _⟩ => s.k1
  | ⟨2, _⟩ => s.k2
  | ⟨_ + 3, _⟩ => s.k3

def init : St := ⟨none, none, none, 0, 0, 0, false, false, false, false, false, false, false⟩

def b2n (b : Bool) : ℕ := if b then 1 else 0

/-! The step function, split into named pieces (convenient for the proofs).
`x` is the value of the new cell; `vt` says whether it has an upper neighbour
(i.e. it is not in row 0).  Slot `0` is its left neighbour, slot `2` its upper one. -/

def eL (s : St) (x : Option (Fin 4)) : Bool := x.isSome && s.c0 == x
def eU (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool := vt && x.isSome && s.c2 == x
/-- slot `i` gets joined to the new cell -/
def A0 (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool := eL s x || (eU s x vt && s.r02)
def A1 (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool :=
  (eL s x && s.r01) || (eU s x vt && s.r12)
def A2 (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool := (eL s x && s.r02) || eU s x vt
def p01 (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool := s.r01 || (A0 s x vt && A1 s x vt)
def p02 (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool := s.r02 || (A0 s x vt && A2 s x vt)
def p12 (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool := s.r12 || (A1 s x vt && A2 s x vt)
/-- the component of slot `0` is finished -/
def dies (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool :=
  s.c0.isSome && !p01 s x vt && !p02 s x vt && !A0 s x vt
def xK (s : St) (x : Option (Fin 4)) : Bool :=
  match x with
  | some a => s.getK a
  | none => false
def cK (s : St) : Bool :=
  match s.c0 with
  | some a => s.getK a
  | none => false
def badD (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool :=
  dies s x vt && (cK s || s.c1 == s.c0 || s.c2 == s.c0 || x == s.c0)
def cond (s : St) (x : Option (Fin 4)) (vt : Bool) : Bool :=
  xK s x || badD s x vt || decide (2 < s.d0 + b2n (eL s x)) ||
    decide (2 < s.d2 + b2n (eU s x vt))
def nxt (s : St) (x : Option (Fin 4)) (vt : Bool) : St :=
  { c0 := s.c1, c1 := s.c2, c2 := x,
    d0 := s.d1, d1 := s.d2 + b2n (eU s x vt), d2 := b2n (eL s x) + b2n (eU s x vt),
    r01 := p12 s x vt, r02 := A1 s x vt, r12 := A2 s x vt,
    k0 := s.k0 || (dies s x vt && s.c0 == some 0),
    k1 := s.k1 || (dies s x vt && s.c0 == some 1),
    k2 := s.k2 || (dies s x vt && s.c0 == some 2),
    k3 := s.k3 || (dies s x vt && s.c0 == some 3) }

def step (s : St) (x : Option (Fin 4)) (vt : Bool) : Option St :=
  if cond s x vt then none else some (nxt s x vt)

/-! ## Vectors of states (association lists with multiplicities)

Each entry caches a numeric key of its state so that lookups compare numbers first (the key
only speeds up the kernel computation; correctness never relies on it). -/

def encC : Option (Fin 4) → ℕ
  | none => 0
  | some a => a.val + 1

/-- Numeric key of a state (injective on states with degrees `≤ 2`). -/
def code (s : St) : ℕ :=
  encC s.c0 + 5 * encC s.c1 + 25 * encC s.c2 + 125 * (s.d0 + 3 * s.d1 + 9 * s.d2 +
    27 * (b2n s.r01 + 2 * b2n s.r02 + 4 * b2n s.r12 +
    8 * (b2n s.k0 + 2 * b2n s.k1 + 4 * b2n s.k2 + 8 * b2n s.k3)))

structure Ent where
  key : ℕ
  st : St
  cnt : ℕ
  deriving DecidableEq, Repr

abbrev Vec := List Ent

def addE (s : St) (k c : ℕ) : Vec → Vec
  | [] => [⟨k, s, c⟩]
  | e :: v => if e.key = k ∧ e.st = s then ⟨e.key, e.st, e.cnt + c⟩ :: v else e :: addE s k c v

def addAll (v : Vec) (l : List (Option St × ℕ)) : Vec :=
  l.foldl (fun acc p => match p.1 with
    | some s => addE s (code s) p.2 acc
    | none => acc) v

/-- One position: allowed values and the vertical flag. -/
abbrev Spec := List (Option (Fin 4)) × Bool

def adv (sp : Spec) (v : Vec) : Vec :=
  v.foldl (fun acc e => addAll acc (sp.1.map (fun x => (step e.st x sp.2, e.cnt)))) []

def dpS (S : List Spec) (v : Vec) : Vec := S.foldl (fun acc sp => adv sp acc) v

def total (v : Vec) : ℕ := (v.map Ent.cnt).sum

def v0 : Vec := [⟨code init, init, 1⟩]

def allC : List (Option (Fin 4)) := [some 0, some 1, some 2, some 3]

/-- Spec of the cell with sweep index `k` (column `k / 3`, row `k % 3`) for width `n`.
Colours `0,1,2,3` stand for the colours `1,2,3,4` of the OEIS entry. -/
def spec (n k : ℕ) : Spec :=
  let i := k % 3
  let j := k / 3
  (if i ≤ j ∧ j < i + n then
    (if i = 0 ∧ j = 0 then [some 0]
     else if i = 0 ∧ j + 1 = n then [some 1]
     else if i = 2 ∧ j = 2 then [some 2]
     else if i = 2 ∧ j = n + 1 then [some 3]
     else allC)
   else [none], decide (i ≠ 0))

def specs (n : ℕ) : List Spec := (List.range (3 * (n + 3))).map (spec n)

def count (n : ℕ) : ℕ := total (dpS (specs n) v0)

def col : List Spec := [(allC, false), (allC, true), (allC, true)]
def pre : List Spec := (List.range 9).map (spec 4)
def suf : List Spec := (List.range' 9 12).map (spec 4)
def sufA : List Spec := (List.range' 9 3).map (spec 4)
def sufB : List Spec := (List.range' 12 3).map (spec 4)
def sufC : List Spec := (List.range' 15 3).map (spec 4)
def sufD : List Spec := (List.range' 18 3).map (spec 4)

def W (k : ℕ) : Vec := (dpS col)^[k] (dpS pre v0)

end A165393
