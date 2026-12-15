import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Iterate

/-!
# A165374: the cell-by-cell transfer automaton (computational core)

Cells of the slanted `n × 5` array are swept in row-major order: the cell `(i, j)`
(`i < n`, `i ≤ j ≤ i + 4`) has sweep index `t = 5 i + (j - i)`.  When the cell `t` is added,
its left neighbour is the cell `t - 1` (if `t % 5 ≠ 0`) and its upper neighbour is the cell
`t - 4` (if `t % 5 ≠ 4`).  The automaton state describes the last four swept cells (the
frontier slots `0,1,2,3`, oldest first): their colours (`none` = absent cell), which of them
are joined by a same-colour path inside the swept part, and the set `K` of colours that
already own a finished ("dead") component.
-/

namespace A165374

/-- Automaton state. -/
structure St where
  c0 : Option (Fin 4)
  c1 : Option (Fin 4)
  c2 : Option (Fin 4)
  c3 : Option (Fin 4)
  r01 : Bool
  r02 : Bool
  r03 : Bool
  r12 : Bool
  r13 : Bool
  r23 : Bool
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

def init : St :=
  ⟨none, none, none, none, false, false, false, false, false, false, false, false, false, false⟩

/-! The step function, split into named pieces (convenient for the proofs).
`x` is the value of the new cell and `p` its position in its row (`p = t % 5`).
Slot `3` is its left neighbour (if `p ≠ 0`), slot `0` its upper one (if `p ≠ 4`). -/

def eL (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := x.isSome && s.c3 == x && decide (p ≠ 0)
def eU (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := x.isSome && s.c0 == x && decide (p ≠ 4)
/-- slot `i` gets joined to the new cell -/
def A0 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := (eL s x p && s.r03) || eU s x p
def A1 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := (eL s x p && s.r13) || (eU s x p && s.r01)
def A2 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := (eL s x p && s.r23) || (eU s x p && s.r02)
def A3 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := eL s x p || (eU s x p && s.r03)
def p01 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := s.r01 || (A0 s x p && A1 s x p)
def p02 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := s.r02 || (A0 s x p && A2 s x p)
def p03 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := s.r03 || (A0 s x p && A3 s x p)
def p12 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := s.r12 || (A1 s x p && A2 s x p)
def p13 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := s.r13 || (A1 s x p && A3 s x p)
def p23 (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := s.r23 || (A2 s x p && A3 s x p)
/-- the component of slot `0` is finished -/
def dies (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool :=
  s.c0.isSome && !p01 s x p && !p02 s x p && !p03 s x p && !A0 s x p
def xK (s : St) (x : Option (Fin 4)) : Bool :=
  match x with
  | some a => s.getK a
  | none => false
def cK (s : St) : Bool :=
  match s.c0 with
  | some a => s.getK a
  | none => false
def badD (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool :=
  dies s x p && (cK s || s.c1 == s.c0 || s.c2 == s.c0 || s.c3 == s.c0 || x == s.c0)
def cond (s : St) (x : Option (Fin 4)) (p : ℕ) : Bool := xK s x || badD s x p
def nxt (s : St) (x : Option (Fin 4)) (p : ℕ) : St :=
  { c0 := s.c1, c1 := s.c2, c2 := s.c3, c3 := x,
    r01 := p12 s x p, r02 := p13 s x p, r03 := A1 s x p,
    r12 := p23 s x p, r13 := A2 s x p, r23 := A3 s x p,
    k0 := s.k0 || (dies s x p && s.c0 == some 0),
    k1 := s.k1 || (dies s x p && s.c0 == some 1),
    k2 := s.k2 || (dies s x p && s.c0 == some 2),
    k3 := s.k3 || (dies s x p && s.c0 == some 3) }

def step (s : St) (x : Option (Fin 4)) (p : ℕ) : Option St :=
  if cond s x p then none else some (nxt s x p)

/-! ## Vectors of states (association lists with multiplicities)

Each entry caches a numeric key of its state so that lookups compare numbers first (the key
only speeds up the kernel computation; correctness never relies on it). -/

def encC : Option (Fin 4) → ℕ
  | none => 0
  | some a => a.val + 1

def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- Numeric key of a state. -/
def code (s : St) : ℕ :=
  encC s.c0 + 5 * encC s.c1 + 25 * encC s.c2 + 125 * encC s.c3 + 625 * (b2n s.r01 +
    2 * b2n s.r02 + 4 * b2n s.r03 + 8 * b2n s.r12 + 16 * b2n s.r13 + 32 * b2n s.r23 +
    64 * (b2n s.k0 + 2 * b2n s.k1 + 4 * b2n s.k2 + 8 * b2n s.k3))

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

/-- One position: allowed values and the position in the row. -/
abbrev Spec := List (Option (Fin 4)) × ℕ

def adv (sp : Spec) (v : Vec) : Vec :=
  v.foldl (fun acc e => addAll acc (sp.1.map (fun x => (step e.st x sp.2, e.cnt)))) []

def dpS (S : List Spec) (v : Vec) : Vec := S.foldl (fun acc sp => adv sp acc) v

def total (v : Vec) : ℕ := (v.map Ent.cnt).sum

def v0 : Vec := [⟨code init, init, 1⟩]

def allC : List (Option (Fin 4)) := [some 0, some 1, some 2, some 3]

/-- Spec of the cell with sweep index `k` (row `k / 5`, position `k % 5`) for `n` rows;
indices `k ≥ 5 n` are absent padding cells.  Colours `0,1,2,3` stand for the colours
`1,2,3,4` of the OEIS entry. -/
def spec (n k : ℕ) : Spec :=
  (if k < 5 * n then
    (if k / 5 = 0 ∧ k % 5 = 0 then [some 0]
     else if k / 5 = 0 ∧ k % 5 = 4 then [some 1]
     else if k / 5 + 1 = n ∧ k % 5 = 0 then [some 2]
     else if k / 5 + 1 = n ∧ k % 5 = 4 then [some 3]
     else allC)
   else [none], k % 5)

def specs (n : ℕ) : List Spec := (List.range (5 * n + 4)).map (spec n)

def count (n : ℕ) : ℕ := total (dpS (specs n) v0)

/-- a generic row -/
def rowL : List Spec := [(allC, 0), (allC, 1), (allC, 2), (allC, 3), (allC, 4)]
/-- the first row -/
def first : List Spec := (List.range 5).map (spec 2)
/-- the last row and four padding cells -/
def suf : List Spec := (List.range' 5 9).map (spec 2)

/-- state vector after the first row and `k` generic rows -/
def W (k : ℕ) : Vec := (dpS rowL)^[k] (dpS first v0)

end A165374
