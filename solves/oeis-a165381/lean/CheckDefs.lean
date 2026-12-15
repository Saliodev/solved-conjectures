import Leanproofs.A165381.Defs

/-!
# A165381: helpers for the kernel-checked tables

`mkc` decodes the numeric key `code` of a state (used to write the literal tables compactly),
`en` builds a table entry, and `recOK` checks `v1 - 3 v2 + 3 v3 - v4 = 0` entrywise.
-/

set_option linter.style.longLine false

namespace A165381

def decC (x : ℕ) : Option (Fin 4) :=
  if x = 0 then none else some ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Decoding of `code` (used to write the literal tables compactly). -/
def mkc (x : ℕ) : St :=
  let c := x % 125
  let y := x / 125
  let d := y % 64
  let z := y / 64
  let r := z % 8
  let k := z / 8
  ⟨decC (c % 5), decC (c / 5 % 5), decC (c / 25), d % 4, d / 4 % 4, d / 16,
    r % 2 == 1, r / 2 % 2 == 1, r / 4 == 1,
    k % 2 == 1, k / 2 % 2 == 1, k / 4 % 2 == 1, k / 8 == 1⟩

/-- A table entry. -/
def en (x c : ℕ) : Ent := ⟨x, mkc x, c⟩

/-- Pointwise check of `v1 - 3 v2 + 3 v3 - v4 = 0` for vectors with the same state list. -/
def recOK : Vec → Vec → Vec → Vec → Bool
  | [], [], [], [] => true
  | e1 :: v1, e2 :: v2, e3 :: v3, e4 :: v4 =>
      e1.st == e2.st && e2.st == e3.st && e3.st == e4.st &&
        ((e1.cnt : Int) - 3 * e2.cnt + 3 * e3.cnt - e4.cnt == 0) && recOK v1 v2 v3 v4
  | _, _, _, _ => false

end A165381
