import Leanproofs.A165374.Defs

/-!
# A165374: helpers for the kernel-checked tables

`mkc` decodes the numeric key `code` of a state (used to write the literal tables compactly),
`en` builds a table entry, and `rec7` checks entrywise the vector identity
`v1 - 9 v2 + 33 v3 - 63 v4 + 66 v5 - 36 v6 + 8 v7 = 0`
(the coefficients of `(x - 1)^3 (x - 2)^3`).
-/

set_option linter.style.longLine false

namespace A165374

def decC (x : ℕ) : Option (Fin 4) :=
  if x = 0 then none else some ⟨(x - 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Decoding of `code` (used to write the literal tables compactly). -/
def mkc (x : ℕ) : St :=
  let c := x % 625
  let y := x / 625
  let r := y % 64
  let k := y / 64
  ⟨decC (c % 5), decC (c / 5 % 5), decC (c / 25 % 5), decC (c / 125),
    r % 2 == 1, r / 2 % 2 == 1, r / 4 % 2 == 1, r / 8 % 2 == 1, r / 16 % 2 == 1, r / 32 == 1,
    k % 2 == 1, k / 2 % 2 == 1, k / 4 % 2 == 1, k / 8 == 1⟩

/-- A table entry. -/
def en (x c : ℕ) : Ent := ⟨x, mkc x, c⟩

/-- Pointwise check of `v1 - 9 v2 + 33 v3 - 63 v4 + 66 v5 - 36 v6 + 8 v7 = 0` for vectors
with the same state list. -/
def rec7 : Vec → Vec → Vec → Vec → Vec → Vec → Vec → Bool
  | [], [], [], [], [], [], [] => true
  | e1 :: v1, e2 :: v2, e3 :: v3, e4 :: v4, e5 :: v5, e6 :: v6, e7 :: v7 =>
      e1.st == e2.st && e2.st == e3.st && e3.st == e4.st && e4.st == e5.st &&
        e5.st == e6.st && e6.st == e7.st &&
        ((e1.cnt : Int) - 9 * e2.cnt + 33 * e3.cnt - 63 * e4.cnt + 66 * e5.cnt -
          36 * e6.cnt + 8 * e7.cnt == 0) && rec7 v1 v2 v3 v4 v5 v6 v7
  | _, _, _, _, _, _, _ => false

end A165374
