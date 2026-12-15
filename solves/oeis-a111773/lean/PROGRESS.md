# A111773 Lean formalization: progress

Status: **DONE**. It compiles with no `sorry` and no `native_decide`.

## Files
- `Main.lean`, which is a copy of WSL `~/leanproofs/Leanproofs/A111773/Main.lean` (module `Leanproofs.A111773.Main`)
- `Axioms.lean`, which is a copy of `~/leanproofs/Leanproofs/A111773/Axioms.lean` and contains the `#print axioms` checks
- `build.sh` copies `Main.lean` into WSL and runs `lake build Leanproofs.A111773.Main`
- `ax.sh` runs `Axioms.lean`

## Statements
```lean
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun op : Fin n → Fin n → Fin n =>
    (∀ x, op x x = x) ∧ (∀ x y, op x y = op y x) ∧
    ∀ x y z w, op (op x y) (op z w) = op (op x z) (op y w))).card

theorem A111773 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : a p % p = 1
theorem a_one : a 1 = 1 := by decide
theorem a_two : a 2 = 2 := by decide
```
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all three theorems.

`a 3 = 10` was not proved. A `decide +kernel` attempt went over a 2.5 GB memory cap, so it was dropped.

## Proof as formalized (simpler than the balanced-product argument in NOTES.md)
1. **Transport.** `natCard_valid_congr` shows the count is invariant under any equivalence `α ≃ β`. `ZMod.finEquiv` then moves the count from `Fin p` to `ZMod p`.
2. **Counting.** `T op x y = op (x-1) (y-1) + 1` preserves validity and satisfies `T^[p] = id`. Mathlib's `Equiv.Perm.card_fixedPoints_modEq` then gives `#valid ≡ #Fix(T) (mod p)`.
3. **Fixed points are translation invariant.** A fixed point satisfies `m (x+t) (y+t) = m x y + t` for all `t`.
4. **Cancellation (`cancel`).** Mediality and idempotence give `a*y = a*y' → (a*b)*y = (a*b)*y'` (`ker_mono`).
   - Pick `b` with `s = 0*b ≠ 0`. Translation gives `a*(a+b) = a+s`, so the kernel of `a*_` lies inside the kernel of `(a+s)*_`.
   - Iterating, it lies inside the kernel of `c*_` for every `c`.
   - So `u = u*u = u*v = v*u = v*v = v`.
5. **Midpoint (`eq_mid`).** Let `h x = 0*x`, which is bijective, and `x ⊕ y = h⁻¹(x*y)`. This operation is commutative with unit 0, medial, and hence associative.
   - Let `ρ x = σ₁⁻¹(x+1)`, where `σ₁ x = x ⊕ 1`. Then `ρ` is a `*`-automorphism with `ρ 0 = 0`, so it is `⊕`-additive.
   - By induction `ρ^[n] x ⊕ n = x + n`, so `ρ^[p] = id`.
   - Counting fixed points mod p (the same Mathlib lemma) gives `ρ = id`. So `⊕ = +`, `x*y = h(x+y)` and `h(w+w) = w`, which means `x*y = (x+y)/2`.
6. **The midpoint table.** It is valid and `T`-fixed (this needs `(2 : ZMod p) ≠ 0`, i.e. `p ≠ 2`), so `#Fix(T) = 1`.
