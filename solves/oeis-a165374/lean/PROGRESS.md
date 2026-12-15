# A165374 Lean formalization: progress log

Goal: `a(n) = 8 a(n-1) - 25 a(n-2) + 38 a(n-3) - 28 a(n-4) + 8 a(n-5)` for `n ≥ 11`
(OEIS A165374), with an honest Finset-card definition of `a`. This adapts the finished
A165393 formalization (`targets/a165393/lean`).

## Route

Cell-by-cell sweep in row-major order. The cell `(i, j)` has sweep index `t = 5 i + (j - i)`.
When the cell `t` is added:
- its left neighbour is `t - 1` (if `t % 5 ≠ 0`);
- its upper neighbour is `t - 4` (if `t % 5 ≠ 4`);
- the cell `t - 4` then has no future neighbours.

State (`St`): the colours of the last 4 cells, the 6 "joined in the prefix" bits, and the set
`K` of colours that own a finished component. There are no degree fields, unlike A165393.
Four absent padding cells come before and after the array, so that at the end every component
is finished and the "bad" test is exactly the connectivity of each colour class.
`mirror.py` is an exact Python mirror of the Lean automaton. It matches the b-file for
n = 2..31 and was used to plan the checks.

Recurrence proof: `W k` is the state vector after the first row and `k` generic rows.
- The kernel checks one vector identity:
  `W10 - 9 W9 + 33 W8 - 63 W7 + 66 W6 - 36 W5 + 8 W4 = 0`, i.e. `(E-1)^3 (E-2)^3`.
  Linearity of the transfer then propagates it to all `k ≥ 4`.
- Hence the residual `r(n)` of the order-5 recurrence satisfies `r(n) = r(n-1)` for `n ≥ 12`,
  because `(x-1)^3 (x-2)^3 = (x-1) (x^5 - 8x^4 + 25x^3 - 38x^2 + 28x - 8)`.
- `r(11) = 0` follows from the kernel-checked values a(6..11).

The vector identity does not hold one row earlier: the order-5 vector residual is a nonzero
constant vector on 4 states from k = 4 on, and r(10) = 128.

## Files (module `Leanproofs.A165374.*`, built in WSL ~/leanproofs)

- `Defs.lean`: the automaton `step`, vectors `Vec`, `dpS`, `spec n k`, `specs n`, `count n`,
  `rowL`, `first`, `suf`, `W k`.
- `Sem.lean`: the index world (`adjI`, `E`, `R` = ReflTransGen of same-colour edges in a prefix,
  `dead`, `Bad`, `Kset`, the honest abstract state `ast`/`alpha`). Key lemmas: `R_succ`,
  `R_step`, `dead_iff`, `Kset_succ`, `Bad_succ`.
- `Step.lean`: **`alpha_succ`**: `alpha w (q+1) = (alpha w q).bind (step · (w (q+4)) (q % 5))`.
- `Count.lean`: `wsum`, `pull`, `wsum_dpS`, `pull_eq` (same as A165393, with position flags in ℕ).
- `Bridge.lean`: the honest definition `a n` (`Cell n` subtype of `Fin n × Fin (n+4)`,
  `SimpleGraph.Reachable` on the same-colour grid graph, Finset card), and
  **`a_eq_count : 2 ≤ n → a n = count n`**.
- `CheckDefs.lean`: `mkc` (decode of numeric state keys), `en`, the checker `rec7`.
- `Data1.lean`, `Data2.lean`: literal state vectors `W0l..W10l` and the per-cell intermediate
  vectors `Mk_pl`. `Gen.lean` generates them; it is run with `lake env lean` and writes the
  files directly.
- `Check1.lean` (rows 0-4) and `Check2.lean` (rows 5-9): one `decide +kernel` per cell step.
- `Check3.lean`: suffix values a(2), a(3), a(6..11), and the vector identity `hRec`.
- `Main.lean`:
  - `specs_split` and `count_eq_W`;
  - `W0e..W10e` and `rec7_wsum`;
  - `W_rec`, the vector recurrence propagated by linearity;
  - `count_rec6`, `res_succ`, `res_11`, `res_zero`;
  - the final theorems and `#print axioms`.
- `build.sh`: copies the sources and builds with an RSS watchdog at 5.5 GB. `chk.sh` elaborates
  a single file. `mirror.py`: the Python mirror.

## Final theorems (namespace `A165374`)

- `a_eq_count (hn : 2 ≤ n) : a n = count n`
- `alpha_succ`: the transfer lemma
- `a_two : a 2 = 105`, `a_three : a 3 = 1622`
- `A165374_rec (n) (hn : 11 ≤ n) : (a n : ℤ) = 8 * a (n - 1) - 25 * a (n - 2) + 38 * a (n - 3) - 28 * a (n - 4) + 8 * a (n - 5)`
- `A165374_rec_nat (n) (hn : 11 ≤ n) : a n + 25 * a (n - 2) + 28 * a (n - 4) = 8 * a (n - 1) + 38 * a (n - 3) + 8 * a (n - 5)`

Rebuild: `bash build.sh Main` from WSL. It copies the sources to `~/leanproofs/Leanproofs/A165374`.

## Log
- Defs/Sem/Step/Count/Bridge compiled with no sorry (Bridge needed one small fix).
- Main was first elaborated against sorry stub tables in a temporary file, which was then deleted.
- Full build `lake build Leanproofs.A165374.Main` succeeds. Check1 took 811 s and Check2 1006 s (one cell step per decide, peak RSS about 3.7 GB, no watchdog kills). Check3 took 94 s and Main 25 s.
- No sorry, no native_decide, no axioms declared.
- `#print axioms` for A165374_rec, A165374_rec_nat, a_two, a_three, a_eq_count and alpha_succ gives [propext, Classical.choice, Quot.sound].  **DONE.**
