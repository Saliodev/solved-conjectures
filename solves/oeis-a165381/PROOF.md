# OEIS A165381: proof that a(n) = 400n² − 2160n + 3268 for n ≥ 6

**Source.** OEIS [A165381](https://oeis.org/A165381), R. H. Hardin, Sept. 2009: "Empirical: a(n)=3*a(n-1)-3*a(n-2)+a(n-3) for n>=9". In Feb. 2018 Colin Barker conjectured a closed form and a generating function.

a(n) counts the slanted n×4 arrays, with row i occupying columns i..i+3, filled with 1..4 such that:
- each value forms one connected region under horizontal and vertical adjacency;
- the corners are fixed: 1 upper left, 2 upper right, 3 lower left, 4 lower right;
- no cell has more than 3 neighbours with its own value.

**Theorem.** a(n) = 400n² − 2160n + 3268 for every n ≥ 6. Hence:
- a(n) = 3a(n−1) − 3a(n−2) + a(n−3) for n ≥ 9;
- the g.f. is x²(37 + 174x + 268x² + 249x³ + 58x⁴ + 13x⁵ + x⁶)/(1−x)³.

Both starting points are sharp: a(5) = 2467 while the formula gives 2468, and the recurrence residual at n = 8 is 1.

## Proof (transfer matrix)
1. **Sweep.** Visit the cells row by row. A cell's left neighbour is 1 step back in this order and its upper neighbour is 3 steps back. After a cell is added, the cell 3 steps back has no future neighbours.
2. **States.** A state records:
   - the colours of the last 3 cells and their same-colour degrees so far;
   - which of those cells are already joined through earlier cells;
   - the set of colours whose region has closed.

   A colouring is rejected when:
   - some cell gets more than 3 same-colour neighbours;
   - a closed colour reappears;
   - a component leaves the window while another component of its colour remains.

   After this, partial colourings with the same state have the same completions.
3. **Linearity.** a(n) = u Mⁿ⁻² v, where M is the operator of one generic row on a closed set of 283 states (ours, unminimised).
4. **Finite check.** The residual r(n) = a(n) − 3a(n−1) + 3a(n−2) − a(n−3) equals u Mⁿ⁻⁹ w for a fixed vector w, so it satisfies a linear recurrence of order at most 283. Exact computation gives r(9) = … = r(291) = 0, so r ≡ 0 for n ≥ 9.
5. **Closed form.** a(6), a(7), a(8) = 4708, 7748, 11588 agree with the quadratic, and quadratics have zero third differences. Induction then gives the closed form for all n ≥ 6. ∎

## Verification
- `check.py`, independent of the GPT scripts:
  - its transfer counts equal the OEIS b-file for n = 2..99;
  - r(n) = 0 for n = 9..399, and r(8) = 1;
  - the closed form holds for n = 6..399;
  - the g.f. numerator is exactly Barker's.
- `brute.py`: a direct union-find with a degree check gives 37 (n = 2) and 285 (n = 3), as in OEIS.
- **Lean 4** (`lean/`, entry point `Main.lean`):
  - main theorems: `A165381_formula`, `A165381_formula_nat`, `A165381_rec`, `A165381_rec_nat`, `a_two`, `a_three`, and `a_eq_count` (honest count = automaton count);
  - the kernel checks the vector identity W₉ − 3W₈ + 3W₇ − W₆ = 0 and the values a(6..10);
  - axioms: propext, Classical.choice, Quot.sound only;
  - build: `lean/build.sh Main` (about 10 min, under 3.5 GB of memory).

## Credit and novelty
- The proof was found by an OpenAI GPT model. Claude checked it independently and wrote the Lean formalization.
- **Literature check:**
  - the OEIS entry and its history still say "Empirical" and "Conjectures";
  - web and arXiv searches found nothing;
  - the Epoch AI "OEIS Open" benchmark lists (arXiv 2608.11941) do not contain this sequence;
  - GitHub code search was not done.
