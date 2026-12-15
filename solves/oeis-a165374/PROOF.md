# OEIS A165374: proof of the empirical recurrence

**Source.** OEIS [A165374](https://oeis.org/A165374), R. H. Hardin, Sept. 2009: "Empirical: a(n) = 8*a(n-1) - 25*a(n-2) + 38*a(n-3) - 28*a(n-4) + 8*a(n-5) for n>=11".

a(n) counts slanted n×5 arrays (row i occupies columns i..i+4) filled with 1..4 such that:
- each value forms one connected region under horizontal and vertical adjacency;
- the corners are fixed: 1 upper left, 2 upper right, 3 lower left, 4 lower right.

**Theorem.** For every n ≥ 11,
a(n) = 8a(n−1) − 25a(n−2) + 38a(n−3) − 28a(n−4) + 8a(n−5).

The starting index is sharp: the residual at n = 10 is 128. Consequently, Barker's empirical generating function x²P(x)/((1−x)²(1−2x)³) holds, with P(x) = 105 + 782x + 1609x² + 4620x³ + 2932x⁴ − 3008x⁵ + 3104x⁶ + 1344x⁷ + 128x⁸.

## Proof (transfer matrix)
1. **Sweep.** Visit the cells row by row. In the slanted grid, the left neighbour of a cell is 1 step back in this order and its upper neighbour is 4 steps back. Once a cell is added, the cell 4 steps back has no future neighbours.

2. **States.** A state records three things:
   - the colours of the last 4 cells;
   - which of those cells are already joined through earlier cells;
   - the set of colours whose region has closed.

3. **Pruning.** When a component leaves the window, it can never grow again. So a colouring is rejected if:
   - another component of the same colour is still in the window; or
   - a closed colour reappears.

   After this pruning, partial colourings with the same state have the same completions.

4. **Linearity.** For n ≥ 2, a(n) = u Mⁿ⁻² v, where M is the operator of one full generic row. The reachable states form a set of 319 states (ours, unminimised) that is closed under M.

5. **Finite check.** The residual r(n) = a(n) − 8a(n−1) + 25a(n−2) − 38a(n−3) + 28a(n−4) − 8a(n−5) equals u Mⁿ⁻¹¹ w for a fixed vector w. Hence it satisfies a linear recurrence of order at most 319. Exact computation gives r(11) = … = r(329) = 0, so r(n) = 0 for every n ≥ 11.

   The Lean proof uses a shorter route: it checks the vector identity W₁₀ − 9W₉ + 33W₈ − 63W₇ + 66W₆ − 36W₅ + 8W₄ = 0, the coefficients of (x−1)³(x−2)³ = (x−1)·(x⁵ − 8x⁴ + 25x³ − 38x² + 28x − 8). This shows that r is constant from n = 11 on, and r(11) = 0. ∎

## Verification
- `check.py` (independent of the GPT scripts):
  - the transfer counts equal the OEIS b-file for n = 2..48;
  - r(n) = 0 for n = 11..399, and r(10) = 128;
  - the generating-function numerator is exactly Barker's.
- `brute.py`: a direct union-find over all colourings gives 105 (n = 2) and 1622 (n = 3), matching OEIS.
- **Lean 4** (`lean/`, entry point `Main.lean`):
  - main theorems: `A165374_rec` (over ℤ), `A165374_rec_nat`, `a_two`, `a_three`, and `a_eq_count` (honest count = automaton count);
  - axioms: propext, Classical.choice, Quot.sound only;
  - build: run `lean/build.sh Main` in a Lean + Mathlib project (about 32 min, peak memory about 3.7 GB).

## Credit and novelty
- The proof was found by an OpenAI GPT model. Claude checked it independently and wrote the Lean formalization.
- **Literature check:**
  - the OEIS entry and its history are still marked "Empirical";
  - web and arXiv searches found nothing;
  - the Epoch AI "OEIS Open" benchmark lists (arXiv 2608.11941) do not contain this sequence;
  - a GitHub code search was not done.
