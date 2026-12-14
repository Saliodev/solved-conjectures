# OEIS A165393: proof that a(n) = 62n − 130 for n ≥ 11

**Source.** OEIS [A165393](https://oeis.org/A165393), R. H. Hardin, Sept. 2009: "Empirical: a(n)=2*a(n-1)-a(n-2) for n>=13".
a(n) counts the slanted 3×n arrays (row i occupies columns i..i+n−1) filled with 1..4 such that:
- the corners are fixed: 1 upper left, 2 upper right, 3 lower left, 4 lower right;
- each value forms one connected region under horizontal and vertical adjacency;
- no cell has more than 2 neighbours with its own value.

**Theorem.** a(n) = 62n − 130 for every n ≥ 11. Hence a(n) = 2a(n−1) − a(n−2) for n ≥ 13. Both starting points are sharp: a(10) = 491 ≠ 490, and the recurrence fails at n = 12.

## Proof (transfer matrix)
1. **States.** Process the grid column by column. A state records:
   - the colours of the boundary column;
   - the same-colour degree of each boundary cell so far;
   - the partition of the boundary cells into connected components;
   - the set of colours whose component has already closed.
   This is a finite set.
2. **Sufficiency.** Appending a column adds each new edge exactly once. Any cell with degree > 2 is rejected, and so is a closed colour that reappears. A component that leaves the boundary can never grow again, so it is rejected if another component of the same colour survives or has already closed. Hence partial colourings with the same state have the same completions.
3. **Linearity.** For n ≥ 4 there are a fixed prefix, n − 4 identical full columns T, and a fixed suffix L, so a(n) = L·v_n with v_{n+1} = T v_n. Of the 432 reachable states, 107 are productive, and unproductive states only lead to unproductive states. So it is enough to work with the 107 productive ones.
4. **Finite identity.** Let w_n = v_n − 2v_{n−1} + v_{n−2}. Then w_{n+1} = T w_n. Exact integer computation gives w_13 = 0, so w_n = 0 for all n ≥ 13, and applying L gives the recurrence. With a(11) = 552 and a(12) = 614, this gives a(n) = 62n − 130. ∎

## Verification
- `verify_a165393.py`: the transfer computation and the zero vector at n = 13 (runs in about 4 s).
- `extra_check.py`, an independent check:
  - the transfer counts equal all OEIS terms for n = 4..38;
  - 62n−130 holds for n = 11..60;
  - an independent union-find brute force gives 3, 28, 94, 154 for n = 2..5.
- **Lean 4** (`lean/`, entry point `Main.lean`), fully formal:
  - `A165393_formula : ∀ n ≥ 11, a n = 62n − 130` and `A165393_rec`, where `a n` is the honest Finset count with connectivity stated through graph reachability;
  - the transfer lemma is proved, as a cell-by-cell automaton, and the finite checks are done by kernel `decide`;
  - axioms: propext, Classical.choice, Quot.sound only; no sorry, no native_decide.
  - Build: copy the files to `Leanproofs/A165393/` and run `lake build Leanproofs.A165393.Main` (about 8 min, about 5 GB of memory).

## Credit and novelty
- The proof was found by an OpenAI GPT model. Claude checked it independently (logic review, independent brute force) and wrote the Lean formalization.
- **Literature check:**
  - the OEIS history (7 revisions) and the neighbouring entries A165370–A165399 are all still marked "Empirical";
  - web, arXiv, Left to Solve and the formal-conjecture repositories: nothing found;
  - GitHub code search was not done.
