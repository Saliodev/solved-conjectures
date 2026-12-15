# OEIS A165381 (Hardin 2009): a(n) = 400n² − 2160n + 3268, proved

**Source:** [A165381](https://oeis.org/A165381). Hardin's recurrence a(n) = 3a(n−1) − 3a(n−2) + a(n−3) for n ≥ 9 has been marked "Empirical" since 2009. Colin Barker's closed form and generating function have been conjectures since 2018.

**Result:**
- a(n) = 400n² − 2160n + 3268 for every n ≥ 6. This is Barker's 4(817 − 540n + 100n²).
- So the recurrence holds for n ≥ 9.
- Both starting points are sharp: a(5) = 2467 ≠ 2468, and the recurrence residual at n = 8 is 1.
- Barker's generating function x²(37 + 174x + 268x² + 249x³ + 58x⁴ + 13x⁵ + x⁶)/(1−x)³ follows.

**Method:** a transfer matrix over boundary states (colours, same-colour degrees, components, closed colours). A finite exact check then extends to every n by linearity.

**Lean 4:** [lean/Main.lean](lean/Main.lean): theorems `A165381_formula` (n ≥ 6) and `A165381_rec` (n ≥ 9) are proved from the honest counting definition, with connectivity stated as `SimpleGraph.Reachable` and the degree condition as a Finset card ≤ 3. Axioms: propext, Classical.choice, Quot.sound only. The finite checks use kernel `decide`; there is no `native_decide` and no sorry.

**Docs:** [PROOF.md](PROOF.md), [paper.pdf](paper.pdf), [check.py](check.py) ([output](check.out)), [brute.py](brute.py) ([output](brute.out)).

**Credit:** proof by an OpenAI GPT model; independent check and Lean formalization by Claude.
