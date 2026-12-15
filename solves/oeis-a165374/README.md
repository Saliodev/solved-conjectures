# OEIS A165374 (Hardin 2009): the empirical recurrence, proved

**Source:** [A165374](https://oeis.org/A165374). Hardin's recurrence a(n) = 8a(n−1) − 25a(n−2) + 38a(n−3) − 28a(n−4) + 8a(n−5) for n ≥ 11 has been marked "Empirical" since 2009. Colin Barker's generating function has been marked "Empirical" since 2018.

**Result:** the recurrence holds for every n ≥ 11. The start is sharp: the residual at n = 10 is 128. Barker's generating function x²(105 + 782x + 1609x² + 4620x³ + 2932x⁴ − 3008x⁵ + 3104x⁶ + 1344x⁷ + 128x⁸)/((1−x)²(1−2x)³) follows.

**Method:** a transfer matrix over boundary states (colours, components, closed colours), followed by a finite exact check propagated by linearity.

**Lean 4:** [lean/Main.lean](lean/Main.lean) proves `A165374_rec` from the honest counting definition, with connectivity stated as `SimpleGraph.Reachable`. Axioms: propext, Classical.choice, Quot.sound only. The finite checks use kernel `decide`; there is no `native_decide` and no sorry.

**Docs:** [PROOF.md](PROOF.md), [paper.pdf](paper.pdf), [check.py](check.py) ([output](check.out)), [brute.py](brute.py) ([output](brute.out)).

**Credit:** proof by an OpenAI GPT model; independent check and Lean formalization by Claude.
