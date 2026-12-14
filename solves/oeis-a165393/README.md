# OEIS A165393 (Hardin 2009): a(n) = 62n − 130, proved

**Source:** [A165393](https://oeis.org/A165393). Hardin's recurrence a(n)=2a(n−1)−a(n−2) for n≥13 has been marked "Empirical" since 2009.

**Result:** a(n) = 62n − 130 for every n ≥ 11, so the recurrence holds for n ≥ 13. Both starting points are sharp.

**Method:** a transfer matrix over boundary states (colours, degrees, components, closed colours). A finite exact identity, w_13 = 0, then propagates to every later n by linearity.

**Lean 4:** [lean/Main.lean](lean/Main.lean) proves it from the honest counting definition (connectivity via graph reachability). Axioms: propext, Classical.choice, Quot.sound only; kernel `decide`, no `native_decide`, no sorry.

**Docs:** [PROOF.md](PROOF.md), [paper.pdf](paper.pdf), [verify_a165393.py](verify_a165393.py), [extra_check.py](extra_check.py).

**Credit:** proof by an OpenAI GPT model; independent check and Lean formalization by Claude.
