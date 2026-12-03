# Nowak's Conjecture 4.6 on Mendelsohn triple systems: proved

**Source:** [arXiv:1908.04966](https://arxiv.org/abs/1908.04966), Conjecture 4.6. The paper checks k ≤ 2; the conjecture is the case k ≥ 3.

**Result:**
- For every k ≥ 1, every linear Mendelsohn quasigroup on Z/3^k ⊕ Z/3^{k+1} is isomorphic to the one given by T = [[2,−1],[3,−1]].
- Linear Mendelsohn triple systems of order 3^n are counted by the partition number p(n).

**Lean 4:** [Proof.lean](Proof.lean) proves the matrix classification for all k ≥ 1. Axioms: propext, Classical.choice, Quot.sound only.

**Docs:** [PROOF.md](PROOF.md) (full proof), [paper.pdf](paper.pdf), [verify.py](verify.py) (brute force for k = 1, 2).

**Credit:** proof by an OpenAI GPT model; review, brute force and Lean proof by Claude.
