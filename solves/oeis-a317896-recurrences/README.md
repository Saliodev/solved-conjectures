# Hardin's empirical recurrences for A317890, A317891, A317892: proved

**Source:** OEIS [A317896](https://oeis.org/A317896) (R. H. Hardin, Aug 2018), columns k=2,3,4. The recurrences are marked "Empirical".

**Result:** all three recurrences hold exactly from Hardin's stated starting points (n>6, n>18, n>56), and those starting points are sharp.

**Method:** a transfer matrix of size 4^k, then Cayley–Hamilton. That reduces each proof to a finite exact check of 4^k consecutive terms.

Run `python check.py`: it prints PROVED for k=2,3,4 in about 1 second. Details are in [PROOF.md](PROOF.md).

**Lean 4:** [Proof.lean](Proof.lean) proves all three theorems from the honest grid-counting definition. Axioms: propext, Classical.choice, Quot.sound only (kernel `decide`, no `native_decide`, no sorry).

Status: fully Lean-verified. Not yet refereed.
