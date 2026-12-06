# Brent–Glasser–Guttmann integrality conjecture: proved

**Source:** R. P. Brent, M. L. Glasser, A. J. Guttmann, *A Conjectured Integer Sequence Arising From the Exponential Integral*, [arXiv:1812.00316](https://arxiv.org/abs/1812.00316) (J. Integer Seq. 22 (2019), 19.4.7), Conjecture 11. OEIS [A321941](https://oeis.org/A321941).

**Result.** For every k, r_k = 2^{6k} d_k is an integer, and it is even for k ≥ 1. The paper had verified this for k ≤ 1000 and proved only that k!·r_k ∈ Z.
- **Bonus:** r_k ≡ C(2k,k) (mod 32) for k ≥ 3, which is half of the paper's Remark 12.
- **Not proved:** the sign claim r_k < 0.

**Idea.** ρ_n is a product of two Whittaker functions. Their normalised product satisfies the Ermakov–Pinney equation. That equation determines the large-n series algebraically, through a square root, rather than by dividing by 8k. Rescaled by 64, it becomes W² = 1 + 4x·H(W) with integer coefficients, which forces integrality. Two exact ladder identities identify this series with the paper's d_k.

**Verification**
- `verify.py` (exact checks up to k = 200; takes about 19 minutes): ALL CHECKS PASSED.
- Independent referee: [review_claude_1/REVIEW.md](review_claude_1/REVIEW.md), CONFIRMED, with its own checker written from scratch.
- **Lean 4, full integrality theorem:**
  - [BggFull.lean](BggFull.lean) proves `Bgg.conjecture : ∀ k, ∃ m : ℤ, 64^k · d k = m` and `Bgg.conjecture_even`, where d is defined by the paper's exact recurrence (Cor. 16). No sorry, no native_decide.
  - It builds on [BggCore.lean](BggCore.lean) (integrality core) and [BggLadder.lean](BggLadder.lean) (ladder identities).
  - Axioms: propext, Classical.choice, Quot.sound only.
  - Not formalized: the paper's analytic link from ρ_n to that recurrence (Cor. 10 / Temme 2013, cited) and the mod-32 result.
  - Build: copy BggCore.lean and BggLadder.lean to Leanproofs/Bgg/Core.lean and Ladder.lean, then compile BggFull.lean.

**Docs:** [PROOF.md](PROOF.md), [STATEMENT.md](STATEMENT.md), [paper.pdf](paper.pdf).
