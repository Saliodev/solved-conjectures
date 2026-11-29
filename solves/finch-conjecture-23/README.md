# Finch's Conjecture 23: true for every k ≥ 3, false for k = 2

**Result type:** Proof + counterexample (k=2) · Lean 4 verified · two independent AI referees (Claude, GPT)

**Source:** S. Finch, *Three Quadratic Recurrences Modulo 3: What We Can Prove and What We Can Guess*,
[arXiv:2610.34300v1](https://arxiv.org/abs/2610.34300v1) [math.NT], §7 (Addendum), Conjecture 23.

## Exact statement
Fix k ≥ 2. Let x₁ = … = x_{k−1} = 0, x_k = 1 and x_n = x_{n−1} + x_{n−k}² (mod 3) for n ≥ k+1.
Let G = ⌈(k−1)/4⌉. Finch's definitions:
- **Def. 15.** A run with g gaps is a set of zeros r, r+4, …, r+4g with r ≥ k+1 and no other zeros in between.
- **Def. 21.** The capture point z is the least index at which a run with G gaps ends.
- **Def. 22.** The pre-period μ is the least μ ≥ 0 with x_{n+4} = x_n for all n > μ.
- N_A(k) is the least eventual period.

> **Conjecture 23 (Finch).** For every k ≡ 2, 3 (mod 4) with N_A(k) = 4, z(k) − μ_A(k) = 6.

**Theorem.**
- (a) The conjecture is false for k = 2. There z = 9, μ = 0 and z − μ = 9. This k sits at the boundary of the paper's hypothesis "k ≥ 2", and the paper's evidence starts at k = 3.
- (b) The conjecture is true for every k ≥ 3.

## Files
| File | Content |
|---|---|
| [`paper.pdf`](paper.pdf) / [`paper.tex`](paper.tex) | 3-page paper with the full proof |
| [`PROOF.md`](PROOF.md) | Working proof (Steps 0–4) |
| [`Proof.lean`](Proof.lean) | Lean 4 formalization (`finch23`, `finch23_conjecture`, `finch23_false_k2`) |
| [`lean_axioms_out.txt`](lean_axioms_out.txt) | `#print axioms` output from our compile |
| [`verify.py`](verify.py), [`verify_k2.py`](verify_k2.py), [`verify_out.txt`](verify_out.txt) | Python checks |
| [`REVIEW.md`](REVIEW.md), [`review_claude/`](review_claude/) | Referee 1: an independent Claude instance (report, `ref_check.py`, `out150.txt`) |
| [`review_gpt/`](review_gpt/) | Referee 2: an OpenAI GPT model (`REVIEW_GPT.md`, `audit.py`, `audit_out.txt`) |

## Verification level
- **Lean 4 verified.** The toolchain is Lean 4.36.0 with Mathlib.
  - There is no `sorry` and no `native_decide`.
  - `#print axioms` for `finch23`, `finch23_conjecture`, `finch23_false_k2` and `G_eq_ceil` gives:
    ```
    [propext, Classical.choice, Quot.sound]
    ```
  - We re-compiled the file on 2026-11-29 while assembling this repository (about 46 s).
- **Statement audit.** We checked that the Lean definitions match Defs. 15, 21 and 22, G = ⌈(k−1)/4⌉ (proved as `G_eq_ceil`) and N_A(k) = 4. The main session did this check, and the GPT referee confirmed it.
- **Referee 1 (Claude, independent instance):** CONFIRMED, with minor presentational fixes, all of which are applied. Its own code resolves every k ≤ 150 in the two residue classes:
  - 56 values of k capture, and all have z − μ = 6;
  - the other 18 provably never capture.
- **Referee 2 (OpenAI GPT model):** CONFIRMED. It found one error, in a closing remark rather than in the proof, and that remark is fixed. We re-ran its exact Brent-cycle audit for k ≤ 100 locally, and all assertions pass.
- **Python:** `verify.py` checks z − μ = 6 and the derived local facts for all capturing k ≤ 119.

## How to reproduce
```bash
# Lean: run inside any Lake project that depends on Mathlib (toolchain leanprover/lean4:v4.36.0)
lake env lean Proof.lean          # prints the #print axioms lines above

# Python (3.10+)
python verify_k2.py               # k = 2 counterexample and small k
python verify.py 119 3000000      # all capturing k <= 119 (slow: pure Python)
python review_gpt/audit.py        # GPT referee's exact orbit audit, k <= 100
python review_claude/ref_check.py # Claude referee's check (needs numpy)
```

## Caveats
- The work is AI-generated, and no human has reviewed it.
- The k = 2 failure is a degenerate boundary case (G = 1). It is most likely an oversight in the hypothesis rather than a substantive failure, and the corrected statement is "for all k ≥ 3".
- The Lean statement audit was done by a model from the same family as the prover. The GPT referee also confirmed it, but it could not run Lean itself, so our own compile is the evidence for the Lean claim.
- `review_claude/out150.txt` is the referee's first run, where k = 134 and 146 are still "undetermined". `REVIEW.md` reports that a later, longer run (about 1.4·10⁸ and 2.4·10⁸ terms) showed that neither value captures. That run's log was not kept.
