# Finch's Conjecture 23 (arXiv:2610.34300v1): true for every k ≥ 3, false for k = 2

**Source.** S. Finch, *Three Quadratic Recurrences Modulo 3: What We Can Prove and What We Can Guess*,
arXiv:2610.34300v1 [math.NT], 25 Oct 2026, §7 (Addendum), Conjecture 23. We use its Definitions 15, 21 and 22 and
Propositions 12 and 13 exactly as stated there.

**Setting.** Fix k ≥ 2 and let x₁ = … = x_{k−1} = 0, x_k = 1, and x_n = x_{n−1} + x_{n−k}² (mod 3) for n ≥ k+1.
Put b_n = [x_n ≠ 0]. Since c² = [c ≠ 0] in Z/3, the increments d_n := x_n − x_{n−1} satisfy

  (1) d_n = b_{n−k} ∈ {0,1} for every n ≥ k+1.

Let k ≡ 2 or 3 (mod 4) with N_A(k) = 4, and put G = ⌈(k−1)/4⌉. Then k = 4G−2 if k ≡ 2 and k = 4G−1 if k ≡ 3 (mod 4).

The **capture point** z is the least index such that some run of zeros spaced exactly 4 apart (Def. 15:
starting at r ≥ k+1, with no other zeros in between) has G gaps and ends at z. Its first zero is s = z − 4G.
The **pre-period** μ is the least μ ≥ 0 with x_{n+4} = x_n for all n > μ. Equivalently (when such an index exists; otherwise μ = 0), μ + 4 is the last index n with
x_n ≠ x_{n−4}.

> **Conjecture 23 (Finch).** For every k ≡ 2, 3 (mod 4) with N_A(k) = 4, z(k) − μ_A(k) = 6.

## Theorem
(a) Conjecture 23 is **false for k = 2**: there z = 9, μ = 0 and z − μ = 9.
(b) Conjecture 23 is **true for every k ≥ 3**.

Throughout (b), z exists. N_A(k) = 4 means x is eventually the 4-cycle, whose zeros are spaced 4 apart forever, so by the
"only if" direction of Prop. 13 some run with G gaps occurs.

## (a) k = 2 (a failure at the boundary of the paper's hypothesis "k ≥ 2")
- The sequence is 0, 1, 1, 2, 0, 1, 1, 2, …. Indeed x₃ = 1 + 0 = 1, x₄ = 1 + 1 = 2, x₅ = 2 + 1 = 0, and from then on it repeats with period 4.
- So x_{n+4} = x_n for all n ≥ 1, and μ = 0. N_A(2) = 4, as in the paper's own table.
- G = ⌈1/4⌉ = 1. A run must start at r ≥ k+1 = 3. The zeros at indices ≥ 3 are 5, 9, 13, …, so the first run with one gap is {5, 9}, and z = 9.
- Hence z − μ = 9 ≠ 6. The paper's equivalent form also fails: x_{z−2} = x₇ = 1 = x₃ = x_{z−6}.
- The paper's listed evidence starts at k = 3, so this boundary case was not tested there.

## (b) k ≥ 3

### Step 0: the blocks of the capturing run
- Between consecutive zeros of the run, each block x_{t}, x_{t+1}, x_{t+2}, x_{t+3}, x_{t+4} reads 0, 1, β, 2, 0 with β ∈ {1, 2}.
  - By (1), each increment is 0 or 1. The four increments sum to 0 mod 3, and there are no zeros inside, so exactly one increment is 0 and the values are as stated. This is also the paper's Remark 24 and the proof of Prop. 13.
- Number the blocks j = 0, …, G−1, with block j starting at t_j = s + 4j, and write β_j for its middle entry. The increments in block j are:
  - d_{t_j+1} = 1, d_{t_j+2} = β_j − 1, d_{t_j+3} = 2 − β_j, d_{t_j+4} = 1.
- All these indices are ≥ s+1 ≥ k+2, so (1) applies. **Each increment equals b at the index k places back.**

### Step 1: k ≡ 2 (mod 4), k = 4G − 2, k ≥ 6 (so G ≥ 2)
Translating the four increments of block j by −k = −4G + 2 gives:

| increment | equals |
|---|---|
| d_{t_j+1} = 1 | b_{s+4(j−G)+3} = 1 |
| d_{t_j+2} = β_j − 1 | b_{s+4(j−G+1)} |
| d_{t_j+3} = 2 − β_j | b_{s+4(j−G+1)+1} |
| d_{t_j+4} = 1 | b_{s+4(j−G+1)+2} = 1 |

- **Last block (j = G−1).** b_s = β_{G−1} − 1. Since x_s = 0, b_s = 0, so **β_{G−1} = 1**.
- **Second-to-last block (j = G−2).** The table gives:
  - b_{s−4} = β_{G−2} − 1 and b_{s−3} = 2 − β_{G−2};
  - b_{s−2} = 1 (fourth row at j = G−2) and b_{s−1} = 1 (first row at j = G−1).
- **Claim: b_{s−4} = 1.** Suppose instead that x_{s−4} = 0. Then b_{s−3} = 1 as well, so x_{s−3}, x_{s−2} and x_{s−1} are all nonzero.
  - Then s−4, s, s+4, …, s+4(G−1) = z−4 are zeros with no other zeros between them: a run with G gaps ending at z−4.
  - Its start s−4 is ≥ k+1. By the first row at j = 0, x_{s−4G+3} ≠ 0. Since x_n = 0 for n ≤ k−1, this forces s−4G+3 ≥ k, i.e. s ≥ k + 4G − 3 = 2k − 1. So s−4 ≥ 2k−5 ≥ k+1, because k ≥ 6.
  - This contradicts the minimality of z. Hence **β_{G−2} = 1 + b_{s−4} = 2**, and consequently b_{s−3} = 2 − β_{G−2} = 0,
    i.e. x_{s−3} = 0. This always holds for k ≡ 2 (k ≥ 6).

### Step 2: k ≡ 3 (mod 4), k = 4G − 1, k ≥ 7 (so G ≥ 2)
Translating by −k = −4G + 1 gives:

| increment | equals |
|---|---|
| d_{t_j+1} = 1 | b_{s+4(j−G)+2} = 1 |
| d_{t_j+2} = β_j − 1 | b_{s+4(j−G)+3} |
| d_{t_j+3} = 2 − β_j | b_{s+4(j−G+1)} |
| d_{t_j+4} = 1 | b_{s+4(j−G+1)+1} = 1 |

- **Last block (j = G−1).** b_s = 2 − β_{G−1} = 0, so **β_{G−1} = 2**, and then b_{s−1} = β_{G−1} − 1 = 1.
- **Second-to-last block (j = G−2).** The table gives:
  - b_{s−5} = β_{G−2} − 1 and b_{s−4} = 2 − β_{G−2};
  - b_{s−3} = 1 (fourth row at j = G−2) and b_{s−2} = 1 (first row at j = G−1).
- **Claim: β_{G−2} = 1.** Suppose instead that β_{G−2} = 2. Then b_{s−4} = 0, so x_{s−4} = 0, while x_{s−3}, x_{s−2} and x_{s−1} are all nonzero.
  - As in Step 1, this gives a run with G gaps ending at z−4.
  - Its start s−4 is ≥ k+1. The first row at j = 0 gives x_{s−4G+2} ≠ 0, so s ≥ k + 4G − 2 = 2k − 1. Hence s−4 ≥ 2k−5 ≥ k+1.
  - This contradicts the minimality of z. Hence **β_{G−2} = 1** (equivalently b_{s−5} = 0 and b_{s−1} = 1, which is exactly Remark 24's condition).

### Step 3: computing μ (both classes, G ≥ 2)
- **Agreement from z on (the induction in Prop. 13).** Let p be the 4-periodic solution of Prop. 12 with p_z = 0.
  - On [s, z], b and p have the same zero pattern: zeros exactly at s, s+4, …, z.
  - The window [z−k+1, z] lies inside [s, z], because 4G + 1 ≥ k.
  - So x_z = p_z, and b_m = [p_m ≠ 0] for every m in [z−k+1, z].
  - Inductively, for n ≥ z+1: x_n = x_{n−1} + b_{n−k} = p_{n−1} + [p_{n−k} ≠ 0] = p_n, because p satisfies the same rule (Prop. 12). The new b_n then agrees too.
- Hence x coincides from index z on with p:
  - for k ≡ 2, the cycle (0, 1, 1, 2), so x_{z+2} = 1;
  - for k ≡ 3, the cycle (0, 1, 2, 2), so x_{z+2} = 2.
- In both cases x_{z+2} = β_{G−1}, by Steps 1–2.
- The last two blocks occupy indices z−8, …, z with values 0, 1, β_{G−2}, 2, 0, 1, β_{G−1}, 2, 0. Hence:
  - x_{z−1} = 2 = x_{z−5}, x_z = 0 = x_{z−4}, x_{z+1} = 1 = x_{z−3}, x_{z+2} = β_{G−1} = x_{z−2} and x_{z+3} = 2 = x_{z−1};
  - for n ≥ z+4, both x_n and x_{n−4} lie in the periodic tail.
- So x_n = x_{n−4} for every n ≥ z−1. But x_{z−2} = β_{G−1} ≠ β_{G−2} = x_{z−6}, by Steps 1–2.
- Therefore the last disagreement is at n = z−2, so μ = z−6 and **z − μ = 6**.

### Step 4: the remaining small case k = 3 (G = 1)
- k = 3 is the only k ≥ 3 in these classes with G = 1, since k ≡ 2 gives G = 1 only for k = 2.
- Direct computation (verify.py) gives z = 11 and μ = 5, so z − μ = 6, matching the paper (μ_A(3) = 5).

Steps 1–4 cover every k ≥ 3 with k ≡ 2, 3 (mod 4) and N_A(k) = 4. ∎

## Remarks
- The proof explains Finch's "narrow door". The capturing run's own increments, read k places back, force x ≠ 0 at s−2 and s−1. If x_{s−4} were 0, they would also force x_{s−3} ≠ 0, so a zero at s−4 would already complete a G-gap run four steps earlier. (In the actual sequence, for k ≡ 2 mod 4, x_{s−3} = 0.)
- The minimality of z therefore pins down the one free bit (β_{G−2}), and that bit makes the last mismatch occur exactly at z−2.
- Heuristic (not part of the proof): in k = 2 the argument breaks down because s−4 = 1 lies in the initial zeros, below the threshold r ≥ k+1.
- **Referee:** independent AI referee, verdict CONFIRMED (REVIEW.md). The referee's own computation found 56 capturing values of k with 3 ≤ k ≤ 150, all with z − μ = 6; the other 18 provably never capture.
- **Lean 4 verified (2026-11-29).** `lean/Finch23.lean` (Lean 4.36.0 + Mathlib, run in WSL distro LeanUbuntu) proves:
  - `finch23` (z = μ + 6 for every k ≥ 3, k ≡ 2, 3 mod 4, given a capture point);
  - `finch23_conjecture` (the literal statement under N_A(k) = 4);
  - `finch23_false_k2` (the k = 2 counterexample).
  - It contains no `sorry` and no `native_decide`. `#print axioms` gives only propext, Classical.choice and Quot.sound.
  - **Statement audit:** done by the main session (the same model family, not a second one). The definitions of the sequence, Def. 15 (IsRun), Def. 21 (IsCapture), Def. 22 (IsPreperiod), G = ⌈(k−1)/4⌉ (proved as `G_eq_ceil`) and N_A(k) = 4 (least eventual period) all match the paper.
- Not human-reviewed.
- Consistency check: verify.py confirms z − μ = 6 and the derived local conditions (β_{G−1}, β_{G−2}, b_{s−4}, b_{s−5}) for every k ≤ 119 that captures within the search limit.
