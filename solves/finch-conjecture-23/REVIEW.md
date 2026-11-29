# G4 referee report: Finch Conjecture 23 (arXiv:2610.34300v1)

Referee: independent subagent (did not write PROOF.md). Date: 2026-11-28.
Sources used: `../finch_text.txt` (§§4, 6, 7: Prop. 11–13, Def. 15, Lemma 17, Def. 21–22, Conj. 23, Remark 24).

**Overall verdict: CONFIRMED, with minor fixes.** False at k = 2, true for every k ≥ 3. I found no mathematical gap.

## 1. Statement audit: CONFIRMED
- Recurrence and initial data: x₁..x_{k−1} = 0, x_k = 1, rule for n ≥ k+1. These match the paper, which also has (1) d_n = b_{n−k}.
- Def. 15 (r ≥ k+1, zeros at r, r+4, …, r+4g, no other zeros strictly between, g counts gaps, need not be maximal), Def. 21 (least end z, s = z − 4G) and G = ⌈(k−1)/4⌉: all reproduced correctly.
- Def. 22 (least μ ≥ 0 with x_{n+4} = x_n for all n > μ) is reproduced verbatim, including the "equivalently" clause. That clause is vacuous when μ = 0. PROOF uses the primary form for k = 2, which is correct.
- Conjecture 23 is quoted correctly.
- **k = 2 is a genuine counterexample.** The paper's §7 fixes k ≥ 2 and assumes k ≡ 2, 3 (mod 4) and N_A(k) = 4. Its own table gives N_A(2) = 4, and Prop. 12 (k ≡ 2) applies. The sequence is 0,1,1,2 repeated, so μ = 0. That makes z − μ = 6 require x₆ = 0, but x₆ = 1.
- The counterexample does not depend on the r ≥ k+1 convention. With r ≥ k+1 we get z = 9, and allowing r = 1 would give z = 5; z − μ ≠ 6 either way.
- The paper's "equivalent" form also fails: x_{z−2} = x_{z−6}. Its listed evidence starts at k = 3.
- Fairness note: this is a degenerate boundary case (G = 1, the run's predecessor zero lies among the initial zeros). It is most likely an oversight in the hypothesis "k ≥ 2" rather than a substantive failure. The write-up should present it that way.

## 2. Steps 0–4
| Step | Verdict | Notes |
|---|---|---|
| 0 (blocks 0,1,β,2) | CONFIRMED | Lemma 17. Increments are (1, β−1, 2−β, 1). All indices are ≥ s+1 ≥ k+2. Minor: the existence of z (via the "only if" of Prop. 13) is not stated explicitly. |
| 1 (k ≡ 2, k ≥ 6) | CONFIRMED | Re-derived the four shifts by −k = −4G+2: rows 1–4 give b at s+4(j−G)+3, s+4(j−G+1)+{0,1,2}. These yield β_{G−1} = 1, b_{s−1} = b_{s−2} = 1, b_{s−4} = β_{G−2}−1 and b_{s−3} = 2−β_{G−2}. The shift at j = 0 gives x_{s−k+1} ≠ 0, so s−k+1 ≥ k, hence s ≥ 2k−1, and s−4 ≥ 2k−5 ≥ k+1 for k ≥ 6. The new run {s−4, s, …, z−4} satisfies both clauses of Def. 15 (s−3, s−2, s−1 are nonzero; the old run has no interior zeros), so the minimality contradiction is valid. Hence β_{G−2} = 2. |
| 2 (k ≡ 3, k ≥ 7) | CONFIRMED | Shifts by −4G+1: s+4(j−G)+{2,3}, s+4(j−G+1)+{0,1}. These yield β_{G−1} = 2, b_{s−1} = b_{s−2} = b_{s−3} = 1, b_{s−5} = β_{G−2}−1 and b_{s−4} = 2−β_{G−2}. The same s ≥ 2k−1 bound applies, and k ≥ 7 > 6 is enough. Hence β_{G−2} = 1. |
| 3 (μ = z−6) | CONFIRMED | Prop. 13's proof gives x_n = y_n for n ≥ z, where y is the two-sided 4-periodic solution with y_z = 0. The data (x_z, b_{z−k+1..z}) agree, since [z−k+1, z] ⊆ [s, z] because 4G ≥ k−1. Then induction applies. y is unique by Prop. 12's proof. Checks: x_{z+2} = β_{G−1}; agreement at z−1, …, z+3; disagreement at z−2 (β_{G−1} ≠ β_{G−2}). Under Def. 22 this gives μ = z−6. Uses G ≥ 2 (blocks start at z−8), which holds. |
| 4 (G = 1) | CONFIRMED | Only k = 2 (k ≡ 2) and k = 3 (k ≡ 3) have G = 1. Hand computation for k = 3: 0,0,1,1,1,2,0,1,2,2,0,…; z = 11; last mismatch at n = 9 (x₉ = 2 ≠ x₅ = 1), so μ = 5. |

No step assumes G ≥ 2 where G could be 1, and no index falls below 1 (s−k+1 ≥ 2).

## 3. Independent computation
I wrote my own script, without importing anything from finch23/: `review_claude/ref_check.py`, output `review_claude/out150.txt`.
- It has a literal naive implementation of Defs. 15, 21 and 22 using squares mod 3, for k = 2 … 23.
- It also has a fast numpy block simulation, cross-checked against the naive one. For non-capture, it uses Brent cycle detection on k-blocks: a repeated state with no G-run within 3 further blocks proves N_A(k) ≠ 4.
- **k = 2:** sequence 0,1,1,2,…; z = 9, μ = 0, z − μ = 9; x₇ = x₃ = 1. Counterexample confirmed.
- **k = 3:** z = 11, μ = 5. Values for k = 6, 7, …, 19 agree with the paper's evidence list.
- **Every k ≤ 150 with k ≡ 2, 3 (mod 4), k ≥ 3, is fully resolved.** No k is left undetermined.
  - 56 k capture. All have z − μ = 6 and no disagreement after z−2 (checked at least 2×10⁵ terms past z). All have s ≥ 2k−1.
  - All 56 also satisfy the derived local facts:
    - k ≡ 2: x_{z−2} = 1, x_{z−6} = 2, x_{s−4} ≠ 0, x_{s−3} = 0.
    - k ≡ 3: x_{z−2} = 2, x_{z−6} = 1, x_{s−5} = 0, x_{s−4}, x_{s−3}, x_{s−2}, x_{s−1} ≠ 0.
  - Largest capture point: z = 1,115,153 (k = 142).
  - 18 k provably do not capture (cycle found): 18, 23, 35, 42, 50, 51, 55, 63, 74, 78, 82, 94, 98, 107, 127, 134, 146, 150. k = 134 and 146 needed about 1.4×10⁸ and 2.4×10⁸ terms.
- This matches verify.py's 46 capturing k ≤ 119 (including k = 2).
- Exceptions: none for k ≥ 3.

## 4. G1 (still open?)
- arXiv: the abs page shows only [v1]; no v2 exists (abs/2610.34300v2 returns 404).
- The arXiv API search for follow-ups found nothing.
- Public collections of solved conjectures: none lists 2610.34300.
- Web search: only the paper itself; no citing work found.
- Conclusion: not settled elsewhere as far as visible.

## Required fixes (minor, presentational)
1. Step 0: state that z exists, by the "only if" of Prop. 13 (N_A = 4 means eventually 4-periodic with one zero per period, so a G-gap run with r ≥ k+1 exists).
2. Step 3: state the two-sided periodic solution y and the induction explicitly, rather than "(its proof)". Note that 4G ≥ k−1 gives [z−k+1, z] ⊆ [s, z].
3. Step 1 currently writes "b_{s−3} = 1 as well" under the hypothesis. Also record the unconditional consequence b_{s−3} = 0, from β_{G−2} = 2, so that readers do not misread x_{s−3} ≠ 0 as unconditional for k ≡ 2.
4. Frame (a) as a boundary failure of the hypothesis "k ≥ 2". The corrected statement is "true for all k ≥ 3".
5. The remark "In k = 2 the escape route is s−4 = 1" is heuristic, because Steps 1–2 need G ≥ 2 anyway. Label it as such.
