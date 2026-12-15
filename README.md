# Solved Conjectures

Results on open conjectures from the recent research literature. Each one comes with:
- a short paper;
- the full proof;
- a **Lean 4** formalization;
- independent referee reports;
- the scripts that check it.

> **Disclaimer.** The proofs, papers, code and referee reports here are AI-assisted. Every result is Lean-checked (fully or in part, as stated in its row) and reviewed by independent AI referees. **None of it has been peer-reviewed by humans yet.** Please report any problem you find via an issue.

## Paper Showcase

<table>
<tr>
<td width="50%" valign="top"><a href="solves/finch-conjecture-23/paper.pdf"><picture><img src="assets/papers/finch-conjecture-23-card.png" alt="First page of Finch's Conjecture 23 on a quadratic recurrence modulo 3" width="100%"></picture></a><br><strong>Finch's Conjecture 23 on a quadratic recurrence modulo 3: true for every k ≥ 3, false for k = 2</strong><br><a href="https://arxiv.org/abs/2610.34300v1">arXiv:2610.34300v1</a> · Proof + counterexample · Lean 4<br>For x<sub>n</sub> = x<sub>n−1</sub> + x<sub>n−k</sub>² mod 3, the gap between the capture point and the pre-period is exactly 6 for every k ≥ 3. At the boundary value k = 2 it is 9.</td>
<td width="50%" valign="top"><a href="solves/chocolate-numbers-conjecture-1/paper.pdf"><picture><img src="assets/papers/chocolate-numbers-card.png" alt="First page of the chocolate numbers paper" width="100%"></picture></a><br><a href="solves/chocolate-numbers-conjecture-1/README.md"><strong>Chocolate numbers mod p: Conjecture 1 is true for every prime</strong></a><br><a href="https://arxiv.org/abs/1509.06093">arXiv:1509.06093</a> · Full proof · Lean 4<br>The number of ways to break a 2×n chocolate bar is eventually 0 mod p exactly when p = 2, 5 or p ≡ ±1 (mod 5). The paper had p = 2, 5, 11.</td>
</tr>
<tr>
<td width="50%" valign="top"><a href="solves/oeis-a317896-recurrences/paper.pdf"><picture><img src="assets/papers/oeis-a317896-card.png" alt="First page of the OEIS A317896 recurrences paper" width="100%"></picture></a><br><a href="solves/oeis-a317896-recurrences/README.md"><strong>Hardin's empirical recurrences for OEIS A317890–A317892: proved</strong></a><br><a href="https://oeis.org/A317896">OEIS A317896</a> · Full proof · Lean 4<br>Recurrences of order 5, 16 and 54 for 0/1 grids, open since 2018, hold exactly from the stated starting points, which are sharp.</td>
<td width="50%" valign="top"><a href="solves/nowak-conjecture-4-6/paper.pdf"><picture><img src="assets/papers/nowak-conjecture-4-6-card.png" alt="First page of the Nowak Conjecture 4.6 paper" width="100%"></picture></a><br><a href="solves/nowak-conjecture-4-6/README.md"><strong>Nowak's Conjecture 4.6: linear Mendelsohn triple systems of order 3<sup>n</sup></strong></a><br><a href="https://arxiv.org/abs/1908.04966">arXiv:1908.04966</a> · Full proof · Lean 4<br>Every such quasigroup on Z/3<sup>k</sup> ⊕ Z/3<sup>k+1</sup> is given by the single matrix [[2,−1],[3,−1]], and they are counted by p(n).</td>
</tr>
<tr>
<td width="50%" valign="top"><a href="solves/bgg-integrality-conjecture/paper.pdf"><picture><img src="assets/papers/bgg-integrality-card.png" alt="First page of the Brent-Glasser-Guttmann integrality paper" width="100%"></picture></a><br><a href="solves/bgg-integrality-conjecture/README.md"><strong>Brent–Glasser–Guttmann integrality conjecture: 2<sup>6k</sup> d<sub>k</sub> is always an integer</strong></a><br><a href="https://arxiv.org/abs/1812.00316">arXiv:1812.00316</a> · Full proof · Lean 4<br>The asymptotic coefficients of a product of exponential-integral sequences have only power-of-2 denominators. The paper checked k ≤ 1000 and proved only k!·r<sub>k</sub> ∈ ℤ.</td>
<td width="50%" valign="top"><a href="solves/oeis-a165393/paper.pdf"><picture><img src="assets/papers/oeis-a165393-card.png" alt="First page of the OEIS A165393 paper" width="100%"></picture></a><br><a href="solves/oeis-a165393/README.md"><strong>OEIS A165393 (Hardin 2009): a(n) = 62n − 130, proved</strong></a><br><a href="https://oeis.org/A165393">OEIS A165393</a> · Full proof · Lean 4<br>Connected 4-colourings of slanted 3×n arrays. The recurrence, marked empirical since 2009, is proved with exact sharp starting points.</td>
</tr>
<tr>
<td width="50%" valign="top"><a href="solves/oeis-a165374/paper.pdf"><picture><img src="assets/papers/oeis-a165374-card.png" alt="First page of the OEIS A165374 paper" width="100%"></picture></a><br><a href="solves/oeis-a165374/README.md"><strong>OEIS A165374 (Hardin 2009): the order-5 recurrence, proved</strong></a><br><a href="https://oeis.org/A165374">OEIS A165374</a> · Full proof · Lean 4<br>Connected 4-colourings of slanted n×5 arrays. The recurrence, marked empirical since 2009, holds for every n ≥ 11 (sharp), and Barker's 2018 generating function follows.</td>
<td width="50%" valign="top"><a href="solves/oeis-a165381/paper.pdf"><picture><img src="assets/papers/oeis-a165381-card.png" alt="First page of the OEIS A165381 paper" width="100%"></picture></a><br><a href="solves/oeis-a165381/README.md"><strong>OEIS A165381 (Hardin 2009): a(n) = 400n² − 2160n + 3268, proved</strong></a><br><a href="https://oeis.org/A165381">OEIS A165381</a> · Full proof · Lean 4<br>Connected 4-colourings of slanted n×4 arrays in which no cell has more than 3 same-coloured neighbours. The recurrence, the closed form and the g.f. are all proved, with sharp starting points.</td>
</tr>
<tr>
<td width="50%" valign="top"><a href="solves/oeis-a111773/paper.pdf"><picture><img src="assets/papers/oeis-a111773-card.png" alt="First page of the OEIS A111773 paper" width="100%"></picture></a><br><a href="solves/oeis-a111773/README.md"><strong>OEIS A111773 (2005): a(p) ≡ 1 (mod p) for average systems, proved</strong></a><br><a href="https://oeis.org/A111773">OEIS A111773</a> · Full proof · Lean 4<br>Schroeppel's average systems (x∗x = x, commutative, medial) on p labelled points: the count is 1 mod p for every odd prime. The midpoint (x+y)/2 is the only translation-invariant one.</td>
<td width="50%" valign="top"></td>
</tr>
</table>

## Verification Ledger

| Problem and source | Result | Lean 4 axioms | Referees | Artifacts |
|---|---|---|---|---|
| [Finch's Conjecture 23](solves/finch-conjecture-23/README.md) · [2610.34300v1](https://arxiv.org/abs/2610.34300v1) | Proof (k ≥ 3) + counterexample (k = 2) | `propext`, `Classical.choice`, `Quot.sound` | Claude (independent instance); OpenAI GPT model | [PDF](solves/finch-conjecture-23/paper.pdf) · [Lean](solves/finch-conjecture-23/Proof.lean) · [Proof](solves/finch-conjecture-23/PROOF.md) · [Python](solves/finch-conjecture-23/verify.py) · [Review 1](solves/finch-conjecture-23/REVIEW.md) · [Review 2](solves/finch-conjecture-23/review_gpt/REVIEW_GPT.md) |
| [Chocolate numbers, Conjecture 1](solves/chocolate-numbers-conjecture-1/README.md) · [1509.06093](https://arxiv.org/abs/1509.06093) | Full proof (all primes) | `propext`, `Classical.choice`, `Quot.sound` (full statement) | Claude (2 independent instances); second family pending | [PDF](solves/chocolate-numbers-conjecture-1/paper.pdf) · [Lean](solves/chocolate-numbers-conjecture-1/Proof.lean) · [Proof](solves/chocolate-numbers-conjecture-1/PROOF.md) · [Python](solves/chocolate-numbers-conjecture-1/verify.py) · [Review 1](solves/chocolate-numbers-conjecture-1/review_claude_1/REVIEW.md) · [Review 2](solves/chocolate-numbers-conjecture-1/review_claude_2/REVIEW.md) |
| [A317896 columns 2–4, empirical recurrences](solves/oeis-a317896-recurrences/README.md) · [A317896](https://oeis.org/A317896) | Full proof (k = 2, 3, 4) | `propext`, `Classical.choice`, `Quot.sound` (kernel `decide`, no `native_decide`) | pending | [PDF](solves/oeis-a317896-recurrences/paper.pdf) · [Proof](solves/oeis-a317896-recurrences/PROOF.md) · [Lean](solves/oeis-a317896-recurrences/Proof.lean) · [Python](solves/oeis-a317896-recurrences/check.py) |
| [Nowak's Conjecture 4.6](solves/nowak-conjecture-4-6/README.md) · [1908.04966](https://arxiv.org/abs/1908.04966) | Full proof (all k) | `propext`, `Classical.choice`, `Quot.sound` (matrix classification) | Proof: OpenAI GPT model; checked by Claude | [PDF](solves/nowak-conjecture-4-6/paper.pdf) · [Lean](solves/nowak-conjecture-4-6/Proof.lean) · [Proof](solves/nowak-conjecture-4-6/PROOF.md) · [Python](solves/nowak-conjecture-4-6/verify.py) |
| [Brent–Glasser–Guttmann integrality](solves/bgg-integrality-conjecture/README.md) · [1812.00316](https://arxiv.org/abs/1812.00316) | Full proof (all k) | `propext`, `Classical.choice`, `Quot.sound` (full integrality theorem from the paper's recurrence) | Claude (independent instance) | [PDF](solves/bgg-integrality-conjecture/paper.pdf) · [Lean](solves/bgg-integrality-conjecture/BggFull.lean) · [Proof](solves/bgg-integrality-conjecture/PROOF.md) · [Python](solves/bgg-integrality-conjecture/verify.py) · [Review](solves/bgg-integrality-conjecture/review_claude_1/REVIEW.md) |
| [A165393, empirical recurrence](solves/oeis-a165393/README.md) · [A165393](https://oeis.org/A165393) | Full proof (closed form 62n−130) | `propext`, `Classical.choice`, `Quot.sound` | Proof: OpenAI GPT model; checked by Claude | [PDF](solves/oeis-a165393/paper.pdf) · [Lean](solves/oeis-a165393/lean/Main.lean) · [Proof](solves/oeis-a165393/PROOF.md) · [Python](solves/oeis-a165393/verify_a165393.py) |
| [A165374, empirical recurrence](solves/oeis-a165374/README.md) · [A165374](https://oeis.org/A165374) | Full proof (n ≥ 11, sharp) + g.f. | `propext`, `Classical.choice`, `Quot.sound` (kernel `decide`, no `native_decide`) | Proof: OpenAI GPT model; checked by Claude | [PDF](solves/oeis-a165374/paper.pdf) · [Lean](solves/oeis-a165374/lean/Main.lean) · [Proof](solves/oeis-a165374/PROOF.md) · [Python](solves/oeis-a165374/check.py) |
| [A165381, empirical recurrence](solves/oeis-a165381/README.md) · [A165381](https://oeis.org/A165381) | Full proof (closed form 400n²−2160n+3268, n ≥ 6) + g.f. | `propext`, `Classical.choice`, `Quot.sound` (kernel `decide`, no `native_decide`) | Proof: OpenAI GPT model; checked by Claude | [PDF](solves/oeis-a165381/paper.pdf) · [Lean](solves/oeis-a165381/lean/Main.lean) · [Proof](solves/oeis-a165381/PROOF.md) · [Python](solves/oeis-a165381/check.py) |
| [A111773, empirical congruence](solves/oeis-a111773/README.md) · [A111773](https://oeis.org/A111773) | Full proof (every odd prime) | `propext`, `Classical.choice`, `Quot.sound` (full statement) | Proof: OpenAI GPT model; checked by Claude | [PDF](solves/oeis-a111773/paper.pdf) · [Lean](solves/oeis-a111773/lean/Main.lean) · [Proof](solves/oeis-a111773/PROOF.md) · [Python](solves/oeis-a111773/check.py) |

## Verification standard

| Gate | What it means here |
|---|---|
| **1. The problem is open** | Before work starts, we check that the conjecture is still unresolved: the latest arXiv version, citing papers, other solved-conjecture collections, and a web search. |
| **2. Statement audit** | A referee compares the Lean definitions, quantifiers and boundary cases with the source paper. |
| **3. Lean kernel check** | A full Lean 4 + Mathlib proof with no `sorry` and no `native_decide`. `#print axioms` must list only `propext`, `Classical.choice` and `Quot.sound`. |
| **4. Independent referees** | Separate AI instances re-derive the proof line by line. For Finch, one is a Claude instance and one is an OpenAI GPT model. Each writes its own checking code. |
| **5. Independent calculation** | Standalone Python programs check the statement with exact arithmetic. |

The referees are AI models. Their agreement is evidence of correctness, not a guarantee.

## Reproducing

Use **Lean 4.36.0** (`leanprover/lean4:v4.36.0`) with Mathlib. From inside a Lake project that depends on Mathlib:
```bash
lake env lean solves/finch-conjecture-23/Proof.lean
```
Expected output:
```
'finch23' depends on axioms: [propext, Classical.choice, Quot.sound]
'finch23_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'finch23_false_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
'G_eq_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
```
**Python checks:** run `python verify.py` and `python review_gpt/audit.py` in the result's folder.

**Paper:** `pdflatex paper.tex`, run twice.

## Attribution and license
- Author: Salio.
- Driver: Claude Opus 5.5 (Anthropic).
- Referees: Claude (independent instance) and an OpenAI GPT model.
- License: code is MIT; text, papers and images are CC BY 4.0. See [LICENSE](LICENSE).
