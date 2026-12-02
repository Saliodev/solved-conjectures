# Proof of Hardin's empirical recurrences for columns k=2,3,4 of A317896

T(n,k) counts the n x k 0/1 arrays whose upper-left entry is 0 and in which every entry differs from 2, 3 or 4 of its neighbours. The neighbours are those up, down, left, right and on the antidiagonal, at (r-1,c+1) and (r+1,c-1). check.py brute-forces small n to confirm this reading, and it reproduces all of the listed OEIS terms.

**Transfer matrix.** Take the state to be a pair of consecutive rows (p,c). There are D = 4^k such states. Whether row c is valid depends only on p, c and the next row. So for n >= 2 we have a(n) = s^T M^(n-2) f, where s, M and f are fixed objects of dimension D.

**Lemma.** Let P(x) = x^L - sum_i c_i x^(L-i) be the claimed recurrence polynomial. Then for n >= L+2,

b(n) = a(n) - sum_i c_i a(n-i) = s^T M^(n-2-L) P(M) f.

By Cayley-Hamilton, b satisfies a linear recurrence of order <= D. It follows that b(n) = 0 for D consecutive values n = n0+1, ..., n0+D implies b(n) = 0 for every n > n0.

**Computation.** check.py computes a(n) exactly with integer DP up to n0+D and checks those D values:
- k=2 (A317890): order 5, holds for n>6. Checked n = 7..22.
- k=3 (A317891): order 16, holds for n>18. Checked n = 19..82.
- k=4 (A317892): order 54, holds for n>56. Checked n = 57..312.

All three recurrences are therefore **proved** with Hardin's stated ranges. Those ranges are sharp: the recurrence fails at n=6 for k=2, at n=17 and 18 for k=3, and at n=55 and 56 for k=4.
