# Independent check of Finch (arXiv 2610.34300v1) Conjecture 23 at small k, using Defs 15, 21, 22 verbatim.
from math import ceil
def seq(k, L):
    x = [None] + [0]*(k-1) + [1]          # 1-indexed
    while len(x) <= L: x.append((x[-1] + x[len(x)-k]**2) % 3)
    return x
def z_and_mu(k, L):
    x = seq(k, L); G = ceil((k-1)/4)
    zeros = [n for n in range(k+1, L+1) if x[n] == 0]
    z = None
    for i in range(len(zeros)-G):            # run starting at zeros[i] with G gaps of exactly 4, no zeros between
        if all(zeros[i+j+1]-zeros[i+j] == 4 for j in range(G)):
            z = zeros[i+G]; break
    last = max([n for n in range(5, L+1) if x[n] != x[n-4]], default=None)   # mu+4 = last disagreement index
    mu = 0 if last is None else last-4
    return x, z, mu
x, z, mu = z_and_mu(2, 200)
print("k=2 first terms:", x[1:13], " z =", z, " mu =", mu, " z-mu =", z-mu, " x_{z-2}, x_{z-6} =", x[z-2], x[z-6])
for k in (3, 6, 7, 10, 11, 14, 15, 19):
    _, z, mu = z_and_mu(k, 200000)
    print(f"k={k}: z={z} mu={mu} z-mu={None if z is None else z-mu}")
