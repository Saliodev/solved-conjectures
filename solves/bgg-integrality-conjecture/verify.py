"""
verify.py -- machine checks for PROOF.md (BGG integrality conjecture, arXiv:1812.00316).

Checks
 (1) Pinney substitution: with P = n^{-3/2} z^{1/2} v(z), Pinney_n(P) is proportional to
     4v^2 - 1 - (1/n) E(v); and with w = 2v, h = 64x:  w^2 = 1 + 4x H(w).
 (2) Identity 1 (exact, in Q(z,n,P,P')): the down-ladder R_n maps Pinney_n solutions to Pinney_{n-1}.
 (3) Identity 2 (exact): P, R_n P, R_{n-1}R_n P, R_{n-2}R_{n-1}R_n P satisfy the paper's
     4-term recurrence (rho-rec1) at z = 1; denominators of the reduced forms.
 (4) Uniqueness coefficient: sigma-rec1 applied to n^{-1/2-k} has leading term 8k n^{-k-3/2+...}.
 (5) Integer recursion for w_j(z) in Z[z,1/z]: all w_j (j>=1) even; r_k := w_k(1).
 (6) r_k equals the paper's r_k from Cor. 16/17 recursion (k <= K) and from Cor. 10 / Thm 3 (k <= KC).
 (7) Congruences: w == (1+4xg)^{-1/2} mod 16 coefficientwise (g = 3/z+4z);
     r_k == (-7)^k C(2k,k) + 16[k=2] (mod 32); r_k == C(2k,k) (mod 32) for k >= 3.
Usage: python verify.py [K=200] [KC=40]
"""
import sys, time
from fractions import Fraction as Fr
from math import comb, factorial
import sympy
from sympy import QQ, symbols
from sympy.polys.fields import field

K  = int(sys.argv[1]) if len(sys.argv) > 1 else 200
KC = int(sys.argv[2]) if len(sys.argv) > 2 else 40
ok_all = True
def report(name, ok):
    global ok_all
    ok_all &= bool(ok)
    print(("PASS " if ok else "FAIL ") + name, flush=True)

# ---------- (1) Pinney substitution ----------
z_, n_ = sympy.symbols('z n', positive=True)
v = sympy.Function('v')(z_)
Qs = n_/z_ + sympy.Rational(1, 4)
Ps = n_**sympy.Rational(-3, 2) * sympy.sqrt(z_) * v
pin = 2*Ps*Ps.diff(z_, 2) - Ps.diff(z_)**2 - 4*Qs*Ps**2 + 1/n_**2
E = 2*z_*v*v.diff(z_, 2) - z_*v.diff(z_)**2 + v*v.diff(z_) - sympy.Rational(3, 4)/z_*v**2 - z_*v**2
target = -(4*v**2 - 1 - E/n_) / n_**2
report("(1a) Pinney_n(n^{-3/2} z^{1/2} v) = -(4v^2 - 1 - E(v)/n)/n^2", sympy.simplify(pin - target) == 0)
x_ = sympy.symbols('x')
wv = sympy.Function('w')(z_)
Ew = E.subs(v, wv/2).doit()
Hw = 8*z_*wv*wv.diff(z_, 2) - 4*z_*wv.diff(z_)**2 + 4*wv*wv.diff(z_) - 3*wv**2/z_ - 4*z_*wv**2
# 4v^2 - 1 - h E(v) with v=w/2, h=64x  equals  w^2 - 1 - 4x H(w)
report("(1b) w=2v, h=64x: 4v^2-1-hE(v) == w^2-1-4xH(w)",
       sympy.simplify((wv**2 - 1 - 64*x_*Ew) - (wv**2 - 1 - 4*x_*Hw)) == 0)

# ---------- (2),(3) ladder identities, exact rational-function arithmetic ----------
Kf, z, n, P, D1 = field("z,n,P,D1", QQ)
def Q(m): return m/z + QQ(1, 4)
def Dtot(e, m):
    P2 = (D1**2 + 4*Q(m)*P**2 - 1/m**2)/(2*P)     # P'' from Pinney_m
    return e.diff(z) + e.diff(P)*D1 + e.diff(D1)*P2
def R(m, A, Ap): return (((z+2*m)*A - z*Ap)**2 - z**2/m**2)/(4*(m-1)**2*A)
S1 = R(n, P, D1); S1p = Dtot(S1, n); S1pp = Dtot(S1p, n)
report("(2) Identity 1: Pinney_{n-1}(R_n P) == 0 in Q(z,n,P,P')",
       2*S1*S1pp - S1p**2 - 4*Q(n-1)*S1**2 + 1/(n-1)**2 == 0)
P2 = R(n-1, S1, S1p); P2p = Dtot(P2, n); P3 = R(n-2, P2, P2p)
rec = (n**2*(n-1)*(2*n-3)*P - (n-1)*(2*n-1)*(3*n**2-5*n+1)*S1
       + (n-2)*(2*n-3)*(3*n**2-5*n+1)*P2 - (n-2)*(n-3)**2*(2*n-1)*P3)
zs = symbols('z')
report("(3a) Identity 2: numerator of rho-rec1 combination vanishes at z=1",
       sympy.expand(rec.numer.as_expr().subs(zs, 1)) == 0)
print("     reduced denominators: R_nP:", sympy.factor(S1.denom.as_expr()),
      "| P2:", sympy.factor(P2.denom.as_expr()), "| P3:", sympy.factor(P3.denom.as_expr()),
      "| rec:", sympy.factor(rec.denom.as_expr()))
dens_ok = all(set(sympy.factor_list(e.denom.as_expr())[1][i][0] for i in range(len(sympy.factor_list(e.denom.as_expr())[1])))
              <= {symbols('P'), symbols('n'), symbols('n')-1, symbols('n')-2, symbols('n')-3, symbols('z')}
              for e in (S1, P2, P3, rec))
report("(3b) all reduced denominators are products of P, z, n, n-1, n-2, n-3", dens_ok)

# ---------- (4) uniqueness coefficient for sigma-rec1 ----------
k, hh = sympy.symbols('k h', positive=True)
def shifted(mm, order=6):
    # (n-mm)^{-1/2-k} = n^{-1/2-k} (1 - mm h)^{-1/2-k}, h = 1/n
    return sum(sympy.binomial(-sympy.Rational(1, 2)-k, i)*(-mm*hh)**i for i in range(order))
N = 1/hh
op = (N*(N-1)*(2*N-3)*shifted(0) - (2*N-1)*(3*N**2-5*N+1)*shifted(1)
      + (2*N-3)*(3*N**2-5*N+1)*shifted(2) - (N-2)*(N-3)*(2*N-1)*shifted(3))
ser = sympy.expand(sympy.expand_func(op)*hh**3)
coeffs = [sympy.factor(sympy.simplify(ser.coeff(hh, i))) for i in range(0, 3)]
print("     sigma-rec1 on n^{-1/2-k}: coefficients of n^{3-i} n^{-1/2-k}, i=0..2:", coeffs)
report("(4) leading coefficients 0, 0, then nonzero multiple of k",
       coeffs[0] == 0 and coeffs[1] == 0 and sympy.simplify(coeffs[2]/k).free_symbols == set())

# ---------- (5) integer recursion for w ----------
t0 = time.time()
from wfast import run
W = run(K)
r = [sum(p[1]) for p in W]
report(f"(5) w_j in 2Z[z,1/z] for 1<=j<={K} (asserted inside recursion; {time.time()-t0:.0f}s)",
       all(c % 2 == 0 for p in W[1:] for c in p[1]))

# ---------- (6) compare with the paper ----------
def poch(t, m):
    out = Fr(1)
    for i in range(m): out *= (t+i)
    return out
def alpha(j, kk):
    m = kk-j; t = Fr(2*j+1, 2)
    T = lambda l: Fr(0) if l < 0 else poch(t, l)/factorial(l)
    return ((-1 + 3*Fr(2)**(m-1) - 2*3**m)*T(m-1) + (7-17*2**m+17*3**m)*T(m)
            + (-13+38*2**m-33*3**m)*T(m+1) + 6*(1-4*2**m+3*3**m)*T(m+2))
d = [Fr(1)]
for kk in range(1, K+1):
    d.append(sum(alpha(j, kk)*d[j] for j in range(kk))/(8*kk))
report(f"(6a) r_k = w_k(1) equals paper Cor.16 value 64^k d_k for k<={K}",
       all(Fr(r[kk]) == d[kk]*64**kk for kk in range(K+1)))
# Cor 10 / Thm 3: c_m via exp(mu(h)), mu = -sum B_{2k}/(2k)! h^{2k-1}
M = 2*KC
mu = [Fr(0)]*(M+1)
for kk in range(1, M//2+2):
    if 2*kk-1 <= M:
        b = sympy.bernoulli(2*kk); mu[2*kk-1] = -Fr(int(b.p), int(b.q))/factorial(2*kk)
ex = [Fr(0)]*(M+1); ex[0] = Fr(1)          # exp(mu): e' = mu' e
for m in range(1, M+1):
    ex[m] = sum(i*mu[i]*ex[m-i] for i in range(1, m+1))/m
c = [(-1)**m*sum(ex[m-j]*poch(Fr(2*m-4*j+3, 2), 2*j)/(4**j*factorial(j)) for j in range(m+1)) for m in range(M+1)]
d10 = [sum((-1)**j*c[j]*c[2*kk-j] for j in range(2*kk+1)) for kk in range(KC+1)]
report(f"(6b) c_0..c_5 = 1,-5/48,-479/4608,-15313/3317760,710401/127401984,-3532731539/214035333120",
       c[:6] == [Fr(1), Fr(-5, 48), Fr(-479, 4608), Fr(-15313, 3317760), Fr(710401, 127401984), Fr(-3532731539, 214035333120)])
report(f"(6c) Cor.10 d_k = sum (-1)^j c_j c_(2k-j) equals w_k(1)/64^k for k<={KC}",
       all(d10[kk] == Fr(r[kk], 64**kk) for kk in range(KC+1)))

# ---------- (7) congruences ----------
# s = (1+4xg)^{-1/2} = sum_k (-1)^k C(2k,k) g^k x^k, g = 3/z + 4z
def gpow(kk):  # (3/z + 4z)^kk as (lo, list)
    return (-kk, [comb(kk, i)*3**(kk-i)*4**i for i in range(kk+1)])  # exponent -kk+2i ; dense step 2 -> expand
def gpow_dense(kk):
    lo = -kk; out = [0]*(2*kk+1)
    for i in range(kk+1): out[2*i] = comb(kk, i)*3**(kk-i)*4**i
    return (lo, out)
ok16 = True
for kk in range(K+1):
    lo, s = gpow_dense(kk); s = [(-1)**kk*comb(2*kk, kk)*cc for cc in s]
    wl, wc = W[kk]
    full = {}
    for i, cc in enumerate(s): full[lo+i] = full.get(lo+i, 0) + cc
    for i, cc in enumerate(wc): full[wl+i] = full.get(wl+i, 0) - cc
    if any(val % 16 for val in full.values()): ok16 = False; break
report(f"(7a) w == (1+4x(3/z+4z))^(-1/2) mod 16 coefficientwise, k<={K}", ok16)
report(f"(7b) r_k == (-7)^k C(2k,k) + 16[k=2] mod 32, k<={K}",
       all((r[kk] - (-7)**kk*comb(2*kk, kk) - (16 if kk == 2 else 0)) % 32 == 0 for kk in range(K+1)))
report(f"(7c) r_k == C(2k,k) mod 32 for 3<=k<={K}", all((r[kk]-comb(2*kk, kk)) % 32 == 0 for kk in range(3, K+1)))
def v2(a):
    a = abs(a); cnt = 0
    while a % 2 == 0: a //= 2; cnt += 1
    return cnt
print(f"     observation: v2(r_k) == s2(k) for 1<=k<={K}:", all(v2(r[kk]) == bin(kk).count('1') for kk in range(1, K+1)))
print(f"     observation: r_k < 0 for 3<=k<={K}:", all(r[kk] < 0 for kk in range(3, K+1)))
print("r_0..r_7 =", r[:8])
print("ALL CHECKS PASSED" if ok_all else "SOME CHECK FAILED")
