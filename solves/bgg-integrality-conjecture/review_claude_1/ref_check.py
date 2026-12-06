"""Independent referee checks (written from scratch; does not import or copy the author's scripts).
Usage: python ref_check.py [K=60] [KM=400]
"""
import sys, time
from fractions import Fraction as F
from math import comb
import sympy as sp

K  = int(sys.argv[1]) if len(sys.argv) > 1 else 60
KM = int(sys.argv[2]) if len(sys.argv) > 2 else 400
allok = True
def rep(name, ok):
    global allok; allok &= bool(ok); print(("PASS " if ok else "FAIL ") + name, flush=True)

def poch(a, m):
    r = F(1)
    for i in range(m): r *= a + i
    return r

# ---------- (A) d_k straight from Thm 3 + Cor 10 ----------
t0 = time.time()
N = 2*K + 2
mu = [F(0)]*(N+1)                       # mu(h) = -sum B_{2k}/(2k)! h^{2k-1}
for k in range(1, N//2 + 2):
    if 2*k-1 <= N:
        b = sp.bernoulli(2*k); mu[2*k-1] = -F(int(b.p), int(b.q)) / F(sp.factorial(2*k))
e = [F(0)]*(N+1); e[0] = F(1)           # exp(mu): n e_n = sum_k k mu_k e_{n-k}
for m in range(1, N+1):
    e[m] = sum(k*mu[k]*e[m-k] for k in range(1, m+1)) / m
rep("exp(mu) starts 1,-1/12,1/288,67/51840", e[:4] == [1, F(-1,12), F(1,288), F(67,51840)])
c = []
for m in range(N+1):
    s = sum(e[m-j]*poch(F(2*m-4*j+3, 2), 2*j)/(4**j*sp.factorial(j)) for j in range(m+1))
    c.append((-1)**m * F(s))
rep("c_0..c_5 match paper", c[:6] == [1, F(-5,48), F(-479,4608), F(-15313,3317760), F(710401,127401984), F(-3532731539,214035333120)])
dA = [sum((-1)**j * c[j]*c[2*k-j] for j in range(2*k+1)) for k in range(K+1)]
rep("odd convolutions vanish (sanity)", all(sum((-1)**j*c[j]*c[m-j] for j in range(m+1)) == 0 for m in range(1, N, 2)))
print("   d_0..d_3 (Cor10) =", dA[:4], " (%.1fs)" % (time.time()-t0))

# ---------- (B) d_k from (rho-rec1) directly, formal re-expansion n -> n-i ----------
def binser(a, i, L):   # coefficients of (1 - i h)^(-a) up to h^L
    out = [F(1)]
    for t in range(1, L+1): out.append(out[-1]*(a + t - 1)/t * i)
    return out
def mulpoly(p, q, L):
    r = [F(0)]*(L+1)
    for i, x in enumerate(p):
        if x == 0: continue
        for j, y in enumerate(q):
            if i+j > L: break
            r[i+j] += x*y
    return r
# h^3 * coefficients of sigma-rec1 (sigma_n = n rho_n):  sigma rec derived here from rho-rec1 by dividing out
hA = [2, -5, 3]                       # h^3 n(n-1)(2n-3) = (1-h)(2-3h)
p31 = sp.Poly(sp.expand(-(2-sp.Symbol('h'))*(3-5*sp.Symbol('h')+sp.Symbol('h')**2)), sp.Symbol('h'))
h = sp.Symbol('h'); nn = 1/h
coef = [sp.expand(h**3*nn*(nn-1)*(2*nn-3)), sp.expand(-h**3*(2*nn-1)*(3*nn**2-5*nn+1)),
        sp.expand(h**3*(2*nn-3)*(3*nn**2-5*nn+1)), sp.expand(-h**3*(nn-2)*(nn-3)*(2*nn-1))]
coefl = [[F(int(sp.Poly(cc, h).coeff_monomial(h**t))) for t in range(4)] for cc in coef]
# check sigma-rec equals rho-rec1 / n... : n(n-1)(2n-3) sigma_n = rho-rec LHS etc.
n_ = sp.Symbol('n')
rho_c = [n_**2*(n_-1)*(2*n_-3), -(n_-1)*(2*n_-1)*(3*n_**2-5*n_+1), (n_-2)*(2*n_-3)*(3*n_**2-5*n_+1), -(n_-2)*(n_-3)**2*(2*n_-1)]
sig_c = [n_*(n_-1)*(2*n_-3), -(2*n_-1)*(3*n_**2-5*n_+1), (2*n_-3)*(3*n_**2-5*n_+1), -(n_-2)*(n_-3)*(2*n_-1)]
rep("sigma-rec1 == rho-rec1 with rho_m = sigma_m/m", all(sp.expand(rho_c[i] - sig_c[i]*(n_-i)) == 0 for i in range(4)))
def T(j, L):  # h^3 n^{a} * Op[n^{-a}],  a=j+1/2,  as series in h
    a = F(2*j+1, 2); tot = [F(0)]*(L+1)
    for i in range(4):
        s = mulpoly(coefl[i], binser(a, i, L), L)
        tot = [x+y for x, y in zip(tot, s)]
    return tot
Ts = [T(j, K+3) for j in range(K+1)]
rep("Op[n^{-1/2-j}]: h^0,h^1 coefficients vanish and h^2 coefficient = 8j (j<=K)",
    all(Ts[j][0] == 0 and Ts[j][1] == 0 and Ts[j][2] == 8*j for j in range(K+1)))
dB = [F(1)]
for k in range(1, K+1):
    dB.append(-sum(dB[j]*Ts[j][k+2-j] for j in range(k)) / Ts[k][2])
rep("Cor10 d_k == formal solution of (rho-rec1), k<=%d" % K, dA == dB)

# ---------- (C) Formal Pinney series: verify Lemma A myself, then solve 4V^2 = 1 + h E(V) over Q ----------
z, m, g = sp.symbols('z m g', positive=True)
Vf = sp.Function('V')(z)
Y = sp.sqrt(z)*m**sp.Rational(-3, 2)*Vf
Pin = 2*Y*Y.diff(z, 2) - Y.diff(z)**2 - 4*(m/z + sp.Rational(1, 4))*Y**2 + 1/m**2
EV = 2*z*Vf*Vf.diff(z, 2) - z*Vf.diff(z)**2 + Vf*Vf.diff(z) - sp.Rational(3, 4)/z*Vf**2 - z*Vf**2
rep("Lemma A identity", sp.simplify(sp.expand(Pin + m**-2*(4*Vf**2 - 1 - EV/m))) == 0)

# Laurent polynomials in z as dict exp->Fraction
def padd(*ps):
    r = {}
    for p in ps:
        for k, v in p.items(): r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0}
def pmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items(): r[a+b] = r.get(a+b, 0) + x*y
    return {k: v for k, v in r.items() if v != 0}
def psc(p, s, sh=0): return {k+sh: v*s for k, v in p.items() if v*s != 0}
def pd(p): return {k-1: v*k for k, v in p.items() if k != 0}
t0 = time.time()
Vs = [{0: F(1, 2)}]; dV = [{}]; ddV = [{}]
for k in range(1, K+1):
    # [h^{k-1}] E(V) = sum_{i+j=k-1} 2z V_i V_j'' - z V_i' V_j' + V_i V_j' - (3/4)z^{-1} V_i V_j - z V_i V_j
    acc = {}
    for i in range(k):
        j = k-1-i
        acc = padd(acc, psc(pmul(Vs[i], ddV[j]), 2, 1), psc(pmul(dV[i], dV[j]), -1, 1), pmul(Vs[i], dV[j]),
                   psc(pmul(Vs[i], Vs[j]), F(-3, 4), -1), psc(pmul(Vs[i], Vs[j]), -1, 1))
    for i in range(1, k): acc = padd(acc, psc(pmul(Vs[i], Vs[k-i]), -4))
    Vk = psc(acc, F(1, 4))          # 4*(2 V_0 V_k) = 4 V_k
    Vs.append(Vk); dV.append(pd(Vk)); ddV.append(pd(pd(Vk)))
Ws = [psc(Vs[k], 2*64**k) for k in range(K+1)]
rep("W_k = 2*64^k V_k has integer coeffs, all even for 1<=k<=%d" % K,
    all(all(v.denominator == 1 and v.numerator % 2 == 0 for v in Ws[k].values()) for k in range(1, K+1)))
r = [int(sum(Ws[k].values())) for k in range(K+1)]
rep("W_k(1) == 64^k d_k(Cor10), k<=%d" % K, all(r[k] == 64**k*dA[k] for k in range(K+1)))
print("   r_0..r_6 =", r[:7], " (%.1fs)" % (time.time()-t0))
rep("W_1 = -6/z - 8z", Ws[1] == {-1: -6, 1: -8})

# ---------- (D) mod 32 claims ----------
rep("r_k == (-7)^k C(2k,k) + 16[k=2] mod 32 and == C(2k,k) mod 32 (k>=3), k<=%d (W)" % K,
    all((r[k] - (-7)**k*comb(2*k, k) - 16*(k == 2)) % 32 == 0 for k in range(K+1)) and
    all((r[k]-comb(2*k, k)) % 32 == 0 for k in range(3, K+1)))
# longer range via the formal recurrence (B), exact rationals
t0 = time.time()
TsM = [T(j, KM+3) for j in range(KM+1)]
dM = [F(1)]
for k in range(1, KM+1):
    dM.append(-sum(dM[j]*TsM[j][k+2-j] for j in range(k)) / TsM[k][2])
rM = [x*64**k for k, x in enumerate(dM)]
rep("r_k integer for k<=%d (via formal recurrence)" % KM, all(x.denominator == 1 for x in rM))
rep("r_k == C(2k,k) mod 32 for 3<=k<=%d" % KM, all((int(rM[k]) - comb(2*k, k)) % 32 == 0 for k in range(3, KM+1)))
rep("r_k < 0 for 3<=k<=%d (observation)" % KM, all(rM[k] < 0 for k in range(3, KM+1)))
print("   (%.1fs)" % (time.time()-t0))

# ---------- (E) rho-rec1 holds for the true rho_n (exact, G symbolic) ----------
G = sp.Symbol('G')
a = [sp.Integer(1), sp.Integer(1)]; b = [G, G-1]
for nn_ in range(2, 40):
    a.append(sp.Rational(1, nn_)*((2*nn_-1)*a[-1] - (nn_-2)*a[-2]))
    b.append(sp.expand(sp.Rational(1, nn_)*((2*nn_-1)*b[-1] - (nn_-2)*b[-2] + (1 if nn_ == 2 else 0))))
rho = [sp.expand(a[i]*b[i]) for i in range(40)]
rep("rho_2 = (9G-6)/4", sp.expand(rho[2] - (9*G-6)/4) == 0)
rep("(rho-rec1) holds exactly for 3<=n<40 (G symbolic)",
    all(sp.expand(sum(rho_c[i].subs(n_, nn_)*rho[nn_-i] for i in range(4))) == 0 for nn_ in range(3, 40)))
# general proof for n>=4: symmetric square of the 3-term recurrence
p0, p1, q0, q1 = sp.symbols('p0 p1 q0 q1')
def ext(x0, x1):   # x_{n-3}, x_{n-2} -> x_{n-1}, x_n  (recurrence at n-1 and n)
    x2 = ((2*(n_-1)-1)*x1 - (n_-3)*x0)/(n_-1)
    x3 = ((2*n_-1)*x2 - (n_-2)*x1)/n_
    return [x0, x1, x2, x3]
U = ext(p0, p1); Vv = ext(q0, q1)
prod = [U[3-i]*Vv[3-i] for i in range(4)]   # index i -> rho_{n-i}
rep("(rho-rec1) is an identity for products of solutions of the 3-term recurrence (generic n)",
    sp.simplify(sum(rho_c[i]*prod[i] for i in range(4))) == 0)

# ---------- (F) Identities 1 and 2 (own implementation, exact field arithmetic) ----------
from sympy.polys.fields import field
from sympy import QQ
t0 = time.time()
Kf, Z, Nn, P, D = field("Z,Nn,P,D", QQ)
DD = (D**2 + 4*(Nn/Z + QQ(1, 4))*P**2 - 1/Nn**2)/(2*P)
def delta(f): return f.diff(Z) + D*f.diff(P) + DD*f.diff(D)
def ladder(Yv, dY, mm): return (((Z+2*mm)*Yv - Z*dY)**2 - Z**2/mm**2)/(4*(mm-1)**2*Yv)
def pinney(Yv, mm):
    d1 = delta(Yv); d2 = delta(d1)
    return 2*Yv*d2 - d1**2 - 4*(mm/Z + QQ(1, 4))*Yv**2 + 1/mm**2
rep("Pinney_n(P) = 0 under delta (consistency)", pinney(P, Nn) == 0)
S1 = ladder(P, D, Nn)
rep("Identity 1: Pinney_{n-1}(R_n P) = 0", pinney(S1, Nn-1) == 0)
S2 = ladder(S1, delta(S1), Nn-1)
rep("Pinney_{n-2}(S2) = 0 (extra)", pinney(S2, Nn-2) == 0)
S3 = ladder(S2, delta(S2), Nn-2)
nsy = lambda ex: ex  # coefficients as field elements
cR = [Nn**2*(Nn-1)*(2*Nn-3), -(Nn-1)*(2*Nn-1)*(3*Nn**2-5*Nn+1), (Nn-2)*(2*Nn-3)*(3*Nn**2-5*Nn+1), -(Nn-2)*(Nn-3)**2*(2*Nn-1)]
rec = cR[0]*P + cR[1]*S1 + cR[2]*S2 + cR[3]*S3
num, den = rec.numer, rec.denom
print("   rec denominator:", sp.factor(den.as_expr()))
for nm, f in [("S1", S1), ("S2", S2), ("S3", S3), ("rec", rec)]:
    print("   %s denominator: %s" % (nm, sp.factor(f.denom.as_expr())))
numz1 = sp.expand(num.as_expr().subs(sp.Symbol('Z'), 1))
rep("Identity 2: numerator of rec vanishes at z=1", numz1 == 0)
rep("rec is NOT identically 0 for general z (sanity: z=1 essential)", num != 0)
print("   (%.1fs)" % (time.time()-t0))

# ---------- (G) numerical sanity of Cor 10 against true rho_n ----------
import mpmath as mp
mp.mp.dps = 60
ok = True
for nn_ in [200, 2000]:
    an = mp.e**-1*mp.hyp1f1(nn_+1, 2, 1)
    bn = -mp.gamma(nn_)*mp.hyperu(nn_, 0, 1)
    lhs = -2*mp.mpf(nn_)**1.5*an*bn
    rhs = sum(mp.mpf(dA[k].numerator)/dA[k].denominator*mp.mpf(nn_)**(-k) for k in range(8))
    print("   n=%d: -2n^{3/2} rho_n = %s, sum_{k<8} d_k n^-k = %s, diff=%s" % (nn_, mp.nstr(lhs, 25), mp.nstr(rhs, 25), mp.nstr(lhs-rhs, 3)))
    d8 = mp.mpf(dA[8].numerator)/dA[8].denominator
    ratio = (lhs-rhs)/(d8*mp.mpf(nn_)**-8)
    print("   ratio diff/(d_8 n^-8) = %s" % mp.nstr(ratio, 6))
    ok &= abs(ratio-1) < 0.1
ok &= abs(mp.e**-1*mp.hyp1f1(6, 2, 1) - mp.mpf(a[5].p)/a[5].q) < 1e-40
rep("Cor 10 matches true rho_n numerically (n=200,2000)", ok)
print("ALL PASS" if allok else "SOME FAILURES")
