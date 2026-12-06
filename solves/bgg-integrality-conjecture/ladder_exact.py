# Exact (not sampled) verification of the two rational-function identities,
# using sympy's sparse rational function field QQ(z,n,P,D1).
from sympy import QQ
from sympy.polys.fields import field
K, z, n, P, D1 = field("z,n,P,D1", QQ)
def Q(m): return m/z + QQ(1,4)
def d(e, var):
    return e.diff(var)
def Dtot(e, m):
    P2 = (D1**2 + 4*Q(m)*P**2 - 1/m**2)/(2*P)
    return d(e,z) + d(e,P)*D1 + d(e,D1)*P2
def R(m, A, Ap): return (((z+2*m)*A - z*Ap)**2 - z**2/m**2)/(4*(m-1)**2*A)
S1 = R(n,P,D1); S1p = Dtot(S1,n); S1pp = Dtot(S1p,n)
pin = 2*S1*S1pp - S1p**2 - 4*Q(n-1)*S1**2 + 1/(n-1)**2
print("Identity 1: Pinney_{n-1}(R_n P) == 0 :", pin == 0)
P2 = R(n-1,S1,S1p); P2p = Dtot(P2,n); P3 = R(n-2,P2,P2p)
rec = (n**2*(n-1)*(2*n-3)*P - (n-1)*(2*n-1)*(3*n**2-5*n+1)*S1
       + (n-2)*(2*n-3)*(3*n**2-5*n+1)*P2 - (n-2)*(n-3)**2*(2*n-1)*P3)
num = rec.numer; den = rec.denom
# substitute z=1 in numerator polynomial
from sympy import symbols
numz1 = num.as_expr().subs(symbols('z'), 1)
import sympy
print("Identity 2: 4-term recurrence at z=1 :", sympy.expand(numz1) == 0, "(den at z=1 nonzero:", sympy.expand(den.as_expr().subs(symbols('z'),1)) != 0, ")")
# also: does the recurrence hold for general z? (expected: no)
print("holds for general z too?", rec == 0)
print("denominator of rec (factored):", sympy.factor(den.as_expr()))
print("denominator of R_n(P):", sympy.factor(S1.denom.as_expr()), " P2:", sympy.factor(P2.denom.as_expr()))
