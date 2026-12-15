# Exact mirror of the Lean automaton in Defs.lean (A165374), used to plan kernel checks.
# State: (c0,c1,c2,c3, r01,r02,r03,r12,r13,r23, k0,k1,k2,k3); colours None or 0..3.
import sys
from fractions import Fraction

def R(s, i, j):
    if i == j: return True
    if i > j: i, j = j, i
    return s[4 + {(0,1):0,(0,2):1,(0,3):2,(1,2):3,(1,3):4,(2,3):5}[(i,j)]]

def step(s, x, p):
    c = s[0:4]; K = s[10:14]
    hl = p != 0; vu = p != 4
    eL = x is not None and c[3] == x and hl
    eU = x is not None and c[0] == x and vu
    A = [(eL and R(s, i, 3)) or (eU and R(s, i, 0)) for i in range(4)]
    P = lambda i, j: R(s, i, j) or (A[i] and A[j])
    dies = c[0] is not None and not P(0,1) and not P(0,2) and not P(0,3) and not A[0]
    xK = x is not None and K[x]
    cK = c[0] is not None and K[c[0]]
    badD = dies and (cK or c[1] == c[0] or c[2] == c[0] or c[3] == c[0] or x == c[0])
    if xK or badD: return None
    nK = tuple(K[a] or (dies and c[0] == a) for a in range(4))
    return (c[1], c[2], c[3], x, P(1,2), P(1,3), A[1], P(2,3), A[2], A[3]) + nK

def enc(c): return 0 if c is None else c + 1
def b(x): return 1 if x else 0
def code(s):
    cc = enc(s[0]) + 5*enc(s[1]) + 25*enc(s[2]) + 125*enc(s[3])
    r = sum(b(s[4+i]) << i for i in range(6))
    k = sum(b(s[10+i]) << i for i in range(4))
    return cc + 625*(r + 64*k)

init = (None,)*4 + (False,)*10
ALL = [0,1,2,3]

def adv(vals, p, v):
    out = {}
    order = []
    for s, m in v:
        for x in vals:
            t = step(s, x, p)
            if t is None: continue
            if t in out: out[t] += m
            else: out[t] = m; order.append(t)
    return [(t, out[t]) for t in order]

def first(p): return [0] if p == 0 else [1] if p == 4 else ALL
def last(p): return [2] if p == 0 else [3] if p == 4 else ALL

def row(v, allowed):
    for p in range(5): v = adv(allowed(p), p, v)
    return v
def suf(v):
    v = row(v, last)
    for p in range(4): v = adv([None], p, v)
    return v
def total(v): return sum(m for _, m in v)

if __name__ == "__main__":
    W = [row([(init, 1)], first)]
    for k in range(40): W.append(row(W[-1], lambda p: ALL))
    b_ = [int(l.split()[1]) for l in open('../b.txt') if l.strip() and not l.startswith('#')]
    print([total(suf(W[k])) for k in range(6)])
    print("match", all(total(suf(W[k])) == b_[k] for k in range(30)))
    print("sizes", [len(w) for w in W[:12]])
    states = sorted(set(s for w in W for s, _ in w), key=code)
    print("states", len(states))
    idx = {s: i for i, s in enumerate(states)}
    def vec(w):
        a = [0]*len(states)
        for s, m in w: a[idx[s]] = m
        return a
    V = [vec(w) for w in W]
    co = [8, -25, 38, -28, 8]
    def Rv(k):  # W_{k+5} - 8W_{k+4} + 25 W_{k+3} - 38 W_{k+2} + 28 W_{k+1} - 8 W_k
        return [V[k+5][i] - 8*V[k+4][i] + 25*V[k+3][i] - 38*V[k+2][i] + 28*V[k+1][i] - 8*V[k][i]
                for i in range(len(states))]
    for k in range(0, 12):
        r = Rv(k); print(k, "nonzero", sum(1 for x in r if x), "max", max(abs(x) for x in r))
