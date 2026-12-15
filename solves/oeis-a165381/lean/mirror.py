# Exact mirror of the Lean automaton in Defs.lean (A165381), used to plan kernel checks.
# State: (c0,c1,c2, d0,d1,d2, r01,r02,r12, k0,k1,k2,k3); slot 0 = 3 back (up), slot 2 = 1 back (left).

def step(s, x, p):
    c0, c1, c2, d0, d1, d2, r01, r02, r12 = s[:9]; K = s[9:13]
    e0 = x is not None and c0 == x and p != 3
    e2 = x is not None and c2 == x and p != 0
    A0 = e0 or (e2 and r02)
    A1 = (e0 and r01) or (e2 and r12)
    A2 = (e0 and r02) or e2
    p01 = r01 or (A0 and A1); p02 = r02 or (A0 and A2); p12 = r12 or (A1 and A2)
    dies = c0 is not None and not p01 and not p02 and not A0
    xK = x is not None and K[x]
    cK = c0 is not None and K[c0]
    badD = dies and (cK or c1 == c0 or c2 == c0 or x == c0)
    if xK or badD or d0 + e0 > 3 or d2 + e2 > 3: return None
    nK = tuple(K[a] or (dies and c0 == a) for a in range(4))
    return (c1, c2, x, d1, d2 + e2, e0 + e2, p12, A1, A2) + nK

def enc(c): return 0 if c is None else c + 1
def b(x): return 1 if x else 0
def code(s):
    return enc(s[0]) + 5*enc(s[1]) + 25*enc(s[2]) + 125*(s[3] + 4*s[4] + 16*s[5] + 64*(
        b(s[6]) + 2*b(s[7]) + 4*b(s[8]) + 8*(b(s[9]) + 2*b(s[10]) + 4*b(s[11]) + 8*b(s[12]))))

init = (None, None, None, 0, 0, 0) + (False,)*7
ALL = [0, 1, 2, 3]

def adv(vals, p, v):
    out = {}; order = []
    for s, m in v:
        for x in vals:
            t = step(s, x, p)
            if t is None: continue
            if t in out: out[t] += m
            else: out[t] = m; order.append(t)
    return [(t, out[t]) for t in order]

def first(p): return [0] if p == 0 else [1] if p == 3 else ALL
def last(p): return [2] if p == 0 else [3] if p == 3 else ALL
def row(v, allowed):
    for p in range(4): v = adv(allowed(p), p, v)
    return v
def suf(v):
    v = row(v, last)
    for p in range(3): v = adv([None], p, v)
    return v
def total(v): return sum(m for _, m in v)

if __name__ == "__main__":
    W = [row([(init, 1)], first)]
    for k in range(30): W.append(row(W[-1], lambda p: ALL))
    b_ = [int(l.split()[1]) for l in open('../b.txt') if l.strip() and not l.startswith('#')]
    print([total(suf(W[k])) for k in range(8)])
    print("match", all(total(suf(W[k])) == b_[k] for k in range(25)))
    print("sizes", [len(w) for w in W[:12]])
    keys = [[code(s) for s, _ in w] for w in W]
    print("same order from", min(k for k in range(25) if all(keys[j] == keys[k] for j in range(k, 25))))
    states = sorted(set(s for w in W for s, _ in w), key=code)
    idx = {s: i for i, s in enumerate(states)}
    V = []
    for w in W:
        a = [0]*len(states)
        for s, m in w: a[idx[s]] = m
        V.append(a)
    for d, co in [(3, [1, -3, 3, -1]), (4, [1, -4, 6, -4, 1])]:
        for k in range(0, 14):
            r = [sum(co[i]*V[k+d-i][j] for i in range(d+1)) for j in range(len(states))]
            print(d, k, "nonzero", sum(1 for x in r if x))
    v = W[4]; sz = []
    for p in range(4): v = adv(ALL, p, v); sz.append(len(v))
    print("intermediate", sz, "max code", max(code(s) for s in states))
