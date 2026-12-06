# Fast integer recursion for W_j(z) in Z[z,1/z] from  W^2 = 1 + 4x H(W),
#   H = 8zWW'' - 4zW'^2 + 4WW' - (3/z+4z)W^2  =  4z(W^2)'' + 2(W^2)' - 12 z W'^2 - (3/z+4z) W^2
# (identity: (W^2)'' = 2WW'' + 2W'^2, (W^2)' = 2WW').  Laurent polys stored as (lowexp, dense list).
import sys, time
def _pack(a, B):
    # sum a[i] 2^{B i}, divide and conquer (signed ints allowed)
    L = len(a)
    if L <= 8:
        A = 0
        for c in reversed(a): A = (A << B) + c
        return A
    h = L // 2
    return _pack(a[:h], B) + (_pack(a[h:], B) << (B*h))
def _unpack(C, B, L, out):
    # inverse of _pack for signed digits |d| < 2^{B-2}
    if L <= 8:
        mask = (1 << B) - 1; half = 1 << (B-1); full = 1 << B
        for _ in range(L):
            r = C & mask
            if r >= half: r -= full
            out.append(r); C = (C - r) >> B
        return
    h = L // 2; hb = B*h
    low = C & ((1 << hb) - 1)
    if low >= (1 << (hb-1)): low -= (1 << hb)
    _unpack(low, B, h, out)
    _unpack((C - low) >> hb, B, L-h, out)
def kmul(a, b):
    if not a or not b: return []
    m = (max(abs(x) for x in a) or 1) * (max(abs(x) for x in b) or 1) * min(len(a), len(b))
    B = m.bit_length() + 3
    out = []
    _unpack(_pack(a, B) * _pack(b, B), B, len(a)+len(b)-1, out)
    return out
def L_add(p, q, c=1):
    if not q[1]: return p
    if not p[1]: return (q[0], [c*x for x in q[1]])
    lo = min(p[0], q[0]); hi = max(p[0]+len(p[1]), q[0]+len(q[1]))
    out = [0]*(hi-lo)
    for i,x in enumerate(p[1]): out[p[0]-lo+i] += x
    for i,x in enumerate(q[1]): out[q[0]-lo+i] += c*x
    return (lo, out)
def L_mul(p, q):
    if not p[1] or not q[1]: return (0, [])
    return (p[0]+q[0], kmul(p[1], q[1]))
def L_der(p):
    lo, a = p
    return (lo-1, [(lo+i)*x for i,x in enumerate(a)])
def L_shift(p, s, c=1): return (p[0]+s, [c*x for x in p[1]])
def conv_sym(A, m, lo_index=0):
    """sum_{i=lo..m-lo} A[i]*A[m-i] using symmetry"""
    S = (0, [])
    i, j = lo_index, m - lo_index
    while i < j:
        S = L_add(S, L_mul(A[i], A[j]), 2); i += 1; j -= 1
    if i == j: S = L_add(S, L_mul(A[i], A[i]))
    return S
def run(K):
    w = [(0, [1])]; wp = [(0, [0])]
    for j in range(1, K+1):
        m = j-1
        ww = conv_sym(w, m); wpwp = conv_sym(wp, m)
        H = L_shift(L_der(L_der(ww)), 1, 4)
        H = L_add(H, L_shift(L_der(ww), 0, 2))
        H = L_add(H, L_shift(wpwp, 1, -12))
        H = L_add(H, L_shift(ww, -1, -3)); H = L_add(H, L_shift(ww, 1, -4))
        S = conv_sym(w, j, 1)
        two = L_add(L_shift(H, 0, 4), S, -1)
        assert all(x % 2 == 0 for x in two[1]), j
        wj = (two[0], [x//2 for x in two[1]])
        w.append(wj); wp.append(L_der(wj))
    return w
if __name__ == "__main__":
    K = int(sys.argv[1]); t = time.time()
    w = run(K)
    r = [sum(x[1]) for x in w]
    print("time", time.time()-t); print(r[:6]); print("even:", all(x % 2 == 0 for p in w[1:] for x in p[1]))
