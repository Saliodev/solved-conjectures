# Test: g D-polynomial mod p  =>  B A' - A B' = K x^[p-1] in F_p[x]/(x^p) (divided-power coords).
def test(p):
    q=lambda i:(4*i*i-2*i-1)%p
    c=[1]
    for i in range(p): c.append(c[-1]*q(i)%p)
    K=c[p]
    A=[0]*p; B=[0]*p
    for r in range(p):
        if 2*r<p: A[2*r]=c[r]
        else: B[2*r-p]=c[r]
    d=lambda f:f[1:]+[0]
    def mul(f,g):  # divided powers: x^[a]x^[b]=C(a+b,a)x^[a+b], truncated
        from math import comb
        h=[0]*p
        for a in range(p):
            for b in range(p-a):
                h[a+b]=(h[a+b]+comb(a+b,a)*f[a]*g[b])%p
        return h
    W=[(x-y)%p for x,y in zip(mul(B,d(A)),mul(A,d(B)))]
    W[p-1]=(W[p-1]-K)%p
    return K, any(W), W
for p in [3,7,13,17,23,37,43,47,53,67,73,83,97,103,107,113,127,137,157,163,167,173,193,197]:
    assert p%5 in (2,3)
    K,bad,W=test(p); print(p,'K',K,'condition fails' if bad else 'HOLDS', [i for i,w in enumerate(W) if w][:5])
