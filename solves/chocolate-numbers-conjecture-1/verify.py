# Chocolate numbers B_n mod p: check eventual vanishing and the predicted bound.
# u = sum c_j x^[2j], c_{j+1} = (4j^2-2j-1) c_j. If 4i^2-2i-1 = 0 mod p has root i0 < p,
# then g = -u'/u is a divided-power polynomial of degree <= 2*i0*(p-1)+2*i0-1, so B_n = 0 mod p for 2n-1 > that.
import sys
def Bmod(p,N):
    # binomials mod p via Pascal rows (even/odd needed)
    B=[0,1]; 
    fact=[1]*(2*N)
    for i in range(1,2*N): fact[i]=fact[i-1]*i%p
    # use exact binomials mod p via Lucas
    def C(n,k):
        r=1
        while n or k:
            a,b=n%p,k%p
            if b>a: return 0
            # small binomial
            num=1;den=1
            for t in range(b): num=num*(a-t)%p; den=den*(t+1)%p
            r=r*num*pow(den,p-2,p)%p
            n//=p;k//=p
        return r
    for n in range(2,N):
        s=fact[2*n-2]
        for m in range(1,n):
            if B[m] and B[n-m]: s+=C(2*n-2,2*m-1)*B[m]*B[n-m]
        B.append(s%p)
    return B
for p in [3,5,7,11,13,19,29,31,41,59,61,71,79,89]:
    roots=[i for i in range(p) if (4*i*i-2*i-1)%p==0]
    N=int(sys.argv[1]) if len(sys.argv)>1 else 1500
    B=Bmod(p,N)
    nz=[n for n in range(1,N) if B[n]]
    if roots:
        i0=min(roots); bound=2*i0*(p-1)+2*i0-1
        last=max(nz) if nz else 0
        ok = 2*last-1<=bound and N>bound
        print(p,'root',i0,'last nonzero n',last,'bound 2n-1<=',bound,'OK' if ok else 'CHECK')
    else:
        print(p,'no root; nonzero count in tail',sum(1 for n in nz if n>N-200))
