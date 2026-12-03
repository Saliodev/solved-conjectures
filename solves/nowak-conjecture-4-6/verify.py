# G_k = Z/3^k + Z/3^{k+1}. Endomorphism: images of e1 (order 3^k) and e2.
# R = [[a,b],[c,d]] meaning R e1 = a e1 + c e2, R e2 = b e1 + d e2.
# Well-defined: 3^k * R e1 = 0  => c divisible by 3.
import itertools,sys
def run(k):
    m1,m2=3**k,3**(k+1)
    def ap(M,v):
        (a,b),(c,d)=M; x,y=v
        return ((a*x+b*y)%m1,(c*x+d*y)%m2)
    def ok(M):
        for v in [(1,0),(0,1)]:
            w=ap(M,ap(M,v)); u=ap(M,v)
            if ((w[0]-u[0]+v[0])%m1,(w[1]-u[1]+v[1])%m2)!=(0,0): return False
        return True
    ends=[((a,b),(c,d)) for a in range(m1) for b in range(m1) for c in range(0,m2,3) for d in range(m2)]
    sols=[M for M in ends if ok(M)]
    auts=[]
    for M in ends:
        # invertible iff det not divisible by 3 (c divisible by 3 so need a,d units)
        if M[0][0]%3 and M[1][1]%3: auts.append(M)
    T=((2,-1%m1),(3,-1%m2))
    assert ok(T)
    def mul(A,B):
        cols=[ap(A,ap(B,v)) for v in [(1,0),(0,1)]]
        return ((cols[0][0],cols[1][0]),(cols[0][1],cols[1][1]))
    def inv(A):
        for B in auts:
            if mul(A,B)==((1,0),(0,1)): return B
    orbit=set()
    for P in auts:
        orbit.add(mul(mul(P,T),inv(P)))
    print(k,"solutions",len(sols),"orbit of T",len(orbit),"all conj:",set(sols)==orbit)
for k in [1,2]: run(k)
