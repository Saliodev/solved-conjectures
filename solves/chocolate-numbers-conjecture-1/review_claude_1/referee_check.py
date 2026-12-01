# Independent referee check: B_n = (2n-2)! + sum_{m=1}^{n-1} C(2n-2,2m-1) B_m B_{n-m}, B_1=1, mod p.
from math import comb, factorial
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
# exact sanity check vs paper values
B=[0,1]
for n in range(2,8):
    B.append(factorial(2*n-2)+sum(comb(2*n-2,2*m-1)*B[m]*B[n-m] for m in range(1,n)))
assert B[1:7]==[1,4,56,1712,92800,7918592], B
print("exact B_1..7:",B[1:])
def Bmod(p,N):
    # binomials mod p via Pascal rows (only need row 2n-2)
    b=[0,1]; row=[1]; rows={0:[1]}
    for k in range(1,2*N-1):
        row=[1]+[(row[i]+row[i+1])%p for i in range(len(row)-1)]+[1]; rows[k]=row
    fac=[1]
    for k in range(1,2*N): fac.append(fac[-1]*k%p)
    for n in range(2,N+1):
        r=rows[2*n-2]
        b.append((fac[2*n-2]+sum(r[2*m-1]*b[m]*b[n-m] for m in range(1,n)))%p)
    return b
ok=True
for p in [5]+[q for q in range(3,101) if isprime(q) and q%5 in (1,4)]:
    i0=min(i for i in range(p) if (4*i*i-2*i-1)%p==0)
    bound=2*i0*p-1; N=max((bound+1)//2+60, 3*p)
    b=Bmod(p,N)
    last=max([n for n in range(1,N+1) if b[n]],default=0)
    viol=[n for n in range(1,N+1) if 2*n-1>bound and b[n]]
    ok&=not viol
    print(f"p={p:3d} i0={i0:3d} bound(2n-1)<= {bound:5d} i.e. n<={(bound+1)//2:4d}; checked to n={N}; last nonzero n={last}; violations={viol[:5]}")
print("ALL BOUNDS HOLD" if ok else "BOUND VIOLATED")
for p in [3,7,13,17,23]:
    N=400; b=Bmod(p,N)
    nz=[n for n in range(N-50,N+1) if b[n]]
    print(f"p={p} (+-2 mod 5): nonzero B_n among n in [{N-50},{N}]: {len(nz)} e.g. {nz[:5]}")
