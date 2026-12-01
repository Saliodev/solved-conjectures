# Referee2 checks for Part II. Work in F_p[kappa]/(kappa^2-K) (=F_{p^2} when K nonsquare, else F_p x F_p ring; fine for identity checks).
from math import comb
import sys
def run(p, N):  # N = number of divided-power coefficients (degree < N)
    q=lambda i:(4*i*i-2*i-1)%p
    c=[1]
    for i in range(N): c.append(c[-1]*q(i)%p)
    K=c[p] if p<len(c) else None
    # elements of F_p[k]/(k^2-K) as pairs (a,b)=a+b*k
    def m2(x,y): return ((x[0]*y[0]+K*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def ad(x,y): return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    inv2=pow(2,p-2,p); invK=pow(K,p-2,p) if K else None
    # u as divided power coeffs
    u=[0]*N
    for j in range(N):
        if 2*j<N: u[2*j]=c[j]
    # check c_{mp+r}=K^m c_r
    ok_per=all(c[j]==pow(K,j//p,p)*c[j%p]%p for j in range(N))
    res={'p':p,'K':K,'periodic':ok_per}
    if K:
        # 1/kappa = kappa/K
        A=[0]*p;B=[0]*p
        for r in range(p):
            if 2*r<p: A[2*r]=c[r]
            else: B[2*r-p]=c[r]
        alpha=[ad(((A[a]*inv2)%p,0),(0,B[a]*invK*inv2%p)) for a in range(p)]
        beta =[ad(((A[a]*inv2)%p,0),(0,(-B[a]*invK*inv2)%p)) for a in range(p)]
        def kp(m,s):  # (s*kappa)^m
            r=(1,0)
            for _ in range(m): r=m2(r,(0,s%p))
            return r
        bad=0
        for n in range(N):
            a,m=n%p,n//p
            v=ad(m2(alpha[a],kp(m,1)),m2(beta[a],kp(m,-1)))
            if v!=(u[n]%p,0): bad+=1
        res['u=ae++be-']= (bad==0)
        res['c_(p+1)/2']=c[(p+1)//2]
    # B_n via recurrence g' = g^2+Q in divided powers: coefficient form
    G=[0]*N  # G[n] coeff of x^[n]
    for n in range(1,N):
        s=0
        k=n-1  # coeff x^[k] of g^2 + Q
        for a in range(k+1): s+=comb(k,a)*G[a]*G[k-a]
        if k%2==0: s+= 1  # Q = sum (2j)! x^[2j]/(...)? Q=sum (2j)!x^[2j] -> coeff (2j)!
        G[n]=s%p
    # fix Q: coefficient of x^[k] in 1/(1-x^2) is k! for even k
    G=[0]*N
    fact=[1]*N
    for i in range(1,N): fact[i]=fact[i-1]*i%p
    for n in range(1,N):
        k=n-1; s=sum(comb(k,a)*G[a]*G[k-a] for a in range(k+1))
        if k%2==0: s+=fact[k]
        G[n]=s%p
    # check g u = -u'
    gu=[sum(comb(n,a)*G[a]*u[n-a] for a in range(n+1))%p for n in range(N-1)]
    res['gu=-u_prime']=all((gu[n]+u[n+1])%p==0 for n in range(N-1))
    nz=[n for n in range(N) if G[n]]
    res['last_nonzero_idx']=nz[-1] if nz else None
    res['nonzero_in_last_quarter']=sum(1 for n in nz if n>3*N//4)
    return res
for p in [3,7,13,17,23,37,43]:
    print(run(p,min(6*p*p,700)))
print('--- p = +-1 mod 5 (argument should not run) ---')
for p in [11,19,29,31,41]:
    q=lambda i:(4*i*i-2*i-1)%p
    c=[1]
    for i in range(p): c.append(c[-1]*q(i)%p)
    roots=[i for i in range(p) if q(i)==0]
    print(p,'K=',c[p],'roots',roots,'c_(p+1)/2=',c[(p+1)//2])
