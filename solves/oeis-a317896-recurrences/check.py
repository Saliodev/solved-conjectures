# Rigorous verification of Hardin's empirical recurrences for A317890 (k=2), A317891 (k=3), A317892 (k=4).
# T(n,k) = # n x k 0/1 arrays, upper-left 0, such that every element has a number of UNEQUAL
# neighbours (horizontal, vertical, antidiagonal (r-1,c+1),(r+1,c-1)) IN {2,3,4}.
import itertools, sys
GOOD = {2,3,4}
def rowok(p, c, nx, k):
    for j in range(k):
        nb = []
        if j>0: nb.append(c[j-1])
        if j<k-1: nb.append(c[j+1])
        if p is not None:
            nb.append(p[j])
            if j<k-1: nb.append(p[j+1])
        if nx is not None:
            nb.append(nx[j])
            if j>0: nb.append(nx[j-1])
        if sum(x!=c[j] for x in nb) not in GOOD: return False
    return True
def brute(n,k):
    cnt=0
    for bits in itertools.product((0,1),repeat=n*k):
        if bits[0]: continue
        A=[bits[i*k:(i+1)*k] for i in range(n)]
        if all(rowok(A[i-1] if i else None, A[i], A[i+1] if i<n-1 else None,k) for i in range(n)): cnt+=1
    return cnt
def seq(k, N):
    R=list(itertools.product((0,1),repeat=k))
    out=[sum(1 for c in R if c[0]==0 and rowok(None,c,None,k))]
    # vector over states (p,c) with rows 0..i fixed, rows < i validated
    v={}
    for p in R:
        if p[0]: continue
        for c in R:
            if rowok(None,p,c,k): v[(p,c)]=v.get((p,c),0)+1
    trans={(p,c):[nx for nx in R if rowok(p,c,nx,k)] for p in R for c in R}
    fin={(p,c):rowok(p,c,None,k) for p in R for c in R}
    for n in range(2,N+1):
        out.append(sum(x for s,x in v.items() if fin[s]))
        w={}
        for (p,c),x in v.items():
            for nx in trans[(p,c)]: w[(c,nx)]=w.get((c,nx),0)+x
        v=w
    return out  # out[n-1]=a(n); a(n)=s M^(n-2) f for n>=2, M of dim 4^k
REC={2:([2,1,2,3,1],6),
 3:([4,0,8,-10,3,-17,-7,-21,6,10,4,-18,-21,-9,-1,2],18),
 4:([10,-31,92,-221,144,-125,-169,1231,2495,-3384,5083,-5257,-28179,-6771,3549,-14557,77495,143971,91139,96950,-44694,-239000,-395274,-505737,-331428,-184844,98400,220028,618689,734341,885867,765523,563084,149323,-95273,-323108,-344668,-268599,-148723,-57429,36378,53163,30807,14338,6375,-2291,-2889,-702,-238,-97,2,19,0,-4],56)}
OEIS={2:[0,1,1,2,5,16,45,123,340,946,2629,7298,20260,56254,156197,433691,1204165,3343437,9283266,25775569,71567464],
 3:[0,1,4,13,59,252,1074,4633,19933,85732,368847,1586817,6826551,29368380,126345008,543545426,2338372742,10059853024,43278232785,186186164251,800986675100,3445904026216,14824534451888,63776245668953],
 4:[0,2,13,82,549,3697,25169,170608,1156219,7839519,53154565,360388169,2443433405,16566593998,112322259076,761549454562,5163336422278,35007634908875,237353212759913,1609264585122172,10910880368099881]}
for k in (2,3,4):
    c,n0=REC[k]; D=4**k; L=len(c)
    # b(n)=a(n)-sum c_i a(n-i) = s M^(n-2-L) P(M) f, linear recurrent of order <= D for n>=L+2.
    # recurrence claimed for n>n0 (n0>=L+2-1), so checking n0+1..n0+D proves it for all n>n0.
    a=seq(k, n0+D)
    assert n0+1>=L+2
    for n in range(1,6 if k<4 else 5):
        assert brute(n,k)==a[n-1], (k,n)
    assert a[:len(OEIS[k])]==OEIS[k], k
    ok=all(a[n-1]==sum(ci*a[n-1-i-1] for i,ci in enumerate(c)) for n in range(n0+1,n0+D+1))
    # is the threshold sharp?
    fails=[n for n in range(L+1,n0+1) if a[n-1]!=sum(ci*a[n-1-i-1] for i,ci in enumerate(c))]
    print(f"k={k}: order {L}, checked n={n0+1}..{n0+D} (D={D}) -> {'PROVED' if ok else 'FAILED'}; recurrence fails at n in {fails}")
