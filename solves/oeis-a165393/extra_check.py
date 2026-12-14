import sys; sys.path.insert(0,'.')
from verify_a165393 import advance, finish, EMPTY
from collections import Counter
from itertools import product
oeis=[3,28,94,154,233,300,370,428,491,552,614,676,738,800,862,924,986,1048,1110,1172,1234,1296,1358,1420,1482,1544,1606,1668,1730,1792,1854,1916,1978,2040,2102,2164,2226]
v=Counter({EMPTY:1})
for p in [(1,None,None),(0,0,None),(0,0,3)]: v=advance(v,p)
a={}
for n in range(4,61):
    a[n]=finish(v); v=advance(v,(0,0,0))
ok=all(a[n]==oeis[n-2] for n in range(4,39)); print("transfer = OEIS for n=4..38:",ok)
print("62n-130 for n=11..60:",all(a[n]==62*n-130 for n in range(11,61)), " fails n=10:",a[10]!=62*10-130)
# independent brute force (union-find, own code), n=5
def brute(n):
    cells=[(i,j) for i in range(3) for j in range(i,i+n)]
    idx={c:k for k,c in enumerate(cells)}
    fixed={(0,0):1,(0,n-1):2,(2,2):3,(2,n+1):4}
    free=[c for c in cells if c not in fixed]
    nb=[[idx[(i+di,j+dj)] for di,dj in((1,0),(-1,0),(0,1),(0,-1)) if (i+di,j+dj) in idx] for (i,j) in cells]
    cnt=0
    for vals in product((1,2,3,4),repeat=len(free)):
        g=[0]*len(cells)
        for c,x in fixed.items(): g[idx[c]]=x
        for c,x in zip(free,vals): g[idx[c]]=x
        if any(sum(g[m]==g[k] for m in nb[k])>2 for k in range(len(cells))): continue
        par=list(range(len(cells)))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for k in range(len(cells)):
            for m in nb[k]:
                if g[m]==g[k]: par[f(m)]=f(k)
        roots={}
        good=True
        for k in range(len(cells)):
            r=f(k)
            if roots.setdefault(g[k],r)!=r: good=False;break
        cnt+=good
    return cnt
print("own brute n=2..5:",[brute(n) for n in range(2,6)])
