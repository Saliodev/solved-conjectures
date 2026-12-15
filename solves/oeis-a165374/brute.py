# Independent brute force: direct union-find over all colourings (no transfer matrix).
from itertools import product
def brute(n):
    cells=[(i,j) for i in range(n) for j in range(i,i+5)]
    idx={c:k for k,c in enumerate(cells)}
    fixed={(0,0):1,(0,4):2,(n-1,n-1):3,(n-1,n+3):4}
    free=[idx[c] for c in cells if c not in fixed]
    edges=[(idx[c],idx[(c[0]+di,c[1]+dj)]) for c in cells for di,dj in((1,0),(0,1)) if (c[0]+di,c[1]+dj) in idx]
    g=[0]*len(cells)
    for c,x in fixed.items(): g[idx[c]]=x
    cnt=0
    for vals in product((1,2,3,4),repeat=len(free)):
        for k,x in zip(free,vals): g[k]=x
        par=list(range(len(cells)))
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for u,v in edges:
            if g[u]==g[v]: par[f(u)]=f(v)
        if len({f(k) for k in range(len(cells))})==4: cnt+=1
    return cnt
print("brute n=2,3:",brute(2),brute(3))
