# Checks for PROOF.md: z - mu = 6 and the derived local facts, for all k <= KMAX (k = 2,3 mod 4) capturing within L.
import sys
from math import ceil
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 119; L=int(sys.argv[2]) if len(sys.argv)>2 else 3_000_000
def run(k):
    G=ceil((k-1)/4); x=bytearray(L+1); x[k]=1
    for n in range(k+1,L+1): x[n]=(x[n-1]+(1 if x[n-k] else 0))%3
    last=None; z=None; run_start=None; gaps=0; prevzero=None
    for n in range(k+1,L+1):
        if x[n]==0:
            if prevzero is not None and n-prevzero==4: gaps+=1
            else: gaps=0
            prevzero=n
            if gaps>=G: z=n; break
    if z is None: return None
    # tail must be 4-periodic from z on (check a stretch), then mu = last disagreement - 4
    for n in range(z+4,min(L,z+40*k)+1):
        assert x[n]==x[n-4]
    lastdis=max(n for n in range(5,z+1) if x[n]!=x[n-4]) if any(x[n]!=x[n-4] for n in range(5,z+1)) else 4
    mu=lastdis-4; s=z-4*G
    bG1,bG2=x[z-2],(x[z-6] if G>=2 else None)
    return dict(G=G,z=z,mu=mu,s=s,bL=bG1,bP=bG2,xs4=x[s-4] if s>=5 else None, s_ge=s>=2*k-1)
bad=0; cnt=0
for k in range(2,KMAX+1):
    if k%4 not in (2,3): continue
    R=run(k)
    if R is None: continue
    cnt+=1
    ok = R['z']-R['mu']==6
    if k>=6 and k%4==2: ok &= R['bL']==1 and R['bP']==2 and R['xs4']!=0 and R['s_ge']
    if k>=7 and k%4==3: ok &= R['bL']==2 and R['bP']==1 and R['xs4']!=0 and R['s_ge']
    if not ok: bad+=1; print("k",k,R)
print(f"checked {cnt} capturing k in [2,{KMAX}] (L={L}); exceptions: {bad}  (k=2 is the expected one)")
