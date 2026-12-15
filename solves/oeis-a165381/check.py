# Independent check of OEIS A165381 (Claude). Slanted n x 4, colours 1..4, each colour connected,
# corners 1,2,3,4, every cell has <= 3 same-colour neighbours.
# Row-major sweep; position p=j-i. Left nbr 1 back (p>0); up nbr (i-1,j) is 3 back (p<=2).
# After adding cell t, cell t-3 has no future neighbours. Window entries: (colour, label, degree).
from collections import defaultdict
W=4; K=W-1
def canon(win,closed):
    m={};out=[]
    for c in win:
        if c is None: out.append(None);continue
        if c[1] not in m: m[c[1]]=len(m)
        out.append((c[0],m[c[1]],c[2]))
    return (tuple(out),closed)
def add(state,p,col):
    win,closed=state
    if col in closed: return None
    full=list(win)+[(col,'N',0)]
    nb=[]
    if p>0: nb.append(K-1)          # left = previous cell
    if p<=W-2: nb.append(0)         # up = K back
    labs=[]
    for k in nb:
        c=full[k]
        if c is not None and c[0]==col:
            full[k]=(c[0],c[1],c[2]+1); full[-1]=(col,'N',full[-1][2]+1); labs.append(c[1])
    if any(c is not None and c[2]>3 for c in full): return None
    full=[(c[0],'M' if (c[1] in labs or c[1]=='N') else c[1],c[2]) if c is not None else None for c in full]
    old=full[0]; rest=full[1:]
    if old is not None and old[1] not in [c[1] for c in rest if c is not None]:
        if any(c is not None and c[0]==old[0] for c in rest): return None
        closed=closed|frozenset([old[0]])
    return canon(rest,closed)
def accept(state):
    win,closed=state
    return all(len({c[1] for c in win if c is not None and c[0]==col})+(col in closed)<=1 for col in range(1,5))
def row(vec,allowed):
    for p in range(W):
        nv=defaultdict(int)
        for s,m in vec.items():
            for col in allowed(p):
                t=add(s,p,col)
                if t is not None: nv[t]+=m
        vec=nv
    return vec
ALL=lambda p:(1,2,3,4)
first=lambda p:(1,) if p==0 else (2,) if p==W-1 else (1,2,3,4)
last=lambda p:(3,) if p==0 else (4,) if p==W-1 else (1,2,3,4)
V=row({((None,)*K,frozenset()):1},first)
seq={};vecs=[V]
for n in range(2,400):
    vf=row(V,last); seq[n]=sum(m for s,m in vf.items() if accept(s))
    V=row(V,ALL); vecs.append(V)
b=[int(l.split()[1]) for l in open('b.txt') if l.strip() and not l.startswith('#')]
print("a(2..)=",[seq[n] for n in range(2,10)]); print("match b-file n=2..%d:"%(len(b)+1),all(seq[n]==b[n-2] for n in range(2,len(b)+2)))
st=set().union(*[set(v) for v in vecs]); d=len(st)
print("states:",d,"growth:",[len(set().union(*[set(v) for v in vecs[:k]])) for k in (50,100,200,len(vecs))])
r=lambda n:seq[n]-3*seq[n-1]+3*seq[n-2]-seq[n-3]
print("r(8)=",r(8)," r(9..%d)=0:"%(8+d),all(r(n)==0 for n in range(9,9+d)), " r(9..399)=0:",all(r(n)==0 for n in range(9,400)))
P=lambda n:400*n*n-2160*n+3268
print("closed form n=6..399:",all(seq[n]==P(n) for n in range(6,400))," n=5:",seq[5],P(5))
