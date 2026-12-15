# Independent check of OEIS A165374 (Claude). Cell-by-cell sweep, row-major.
# Slanted grid: row i holds columns j=i..i+4; (i,j)~(i,j+-1),(i+-1,j).
# Position p=j-i. Left neighbour = 1 back (p>0); up neighbour (i-1,p+1) = 4 back (p<=3).
from collections import defaultdict
from fractions import Fraction
import sys
W=5
def canon(win,closed):
    m={};out=[]
    for c in win:
        if c is None: out.append(None);continue
        col,lab=c
        if lab not in m: m[lab]=len(m)
        out.append((col,m[lab]))
    return (tuple(out),closed)
def add(state,p,col):
    win,closed=state
    if col in closed: return None
    win=list(win)  # last 4 cells, oldest first: t-4..t-1
    new=(col,'N')
    labs=[]
    if p>0 and win[3] is not None and win[3][0]==col: labs.append(win[3][1])
    if p<=3 and win[0] is not None and win[0][0]==col: labs.append(win[0][1])
    full=win+[new]
    for k,c in enumerate(full):
        if c is not None and (c[1] in labs or c[1]=='N'): full[k]=(c[0],'M')
    old=full[0]; rest=full[1:]
    if old is not None and old[1] not in [c[1] for c in rest if c is not None]:
        # component of old ends
        if any(c is not None and c[0]==old[0] for c in rest): return None
        closed=closed|frozenset([old[0]])
    return canon(rest,closed)
def accept(state):
    win,closed=state
    for col in range(1,5):
        k=len({c[1] for c in win if c is not None and c[0]==col})+(col in closed)
        if k>1: return False
    return True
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
first=lambda p:(1,) if p==0 else (2,) if p==4 else (1,2,3,4)
last=lambda p:(3,) if p==0 else (4,) if p==4 else (1,2,3,4)
start={((None,)*4,frozenset()):1}
V1=row(start,first)
def a(n,V):
    vf=row(V,last); return sum(m for s,m in vf.items() if accept(s))
seq={};V=V1
vecs=[V1]
for n in range(2,400):
    seq[n]=a(n,V); V=row(V,ALL); vecs.append(V)
b=[int(l.split()[1]) for l in open('b.txt') if l.strip() and not l.startswith('#')]
print("a(2..)= ",[seq[n] for n in range(2,8)])
print("match b-file n=2..48:",all(seq[n]==b[n-2] for n in range(2,49)))
# states
states=set().union(*[set(v) for v in vecs]); print("states after full rows:",len(states))
r=lambda n:seq[n]-8*seq[n-1]+25*seq[n-2]-38*seq[n-3]+28*seq[n-4]-8*seq[n-5]
print("r(10)=",r(10)," r(11..119) all zero:",all(r(n)==0 for n in range(11,400)))
# rigorous: generic-row matrix M on reachable states; d=|states|; residual r(11+k)=u M^k w.
# u M^k w is a linear recurrent sequence of order <= d, so d consecutive zeros => all zero.
d=len(states); print("need zeros r(11..%d): "%(10+d), all(r(n)==0 for n in range(11,11+d)))
# closure: states reachable is stable (set at row 399 adds nothing new vs union)
grow=[len(set().union(*[set(v) for v in vecs[:k]])) for k in (50,100,200,len(vecs))]; print("state-set growth:",grow)
