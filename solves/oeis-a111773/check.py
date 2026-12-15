# Independent check for OEIS A111773 (Claude).
# (1) brute-force a(n) for n<=5 (idempotent, commutative, medial tables) to confirm the reading.
# (2) for odd primes p, enumerate translation-invariant tables x*y = x + f(y-x) (f(0)=0, commutativity
#     forces f(-d) = f(d) - d) and count those that are medial. Proof predicts exactly 1 (the midpoint).
import itertools, sys
def count(n):
    pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
    T=[[None]*n for _ in range(n)]
    for i in range(n): T[i][i]=i
    def ok():
        for x,y,z,w in itertools.product(range(n),repeat=4):
            a,b,c,d=T[x][y],T[z][w],T[x][z],T[y][w]
            if None in (a,b,c,d): continue
            l,r=T[a][b],T[c][d]
            if l is not None and r is not None and l!=r: return False
        return True
    def rec(k):
        if k==len(pairs): return 1
        i,j=pairs[k]; s=0
        for v in range(n):
            T[i][j]=T[j][i]=v
            if ok(): s+=rec(k+1)
        T[i][j]=T[j][i]=None
        return s
    return rec(0)
print("a(1..4) =",[count(n) for n in range(1,5)])
if '--a5' in sys.argv: print("a(5) =",count(5))
def fixed(p):
    half=range(1,(p-1)//2+1); sols=[]
    for vals in itertools.product(range(p),repeat=len(half)):
        f=[0]*p
        for d,v in zip(half,vals): f[d]=v; f[(-d)%p]=(v-d)%p
        op=lambda x,y:(x+f[(y-x)%p])%p
        # translation invariance => enough to test x=0
        if all(op(op(0,y),op(z,w))==op(op(0,z),op(y,w)) for y in range(p) for z in range(p) for w in range(p)):
            sols.append(tuple(op(0,y) for y in range(p)))
    mid=tuple((y*(p+1)//2)%p for y in range(p))
    return len(sols), sols==[mid]
for p in (3,5,7,11,13): print(p, *fixed(p))
