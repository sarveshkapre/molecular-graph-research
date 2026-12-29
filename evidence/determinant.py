"""Integer audit of short word determinants, the residue construction and digit compression.
No optimization library or graph code used in this file. See fork.py for the independent geometry check.
"""
from math import gcd,comb,factorial,log2
from collections import Counter
from itertools import product,combinations,permutations
from functools import lru_cache
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent

def clean(a):
    return Counter({q:v for q,v in a.items() if v})

def combine(*args):
    r=Counter()
    for w,p in args:
        for j,n in p.items():r[j]+=w*n
    return clean(r)

def prod(*args):
    r=Counter({1:1})
    for a in args:
        out=Counter()
        for q,n in a.items():
            for w,t in r.items():out[w*q]+=n*t
        r=clean(out)
    return r

def d(i):return Counter({i+1:1,i:-1})

def val(c,e):return sum(v*q**e for q,v in c.items())

def W():
    x,y,j,u=map(d,(1,4,7,2))
    return prod(u,combine((1,prod(x,j,combine((1,j),(-1,y)))),(1,prod(y,y,y))))

def unit(t):
    m=lambda j:d(t+j*(2*t+1))
    a,b,c=m(t-1),m(t),m(t+1);x,y=d(t),d(3*t+1)
    return prod(x,combine((1,prod(b,b,x)),(-1,prod(a,b,x)),(1,prod(a,b,b)),(1,prod(a,a,y)),(-1,prod(a,a,c))))

def action(a,b,w):
    for c in w:
        if c=='S':b+=a
        else:
            assert c=='A'
            a,b=b,a+b
    return a,b

def tri(a,b):return [Counter([a]),Counter([a,b]),Counter([a+b])]

@lru_cache(None)
def row(t,w):
    if not t:return tri(*action(1,1,w))
    u,v=[tri(*action(x,2*t+1,w)) for x in [t+1,t]]
    return [combine((1,a),(-1,b)) for a,b in zip(u,v)]

def det(a,b,c):
    return (b[1]*c[2]-b[2]*c[1])*a[0]+(b[2]*c[0]-b[0]*c[2])*a[1]+(b[0]*c[1]-b[1]*c[0])*a[2]

def check_elim(indices):
    A=[row(*key) for key in indices]
    adj=[]
    for j in range(3):
        b,c=A[(j+1)%3],A[(j+2)%3]
        adj.append(combine((1,prod(b[1],c[2])),(-1,prod(b[2],c[1]))))
    S=[combine(*[(1,prod(a[i],b)) for a,b in zip(A,adj)]) for i in range(3)]
    assert not S[1] and not S[2]
    for e in range(9):assert val(S[0],e)==det(*[[val(x,e) for x in r] for r in A])
    return S[0]

def extend_gcd(a,b):
    # g = aX+bY
    x,y,X,Y=1,0,0,1
    while b:
        q,a,b=a//b,b,a%b;x,X=X,x-q*X;y,Y=Y,y-q*Y
    return (a,x,y) if a>0 else (-a,-x,-y)

def bezout(nums):
    g=nums[0];C=[1]
    for h in nums[1:]:
        g,u,v=extend_gcd(g,h)
        C=[u*i for i in C]+[v]
    assert g==1==sum(u*v for u,v in zip(nums,C))
    b=nums[0];C=[(x+b//2)%b-b//2 for x in C[1:]]
    C=[(1-sum(u*v for u,v in zip(nums[1:],C)))//b]+C
    assert sum(u*v for u,v in zip(nums,C))==1
    return C

def digits(n,k):
    B=1<<k.bit_length()
    for m in range(0,abs(n).bit_length(),k.bit_length()):
        h=abs(n)>>m&(B-1)
        if h:
            a,b=divmod(m,k);steps=[2]*b+[1]*(k-b);steps[-1]*=h
            assert sum(steps)<=6*k
            yield (-1 if n<0 else 1),1<<a,steps

def weight(S):
    x={2:1}
    for s in S:
        z=Counter()
        for k,v in x.items():z[k+s]+=v;z[k]-=v
        x=clean(z)
    return x

def eval_digit(n,k,full):
    r=0
    for sg,b,S in digits(n,k):
        p=1
        for s in S:p*=s*b
        if full:
            A=weight(S)
            assert sum(map(abs,A.values()))<=2**k
            assert all(val(A,i)==0 for i in range(k))
            assert val(A,k)*b**k==p*factorial(k)
        r+=sg*p
    assert r==n
    return r

def candidates(k,turn,g):
    ids=[None]*3;vectors=[(g,0,0),(0,g,0),(0,0,g)];cuts=[]
    mod=g;index=mod**3
    for h in range(14):
        for w in map(''.join,product('SA',repeat=h)):
            for t in ((1,2) if turn else (0,)):
                key=t,w
                v=[val(c,k)%mod for c in row(*key)]
                # Retain exactly rows enlarging the integer lattice, seeded with m·identity.
                # Its index is the gcd of all full-size minors. Actual wins use only genuine rows.
                oldindex=index
                for i,j in combinations(range(len(ids)),2):
                    z=det(vectors[i],vectors[j],v)
                    index=gcd(index,z)
                    if not ids[i] or not ids[j]:continue
                    f=gcd(g,z)
                    if f!=g:
                        cuts.append((ids[i],ids[j],key))
                        g=f
                        if g==1:return cuts
                if oldindex!=index:
                    ids.append(key);vectors.append(v)
    raise ValueError(('no primitive combination among tested rows',k,turn,g))

def test(k,checkfull=False):
    A=W();m=val(A,k)
    assert m>0 and m%2==1
    if k<=32:
        U=unit(2*m)
        assert (val(U,k)-1)%m==0
        if k<=8:
            n=(val(U,k)-1)//m
            roots=combine((1,U),(-n,A))
            R=prod(roots,weight([1]*k))
            assert all(val(R,i)==(factorial(k) if i==k else 0) for i in range(k+1))
    choices=[A];records=[]
    g=m
    if g!=1:
        B=candidates(k,True,g);C=candidates(k,False,g)
        for b,c in product(B,C):
            H=prod(check_elim(b),check_elim(c))
            n=gcd(g,val(H,k))
            if n!=g:
                g=n;choices.append(H);records.append([b,c])
            if g==1:break
    assert g==1
    nums=[val(X,k) for X in choices]
    coeff=bezout(nums)
    assert sum(t*eval_digit(x,k,checkfull) for t,x in zip(nums,coeff))==1
    total=sum(len(list(digits(v,k))) for v in coeff)
    high=max([len(w) for a in records for r in a for t,w in r],default=0)
    if checkfull:
        F=Counter()
        for y,c in zip(choices,coeff):
            for sg,b,S in digits(c,k):
                F=combine((1,F),(sg,prod(y,Counter({b:1}),weight(S))))
        assert all(val(F,e)==(0 if e<k else factorial(k)) for e in range(k+1))
    return dict(k=k,extra=len(records),longest=high,digits=total,bins=len(F) if checkfull else None,
        words=records if checkfull else None,coeff=list(map(str,coeff)) if checkfull else None)

def run(n):
    data=[]
    for k in range(1,n+1):
        R=test(k,k<=16)
        data.append(R)
        if k<=8 or k%32==0:print(k,R['extra'],R['longest'],R['digits'],R['bins'],flush=True)
    print('maximum prefix',max(x['longest'] for x in data),'maximum extra',max(x['extra'] for x in data))
    (root/'det-check.json').write_text(json.dumps(data,indent=1)+'\n')

if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 256)
