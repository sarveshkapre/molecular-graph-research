"""Check the two caps, four signed site differences and predicted shift.
L denotes a straight step (S in the text) within the lower chain.
"""
from collections import Counter
from itertools import product
from lattice import N as DIR, add, graph, induced, routes, seam, distH, delta
port=((-1,1),(-1,-1))
probe=((1,-1),(0,-2))
def trace(word):
    # Start with a left turn from southeast toward east.
    assert word[0]=='T'
    x=(0,0);u=5;left=1;h=0;a=b=1
    patch=[]
    for i,c in enumerate(word):
        x=add(x,DIR[u]);patch.append(x)
        if c=='T':
            u=(u+left)%6;h+=1;b=a
        elif c=='A':
            u=(u-left)%6;h+=2;a,b=b,a+b;left*=-1
        elif c=='L':
            h+=2;b+=a
        else:raise ValueError(c)
        assert u in {4,5,0}
    return patch+[add(x,DIR[u])],(h,a,b),u,left

def terms(h,a,b):
    return sorted([(h+1,a),(h+2,a),(h+2,b),(h+3,a+b)])

def clean(z):return Counter({x:v for x,v in z.items() if v})
def mult(w,s):
    out=Counter()
    for (d,p),x in w.items():
        for (r,q),y in s.items():out[d+r,p*q]+=x*y
    return clean(out)

def fullpiece(U,V,W):
    P,z,u,sgn=trace(W)
    assert induced(P)
    for R in [P,P[:-1]]:
        assert seam(U+R,*port)==seam(V+R,*port)
        for Q in [U,V]:
            g,L=graph(Q+R)
            assert induced(Q+R) and len(L)==4*len(Q+R)+2
    f=distH(U+P);f.subtract(distH(V+P));f.subtract(distH(U+P[:-1]));f.update(distH(V+P[:-1]))
    return clean(f)
def pattern(t,word,terminal=True,reverse=False):
    S=[(0,j) for j in range(t+1)]+[(-1,t+1)]
    # The two headings are mirror images, with nearer sides pointing outwards.
    x=S[-1]
    u=2 if reverse else 1
    a,b=(t if reverse else t+1),2*t+1
    for ch in word+'*':
        x=add(x,DIR[u]);S.append(x)
        if ch=='A':
            u=3-u;a,b=b,a+b
        elif ch=='S':b+=a
        else:assert ch=='*'
    return (S if terminal else S[:-1]),(a,b)

def read(S,u,v):
    g,W=graph(S)
    d,a=routes(g,W.index(u));e,b=routes(g,W.index(v))
    return Counter(zip(d,a,e,b))

def check(t,word,both=True,show=False):
    rows={}
    h=2*t+3+2*len(word)
    R=Counter()
    for terminal in (True,False):
        for rev in (False,True):
            S,(a,b)=pattern(t,word,terminal,rev)
            ext=S+[(1,-1),(2,-1),(3,-2),(3,-3)]+[(-i,0) for i in range(1,5)]
            assert induced(ext) and len(graph(ext)[0])==4*len(ext)+2
            rows[terminal,rev]=read(S,*probe)
            rows['base',terminal,rev]=read(S,*port)
            if terminal:
                for v in terms(h,a,b): R[v]+=-1 if rev else 1
    for i in (True,False):
        assert rows['base',i,True]==rows['base',i,False]
    R=clean(R)
    out=Counter()
    for r in (False,True):
        block=rows[True,r]-rows[False,r]
        assert sum(block.values())==4,block
        for (d,a,e,b),n in block.items():
            assert d+1==e
            out[d,a]+=n*(-1 if r else 1)
        if show:print(t,word,r,block)
    assert clean(out)==R,(t,word,sorted(out.items()),sorted(R.items()))
    if both:
        for w in ('T','TLAA','TALTA','TALLL'):
            D=clean(Counter(terms(*trace(w)[1])))
            U=pattern(t,word,True,False)[0];V=pattern(t,word,True,True)[0]
            G=fullpiece(U,V,w)
            G.subtract(fullpiece(U[:-1],V[:-1],w))
            assert clean(G)==mult(R,D)
    return R
if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':
    for t in (1,2):
        n=0
        for j in range(10):
            for w in product('SA',repeat=j):
                check(t,''.join(w),j<4)
                n+=1
        assert n==1023
        print('Stem',t,'suffixes',n,'full mixed differences',4*15)
