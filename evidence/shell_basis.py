"""Mixed terminal comparisons. A word lists the directions of cell links
with 0 east, 1 southeast, 2 southwest. Slots allow integer changes in a
specified shell, with no requirement of equality beyond that shell.
"""
from collections import Counter,defaultdict
from pathlib import Path
from math import comb,gcd,isqrt
from hashlib import sha256
import sys,json
root=Path(__file__).resolve().parent
# Axial geometry and two-integer transitions.
alldirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
corners=((-1,1),(0,2),(1,1),(1,-1),(0,-2),(-1,-1))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def center(x):return 2*x[0]+x[1],3*x[1]
def border(x):
    c=center(x)
    return [add(c,t) for t in corners]

# sign +1 means nearer endpoint lies to the left of the current heading.
first=((1,1,1,1),(2,1,2,1),(1,1,1,-1),(2,1,2,-1))
def change(state,turn):
    out=[]
    for h,a,b,sgn in state:
        if turn==0:out.append((h+2,a,a+b,sgn))
        elif turn==sgn:out.append((h+2,b,a+b,-sgn))
        else:out.append((h+1,a,a,sgn))
    return tuple(out)
def ends(state):
    H=defaultdict(Counter)
    for h,a,b,_ in state:
        H[h+1][a]+=1;H[h+2].update([a,b]);H[h+3][a+b]+=1
    return H

# Minimum sums of partial quotients and product costs.
def euclid(a,b):
    assert 1<=a<=b and gcd(a,b)==1
    w=[]
    while a!=b:
        if b-a>=a:b-=a;w.append('L')
        else:a,b=b-a,a;w.append('A')
    return ''.join(reversed(w))
def subtractive(a,b):
    n=-1
    while a:
        n+=b//a
        a,b=b%a,a
    return n if b==1 else float('inf')
def table(N):
    L={1:0};word={1:''};length={1:1};split={1:[1]}
    for y in range(2,N+1):
        cost,u=min((subtractive(i,y),i) for i in range(1,y//2+1))
        L[y]=cost;word[y]=euclid(u,y)
        assert len(word[y])==cost
        if word[y].count('A')%2:word[y]='A'+word[y][1:]
        length[y]=2*cost+1;split[y]=[y]
        for d in range(2,isqrt(y)+1):
            if y%d:continue
            fee=length[d]+length[y//d]+2
            if fee<length[y]:
                length[y]=fee;split[y]=split[d]+split[y//d]
    return L,word,length,split

# Construct the triangular comparisons.
def apply(w):
    s=first
    for a,b in zip(w,w[1:]):s=change(s,int(b)-int(a))
    return ends(s)
def encode(x,extra,word,split):
    a,t=divmod(extra,3);start=t>0;tail=t==2
    w='AT'*a+'AT'.join(word[v] for v in split[x])
    w=w[:-1]+'L'
    steps=('T' if start else '')+w
    heading=-1 if start else 0;direction=1
    pts=''
    for c in steps:
        pts+=str(-heading)
        if c=='T':heading+=direction
        elif c=='A':heading-=direction;direction*=-1
        assert -2<=heading<=0
    if tail:pts+=str(-heading)
    return pts
def patch(q,d,cost,word,split):
    def ok(w):
        c=apply(w)[d]
        return c and c[q]==1 and max(c)==q
    m=d-cost[q]
    assert m>=0 and d>=8
    if q==1:
        u,t=divmod(d-3,2)
        w='0'*(u+1)+'1'+'2'*t
    elif m<=2:
        if q==4:w={8:'012',9:'1210'}[d]
        else:
            w=encode(q,0,word,split)[1:]
            if m==1:w=(w[0]+w if ok(w[0]+w) else w+w[-1])
            if m==2:w=w[0]+w+w[-1]
    else:
        f=split[q][:]
        if len(f)>1 and f[-1]==2:f.reverse()
        u,t=divmod(m-4,2) if m>=4 else (0,0)
        a='0'*(u+1)+'1'+'2'*t
        state=1+t;sgn=-1
        for j,c in enumerate(f):
            v=word[c]
            if j+1<len(f):
                if state==1:v=('A' if v[0]=='L' else 'L')+v[1:]
                v+='AT'
            else:
                v=v[:-1]+'L'+('A' if m>=4 else '')
            for k in v:
                if k=='A':state+=sgn;sgn*=-1
                if k=='T':state-=sgn
                assert 0<=state<=2,(q,d,f,a,state)
                a+=str(state)
        w=a
    assert len(set(w))>1 and ok(w),(q,d,m,w,apply(w)[d],split[q])
    return w

def norm(w):
    """Arrange an E to SE turn with the preceding steps E or SE only."""
    z=list(map(int,w))
    assert all(abs(a-b)<=1 for a,b in zip(z,z[1:]))
    assert len(set(z))>=2
    if z[0]==1 and len(set(z))==2:z=z[::-1]
    if next(t for t in z if t!=1)==2:z=[2-t for t in z]
    j=next(i+1 for i in range(len(z)-1) if z[i]==0 and z[i+1]==1)
    assert all(q!=2 for q in z[:j])
    return z,j
def geometry(w):
    z,j=norm(w)
    pts=[(0,0)]
    for i in z:pts.append(add(pts[-1],alldirs[-i]))
    a,b=pts[j]
    # counterclockwise rotation from NE to west, where the spacer is attached
    def rotate(x,y):return (a+b-x-y,x-a)
    pts=list(map(lambda x:rotate(*x),pts))
    assert pts[j]==(0,0) and pts[j-1]==(1,-1) and pts[j+1]==(0,1)
    return pts
def cells(w,xy,spacer):
    P=geometry(w)
    a,b=xy
    return P[1-a:len(P)-1+b]+[(-r,0) for r in range(1,spacer)]
def resolve(d,target,cost,word,split):
    y=Counter(target)
    plan=Counter()
    while any(y.values()):
        t=max(k for k,v in y.items() if v)
        w=patch(t,d,cost,word,split)
        C=apply(w)[d]
        assert max(C)==t and C[t]==1
        plan[w]+=y[t];y.subtract({v:n*y[t] for v,n in C.items()})
    return plan
def lattice(plan,d,pad=0):
    # Each occurrence uses two sites, both on the same even row parity.
    slots=[]
    for w,c in plan.items():
        for _ in range(abs(c)):
            for g,h in [((1,1),(1,0)),((0,0),(0,1))]:
                slots.append((w,g,h) if c>0 else (w,h,g))
    m=max(map(len,plan))+1
    s=max(6,m+d+pad);gap=2*((2*m+4+1)//2)
    G=[];H=[]
    for j,(w,g,h) in enumerate(slots):
        a,b=s-gap*j//2,gap*j
        for X,Y in ((G,g),(H,h)):
            X.extend(add((a,b),u) for u in cells(w,Y,s))
    spine=[(-((i+1)//2),i) for i in range(gap*(len(slots)-1)+1)]
    for X in (G,H):
        X+=spine
        assert len(X)==len(set(X))
    assert len(G)==len(H)
    return G,H
def sample():
    d=9
    L,word,cost,split=table(8)
    target={i:(-1)**(8-i)*comb(7,i-1)*(i-6)for i in [1,2,3,4,5,7,8]}
    assert gcd(*target.values())==1
    assert [sum(x**e*z for x,z in target.items()) for e in range(7)]==[0]*6+[5040]
    plan=resolve(d,target,cost,word,split)
    G,H=lattice(plan,d)
    dest=root/'distance-nine.json'
    dest.write_text(json.dumps(dict(d=d,delta=target,plan=plan,G=sorted(G),H=sorted(H)),separators=(',',':'))+'\n')
    print('target',target,'plan',plan,'cells',len(G),'vertices',4*len(G)+2,sha256(dest.read_bytes()).hexdigest())
def graph(pts):
    """Induced honeycomb and cell-tree conditions, independently of transfer."""
    s=set(pts)
    assert len(s)==len(pts)
    assert sum(add(x,u) in s for x in pts for u in alldirs)==2*len(s)-2
    seen={pts[0]};stack=[pts[0]]
    for t in stack:
        for u in alldirs:
            y=add(t,u)
            if y in s and y not in seen:seen.add(y);stack.append(y)
    assert seen==s
    adj=defaultdict(set)
    for p in pts:
        b=border(p)
        for i,j in zip(b,b[1:]+b[:1]):adj[i].add(j);adj[j].add(i)
    assert len(adj)==4*len(s)+2
    for p,a in adj.items():
        assert 2<=len(a)<=3
        assert all(add(p,t) not in adj or add(p,t) in a for t in ((0,2),(0,-2),(-1,1),(-1,-1),(1,1),(1,-1)))
    return adj
def test(N=1000,shift=9):
    L,word,cost,split=table(N)
    checked=0;shapes=set()
    for i in range(1,N+1):
        for t in range(shift+1):
            d=cost[i]+t
            if d<8:continue
            w=patch(i,d,cost,word,split)
            assert min(apply(w))>=d-4 and max(apply(w))<=d+4
            checked+=1
            shapes.add(w)
    print(checked,'triangular pivots',len(shapes),'unique candidate words')
    for w in sorted(shapes):
        P=geometry(w);G=graph(cells(w,(1,1),len(w)+5))
        left=set(border(P[0]))-set(border(P[1]));right=set(border(P[-1]))-set(border(P[-2]))
        assert len(left)==len(right)==4
        actual=defaultdict(Counter)
        for start in left:
            dist={start:0};q=Counter({start:1})
            todo=[start]
            for a in todo:
                for b in G[a]:
                    if b not in dist:dist[b]=dist[a]+1;todo.append(b)
                    if dist[b]==dist[a]+1:q[b]+=q[a]
            for t in right:actual[dist[t]][q[t]]+=1
        assert actual==apply(w),(w,actual,apply(w))
    out=dict(counts_through=N,extra_through=shift,triangular=checked,chains_checked=len(shapes))
    print('all graph tests passed',out)
    (root/'pivots.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    assert __debug__
    sample()
    test(*map(int,sys.argv[1:]))
