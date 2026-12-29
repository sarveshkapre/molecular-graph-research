"""Read only axial cell coordinates. No dependence on a constructor or word model."""
from math import comb,gcd
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json,sys
root=Path(__file__).resolve().parent
def network(S):
    P=set(tuple(t) for t in S);assert len(P)==len(S)
    n=0;Q=[next(iter(P))];visited=set(Q)
    for x,y in Q:
        for t in [(x-1,y),(x+1,y),(x,y+1),(x,y-1),(x-1,y+1),(x+1,y-1)]:
            if t in P:
                n+=1
                if t not in visited:Q.append(t);visited.add(t)
    assert visited==P and n==2*len(P)-2
    edges=set()
    for i,j in P:
        a,b=2*i+j,3*j
        corners=[(a+1,b+1),(a+1,b-1),(a,b-2),(a-1,b-1),(a-1,b+1),(a,b+2)]
        for t,p in enumerate(corners):edges.add(tuple(sorted((p,corners[t-1]))))
    assert len(edges)==5*len(P)+1
    V=sorted({x for e in edges for x in e})
    assert len(V)==4*len(P)+2
    index={x:i for i,x in enumerate(V)}
    nb=[[] for _ in V]
    for a,b in edges:nb[index[a]].append(index[b]);nb[index[b]].append(index[a])
    for j,(x,y) in enumerate(V):
        expected={(x-1,y+1),(x-1,y-1),(x+1,y-1),(x+1,y+1),(x,y+2),(x,y-2)}
        assert {index[z] for z in expected if z in index}==set(nb[j]) and 2<=len(nb[j])<=3
    return nb
def shells(G,D):
    counts=[Counter() for _ in range(D+1)]
    # Fixed source, one layer at a time. Each discovered vertex receives its
    # count from all previous-layer neighbors before advancing.
    n=len(G);stamp=[-1]*n;dist=[0]*n;paths=[0]*n
    for s in range(n):
        stamp[s]=s;paths[s]=1;dist[s]=0;layer=[s]
        for d in range(1,D+1):
            nxt=[]
            for x in layer:
                for y in G[x]:
                    if stamp[y]!=s:
                        stamp[y]=s;dist[y]=d;paths[y]=paths[x]
                        nxt.append(y)
                    elif dist[y]==d:paths[y]+=paths[x]
            counts[d].update(paths[y] for y in nxt if y>s)
            layer=nxt
    assert counts[1]==Counter({1:sum(map(len,G))//2})
    return counts
def verify(f,depth=14):
    raw=f.read_bytes();data=json.loads(raw)
    G=network(data['G']);H=network(data['H'])
    assert len(G)==len(H)
    A=shells(G,depth);B=shells(H,depth)
    changes={}
    for d in range(1,depth+1):
        y=A[d].copy();y.subtract(B[d])
        v={i:z for i,z in sorted(y.items()) if z}
        if v:changes[d]=v
    exp={1:5,2:-28,3:63,4:-70,5:35,7:-7,8:2}
    assert changes[9]==exp
    m=[sum(k**e*t for k,t in exp.items()) for e in range(7)]
    assert m==[0]*6+[5040] and gcd(*exp.values())==1
    out=dict(source=f.name,sha256=sha256(raw).hexdigest(),vertices=len(G),cells=len(data['G']),depth=depth,
        checked_pairs=[sum(t.total() for t in a) for a in (A,B)],at_nine=[A[9],B[9]],moment_gap=m,changed_bins=changes)
    print(out)
    (f.parent/(f.stem+'-verified.json')).write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    assert __debug__
    verify(root/(sys.argv[1] if len(sys.argv)>1 else 'distance-nine.json'))
