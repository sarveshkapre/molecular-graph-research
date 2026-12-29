"""Independent verification from only a pair of axial cell lists.
No generator, path-counting, filtering or prediction library imports.
Interior-to-interior comparisons across seams use the proved edge formula.
"""
from collections import Counter
from pathlib import Path
from itertools import combinations
from math import comb
from hashlib import sha256
import json, sys
root=Path(__file__).resolve().parent
alldirs=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
corners=((-1,1),(0,2),(1,1),(1,-1),(0,-2),(-1,-1))

def add(x,y):return x[0]+y[0],x[1]+y[1]

def center(x):return 2*x[0]+x[1],3*x[1]

def border(x):
    c=center(x)
    return [add(c,t) for t in corners]

def verify_cells(rows):
    P={tuple(x) for x in rows};assert P and len(P)==len(rows)
    dual={x:[add(x,d) for d in alldirs if add(x,d) in P] for x in P}
    assert sum(map(len,dual.values()))==2*(len(P)-1)
    ag=[min(P)];seen=set(ag)
    for x in ag:
        for y in dual[x]:
            if y not in seen:ag.append(y);seen.add(y)
    assert seen==P
    # Index every bond and check the union is induced in the honeycomb.
    vertices=set()
    for c in P:vertices.update(border(c))
    assert len(vertices)==4*len(P)+2
    def neighbors(x):
        for t in ((0,2),(0,-2),(-1,-1),(1,1),(1,-1),(-1,1)):
            y=add(x,t)
            if y in vertices:yield y
    bonds=set()
    for c in P:
        v=border(c)
        for t,w in zip(v,v[1:]+v[:1]):bonds.add(tuple(sorted((t,w))))
    assert len(bonds)==5*len(P)+1
    for x in vertices:
        ns=list(neighbors(x));assert 2<=len(ns)<=3
        for y in ns:assert tuple(sorted((x,y))) in bonds
    # Cut the fourth horizontal seam from each branching point.
    sites=sorted(y//2 for x,y in P if y%2==0 and x==-y//2 and
                 all((x+j,y) in P for j in range(5)))
    assert sites and sites[0]==0
    for j in sites:
        x=(3-j,2*j);y=(4-j,2*j)
        dual[x].remove(y);dual[y].remove(x)
    def part(seed):
        out=[seed];s=set(out)
        for x in out:
            for y in dual[x]:
                if y not in s:s.add(y);out.append(y)
        return s
    spine=part((0,0));outer=set()
    for x in spine:outer.update(border(x))
    found=set(spine);patches=[];used=set(outer)
    for j in sites:
        a=(4-j,2*j);S=part(a)
        assert not found.intersection(S)
        found.update(S)
        seam=[(7,6*j+1),(7,6*j-1)]
        verts=set()
        for x in S:verts.update(border(x))
        assert used & verts == set(seam) and len(verts)==4*len(S)+2
        used.update(verts)
        patches.append((seam,verts))
    assert found==P and used==vertices
    return spine,patches,len(vertices)

def arrival(g,a):
    # First nonzero layer of the walk sum, discarding vertices already reached.
    q=[0]*len(g);dist=[-1]*len(g);q[a]=1;dist[a]=0
    now=[a];r=0
    while now:
        nxt=[];r+=1
        for x in now:
            for y in g[x]:
                if dist[y]<0:nxt.append(y);dist[y]=r
                if dist[y]==r:q[y]+=q[x]
        now=nxt
    assert min(q)>0
    return dist,q

def inside(seam,vs):
    points=list(seam)+sorted(vs-set(seam));num={p:j for j,p in enumerate(points)}
    g=[[num[add(p,v)] for v in ((0,2),(0,-2),(-1,-1),(1,1),(1,-1),(-1,1))
        if add(p,v) in num] for p in points]
    hist=Counter()
    a,b=arrival(g,0);c,d=arrival(g,1)
    rays=Counter(zip(a,b,c,d))
    for i in range(2,len(points)):
        r,s=arrival(g,i)
        assert a[i]==r[0] and b[i]==s[0] and c[i]==r[1] and d[i]==s[1]
        hist.update(zip(r[:i],s[:i]))
    assert hist.total()==comb(len(points),2)-1
    return hist,rays

def check(fn):
    z=json.loads(fn.read_text())
    x,L,n=verify_cells(z.get('L',z.get('a')));y,R,m=verify_cells(z.get('R',z.get('b')))
    diff=Counter()
    assert x==y and n==m and len(L)==len(R)
    direct=0;maxpatch=0
    for (k,a),(l,b) in zip(L,R):
        assert k==l and len(a)==len(b)
        h,r=inside(k,a);t,u=inside(l,b)
        assert r==u
        diff.update(h);diff.subtract(t)
        direct+=h.total();maxpatch=max(maxpatch,len(a))
    expected=Counter({(d,q):c for d,q,c in z.get('expected',z.get('change'))})
    assert expected==diff
    first=next((e,sorted((d,s) for d in {d for d,q in expected}
           if (s:=sum(c*q**e for (i,q),c in diff.items() if i==d)))) for e in range(50)
           if any(sum(c*q**e for (i,q),c in diff.items() if i==d) for d in {d for d,q in expected}))
    return dict(source=fn.name,sha256=sha256(fn.read_bytes()).hexdigest(),vertices=n,slots=len(L),
        max_piece=maxpatch,all_pairs=comb(n,2),locally_counted=direct,by_equal_profile_or_spine=comb(n,2)-direct,
        changed_bins=len(expected),first_moment=first)

if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':
    assert __debug__
    result=[]
    for f in sys.argv[1:] or ['isolated.json','odd-pair.json']:
        w=check(root/f);result.append(w);print(w,flush=True)
    (root/'independent.json').write_text(json.dumps(result,indent=2)+'\n')
