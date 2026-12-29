"""Run from any directory with Python 3.10+. No dependency installation or network.
Reads only the integer arrays in Cages.lean and Naph.lean. Never executes source.
"""
from collections import Counter
from pathlib import Path
import json
base=Path(__file__).resolve().parent
proofs=next(t/'proofs' for t in (base,base.parent) if (t/'proofs/Cages.lean').is_file())

def walk(g,source):
    # Exact counts of first arrivals, using integer walk powers.
    n=len(g)
    active=[int(j==source) for j in range(n)]
    found={}
    for step in range(n):
        for target,x in enumerate(active):
            if x:found.setdefault(target,(step,x))
        active=[sum(active[v] for v in g[w]) for w in range(n)]
    return found
def load(name,which):
    block=(proofs/name).read_text().split('abbrev '+which+' : Raw where')[1]
    def matrix(field):return json.loads(block.split(field,1)[1].split(' : List',1)[0])
    g=matrix('near := fun i => (')
    D=matrix('D := fun i j => ((');Q=matrix('W := fun i j => ((')
    for i,v in enumerate(g):
        assert len(set(v))==len(v) and i not in v and all(i in g[j] for j in v)
        assert walk(g,i)==dict(enumerate(zip(D[i],Q[i])))
    return g,D,Q
def shell(name):
    g,d,q=load('Cages.lean',name)
    return Counter((d[i][j],q[i][j]) for i in range(len(g)) for j in range(i))
def run():
    if not __debug__:raise RuntimeError('Run without -O to enable the numerical checks')
    a=shell('cage37847Data');b=shell('cage37877Data')
    rows=[]
    for x in (a-b,b-a):
        rem=sorted(x.elements());assert all(d==3 for d,q in rem)
        q=[v for d,v in rem]
        rows.append([sum(v**k for v in q) for k in range(4)])
        print('Remaining at distance 3',q,'    Moments 0 to 3',rows[-1])
    assert rows==[[4,10,28,88],[4,10,28,82]]
    print('First difference in the third moment',rows[0][3]-rows[1][3])
    g,d,q=load('Naph.lean','GData')
    for r in (3,4):
        h=[[v for v in range(len(g)) if d[u][v]<=r and q[u][v]>=2] for u in range(len(g))]
        components=sorted({tuple(sorted(walk(h,u))) for u in range(len(g))})
        print('Radius',r,'components',components)
        assert len(components)==(4 if r==3 else 1)
    assert all(len(x)==2 for x in h)
    steps,ways=walk(h,3)[8]
    assert (d[3][8],steps,ways)==(1,5,2)
    print('Central bond, sites 3 to 8. One original bond,',steps,'auxiliary steps and',ways,'shortest options.')
    print('All illustrative checks passed. For general theorems use the Lean checker.')
if __name__=='__main__':run()
