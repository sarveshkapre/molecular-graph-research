"""Exhaust all induced catacondensed chains up to a length, and test the
sharp distance envelope on long zigzags. No path-transfer recurrence used.
"""
from verify_cells import alldirs,add,border,arrival
from collections import Counter
from itertools import product
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent

def fib(n):
    a,b=0,1
    for i in range(n):a,b=b,a+b
    return a

def check(cells):
    P=set(cells)
    if len(P)!=len(cells):return
    if sum(add(x,d) in P for x in P for d in alldirs)!=2*(len(P)-1):return
    edges=set()
    for x in P:
        b=border(x)
        edges.update(tuple(sorted([u,v])) for u,v in zip(b,b[1:]+b[:1]))
    pts=sorted(set(i for p in edges for i in p))
    assert len(pts)==4*len(cells)+2 and len(edges)==5*len(cells)+1
    T={p:i for i,p in enumerate(pts)}
    adj=[[T[add(p,v)] for v in ((0,2),(0,-2),(-1,-1),(1,1),(1,-1),(-1,1)) if add(p,v) in T] for p in pts]
    if sum(map(len,adj))!=2*len(edges):return
    peak={}
    for i in range(len(pts)):
        d,q=arrival(adj,i)
        for h,a in zip(d[:i],q[:i]):
            if a>peak.get(h,0):peak[h]=a
    for d,y in peak.items():
        assert y<=fib((d+3)//2),(cells,d,y,fib((d+3)//2))
    return peak

def path(turns):
    steps=[(0,0),(1,0)]
    j=0
    for x in turns:
        j=(j+x)%6
        steps.append(add(steps[-1],alldirs[j]))
    return steps

def run(limit=10,zig=128):
    stats={}
    overall=Counter();checked=0
    for n in range(1,limit+1):
        good=0;seen=0
        for w in product((-1,0,1),repeat=max(n-2,0)):
            # Normalize initial direction. Reflection and reversal not quotiented.
            pts=[(0,0)] if n==1 else path(w)
            seen+=1
            result=check(pts)
            if result is None:continue
            good+=1
            overall|=Counter(result);checked+=(4*n+2)*(4*n+1)//2
        stats[n]=dict(input=seen,induced=good)
    result=check(path([1 if i%2==0 else -1 for i in range(zig-2)]))
    assert result and len(result)==2*zig+1
    for d in range(1,2*zig+2):
        assert result[d]==fib((d+3)//2),(d,result[d],fib((d+3)//2))
        if d<=2*limit+1:assert overall[d]==result[d]
    out=dict(normalization='directed cell walks, initial heading fixed, reflections and reversal retained',orders=stats,checked_pairs=checked,
        peak=overall,zigzag_cells=zig,sharp_through=2*zig+1,last_value=result[2*zig+1])
    print(out)
    (root/'fibonacci.json').write_text(json.dumps(out,indent=2)+'\n')

if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':
    assert __debug__
    run(*map(int,sys.argv[1:]))
