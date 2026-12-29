"""Exact minimum distance for a given path multiplicity, with independent tests.
Cost uses quotients plus factorization. The check uses all words of bounded
height and a separate adjacency-list construction for every entry.
"""
from math import isqrt
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from lattice import N as DIR, add, euclid, graph, induced, routes
from fibonacci import fib
import json,sys
root=Path(__file__).resolve().parent


def subtractive(a,b):
    n=-1
    while a:
        n+=b//a
        a,b=b%a,a
    return n if b==1 else float("inf")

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

def construct(x,extra,word,length,split):
    # Prefix T adds 1. Extra hex after a straight final exit adds 1.
    # Each AT inserted while equal adds 3.
    if x==1:
        start=0;w='L'*(extra//2);tail=True
    else:
        a,t=divmod(extra,3);start=t>0;tail=t==2
        w='AT'*a+'AT'.join(word[v] for v in split[x])
        w=w[:-1]+'L'
    steps=('T' if start else '')+w
    cell=(0,0)
    heading=5 if start else 0;direction=1
    src=(1,-1) if start else (1,1)
    pts=[]
    for c in steps:
        cell=add(cell,DIR[heading]);pts.append(cell)
        if c=='T':heading=(heading+direction)%6
        elif c=='A':heading=(heading-direction)%6;direction*=-1
        assert heading in (0,4,5)
    if tail:pts.append(add(cell,DIR[heading]))
    assert pts and induced(pts)
    g,W=graph(pts);d,q=routes(g,W.index(src))
    assert len(g)==4*len(pts)+2
    assert any(h==length[x]+extra and val==x for h,val in zip(d,q)),(x,extra,steps,d,q)

def brute(D):
    # Every possible finite word, with repeated states folded.
    seen=set();todo=[(0,1,1)];hits=defaultdict(set)
    for h,a,b in todo:
        for i,v in ((h,a),(h+1,b),(h+1,a),(h+2,a),(h+2,b),(h+3,a+b)):
            if 0<i<=D:hits[i].add(v)
        for y in ((h+2,a,b+a),(h+2,b,b+a),(h+1,a,a)):
            if y[0]<=D and y not in seen:
                seen.add(y);todo.append(y)
    return hits,len(todo)

def test(N=1600,D=29,shift=5):
    assert N>=fib((D+3)//2)
    L,word,length,split=table(N)
    hits,states=brute(D)
    census=[]
    for d in range(1,D+1):
        a={y for y in length if length[y]<=d}
        assert a==hits[d],(d,a-hits[d],hits[d]-a)
        assert max(a)==fib((d+3)//2)
        missing=set(range(1,max(a)+1))-a
        census.append([d,len(a),max(a),min(missing,default=None)])
    cheaper=[[x,2*L[x]+1,length[x],split[x]] for x in length if length[x]<2*L[x]+1]
    print('count classes',census,'states',states,'improvements',len(cheaper),cheaper[:5],flush=True)
    for x in range(1,N+1):
        for j in range(shift+1):construct(x,j,word,length,split)
    s=dict(full_through=D,enumerated_states=states,
           columns=['distance','number_of_distinct_counts','maximum','first_gap'],
           classes=census,checked_geometric_counts=N,extra=shift,geometric_checks=N*(shift+1),
           factorization_improves=len(cheaper),first_examples=cheaper[:20])
    (root/'spectrum.json').write_text(json.dumps(s,indent=2)+'\n')
    print('passed',N,shift,D)

if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':
    assert __debug__;test(*map(int,sys.argv[1:]))
