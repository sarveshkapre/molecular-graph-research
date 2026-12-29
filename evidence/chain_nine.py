"""A fixed-shell pair of unbranched induced chains, checked by full BFS.
No claim is made that these chains minimize the number of hexagons.
"""
from pathlib import Path
from collections import Counter
from math import comb
import json
root=Path(__file__).resolve().parent
links=((1,0),(1,-1),(0,-1))
LEFT='0001101010101010101010101010101010101010101010100012221000122210001222100012221000122210001222100012221000122210001222100012221000122210001222100012221000111221100112211001122110011221100112210110122'
RIGHT='2212121010100010001000100010001000100010001000100010001000100010001000100011121110111211101112111011121110111211101112111011121110111211101112210012210012210012210012210012210012210012210012210100010'
def cells(word):
    P=[(0,0)]
    for c in word:
        x,y=P[-1];a,b=links[int(c)]
        P.append((x+a,y+b))
    return P
def short_windows(w):
    # A pair outside a single cell has a unique shortest supporting cell
    # interval. The two outer cells each contribute four exclusive vertices.
    # Crossing m links uses at least m+1 edges, so only m <= 8 matters here.
    from shell_basis import apply
    totals=Counter()
    for i in range(len(w)):
        for j in range(i+1,min(i+8,len(w))+1):
            totals.update(apply(w[i:j]).get(9,{}))
    return totals
def construct(A,B,name):
    from verify_nine import network,shells
    assert len(A)==len(B)
    graphs=[];ds=[]
    for w in (A,B):
        assert all(abs(int(x)-int(y))<=1 for x,y in zip(w,w[1:]))
        P=cells(w);G=network(P)
        assert len(G)==4*len(P)+2
        D=shells(G,2*len(P)+1)
        assert sum(h.total() for h in D)==comb(len(G),2)
        assert D[9]==short_windows(w)
        graphs.append(P);ds.append(D)
    L,R=ds
    gaps=[]
    for d,(a,b) in enumerate(zip(L,R)):
        z=a.copy();z.subtract(b)
        if any(z.values()):gaps.append(d)
    delta=L[9].copy();delta.subtract(R[9]);delta={i:q for i,q in sorted(delta.items())if q}
    moment=[sum(i**e*q for i,q in delta.items())for e in range(7)]
    assert delta=={1:5,2:-28,3:63,4:-70,5:35,7:-7,8:2} and moment==[0]*6+[5040]
    out=dict(cells=len(graphs[0]),vertices=len(G),all_pairs_per_side=comb(len(G),2),
        left_word=A,right_word=B,G=graphs[0],H=graphs[1],shells_changed=gaps,
        at_nine=[dict(sorted(L[9].items())),dict(sorted(R[9].items()))],delta=delta,moment_change=moment)
    print(name,out['cells'],out['vertices'],out['all_pairs_per_side'],gaps[0],len(gaps),out['at_nine'],moment)
    (root/(name+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
    assert __debug__
    construct(LEFT,RIGHT,'chain-nine')
