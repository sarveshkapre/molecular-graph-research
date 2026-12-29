"""All fixed-shell obstructions through distance seven.
A supporting chain is recorded by its interior angle choices. No geometry
is required for necessity. Realizability uses only the displayed monotone
words and straight vs bent tips on identical long spacers.
"""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import json
from shell_basis import first,change,ends,apply,cells
from verify_nine import network,shells
root=Path(__file__).resolve().parent
def all_cases():
    # First letter of the link word fixes orientation. Terminal height
    # starts at one and increases at least one in each following cell.
    table=defaultdict(dict)
    for m in range(1,7):
        for turns in product((-1,0,1),repeat=m-1):
            s=first
            for a in turns:s=change(s,a)
            H=ends(s)
            assert min(H)>=m+1
            # All terminal pairs of adjacent cells.
            if m==1:
                assert H[2]=={1:2} and H[3]=={1:6} and H[4]=={1:2,2:4} and H[5]=={3:2}
            if m==2:
                bent=turns[0]!=0
                assert H[5][2]==(3 if bent else 2)
                assert H[6][3]==(2 if bent else 4)
                assert H[7][4]==(0 if bent else 2)
                assert H[7][5]==(1 if bent else 0)
            for d in range(2,8):
                for q in H.get(d,{}):
                    if d==2:assert q==1 and m==1
                    if d<=4 and q==2:assert d==4 and m==1
                    if d==5 and q==3:assert m==1
                    if d==5 and q==2:assert m==2
                    if d==6 and q==3:assert m==2
                    if d==7 and q==4:assert m==2 and turns==(0,)
                    if d==7 and q==5:assert m==2 and turns!=(0,)
            table[m][''.join({-1:'L',0:'S',1:'R'}[t]for t in turns)]={d:dict(c)for d,c in H.items()if c and d<=7}
    return table
def check_pivots():
    req={3:['01'],4:['012'],5:['001'],6:['0012','001','01'],7:['0001','0110','001','010','01']}
    records={}
    for d,ws in req.items():
        results=[]
        for w in ws:
            # Four choices of terminal presence at one common site.
            expected=apply(w)[d]
            rem=Counter()
            for i,j in product(range(2),repeat=2):
                P=cells(w,(i,j),12)
                v=shells(network(P),d)[d]
                if i==j:rem.update(v)
                else:rem.subtract(v)
            assert rem==expected
            results.append(dict(sorted(expected.items())))
        records[d]=results
    assert records[3]==[{1:1}] and records[4]==[{1:1}] and records[5]==[{1:1}]
    assert records[6]==[{1:1},{1:3,2:1},{2:2,3:2}]
    assert records[7]==[{1:1},{2:1},{1:2,2:2,3:2},{1:1,2:2,3:3},{5:1}]
    return records
def tip():
    P=[(i,0) for i in range(12)]
    A=shells(network(P+[(12,0)]),7)
    B=shells(network(P+[(12,-1)]),7)
    values={}
    for d in range(3,8):
        z=B[d].copy();z.subtract(A[d]);values[d]={k:v for k,v in sorted(z.items())if v}
    assert values[5][2]==1 and values[7][4]==-2
    return values
if __name__=='__main__':
    assert __debug__
    a=all_cases();v=check_pivots();z=tip()
    out=dict(n=sum(map(len,a.values())),distinct_terminal_tables={m:len({str(t)for t in a[m].values()})for m in a},pivots=v,tip=z)
    assert out['n']==364
    print(out)
    (root/'small-shells.json').write_text(json.dumps(out,indent=2)+'\n')
