"""Exact check of rounding a quotient of a high-order integer polynomial.
All nonintegral intermediate coefficients have common denominator L^m.
The short test polynomials here are chosen by an explicit greedy rule.
"""
from math import comb,factorial
from pathlib import Path
from itertools import accumulate
import json
PTH=Path(__file__).resolve().parent

def trim(p):
    while len(p)>1 and not p[-1]:p.pop()
    return p

def add(p,q,c=1):
    r=p+[0]*max(0,len(q)-len(p))
    for i,v in enumerate(q):r[i]+=c*v
    return trim(r)

def factor(p,b):
    return add(p,[0]*b+p,-1)

def divide(p,t):
    for i in range(t):
        assert sum(p)==0
        p=trim(list(accumulate(p)))
    return p

def conv(p,q):
    if len(p)>len(q):p,q=q,p
    a=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        if v:
            for j,u in enumerate(q):a[i+j]+=u*v
    return trim(a)

def sq(p):return sum(x*x for x in p)

def l1(p):return sum(map(abs,p))

def seed(m):
    p=[1];steps=[]
    for i in range(m):
        nz=[(i,u) for i,u in enumerate(p) if u]
        forbid={j-i for i,x in nz for j,y in nz if i<j and x*y<0}
        b=next(j for j in range(1,len(p)+1) if j not in forbid)
        p=factor(p,b);steps.append(b)
    assert max(map(abs,p))==1 and sum(divide(p,m))
    return p,steps

def box(p,L):
    a=list(accumulate(p+[0]*(L-1)))
    return [v-(a[i-L] if i>=L else 0) for i,v in enumerate(a)]

def filter_num(m,l,L):
    # sum C(m,i) B^i (L-B)^(m-i), B=1+...+T^(L-1).
    # Collect the powers of B by ordinary binomial expansion.
    F=[0];r=[1]
    for i in range(1,m+1):
        r=box(r,L)
        if i<l:continue
        c=sum(comb(m,v)*(-1)**(i-v)*comb(m-v,i-v) for v in range(l,i+1))*L**(m-i)
        F=add(F,r,c)
    assert sum(F)==L**m
    return F

def rounded(p,m,l,L):
    d=len(p)-1;t=m-l;a=divide(p,t)
    if t==0:return a,dict(width=1,exact=True)
    F=filter_num(m,l,L);D=L**m
    R=divide(add(F,[-D]),t)
    goal=conv(a,F)
    assert goal==add(conv(p,R),[D*x for x in a])
    if l1(goal)>l1(p)*D:return None
    # Derandomize independent mean-preserving rounding by conditional expectations.
    # Each stage minimizes the exact running square norm over the two neighbors.
    z=goal+[0]*max(0,len(R)+d-len(goal))
    b=[]
    for i,y in enumerate(R):
        q,r=divmod(y,D)
        diff={j:x for j,x in enumerate(p) if x}
        dot=sum(z[i+j]*x for j,x in diff.items())
        cp=min((-r,D-r),key=lambda t:2*t*dot+t*t*sq(p))
        assert (cp+y)%D==0
        b.append((cp+y)//D)
        for j,x in diff.items():z[i+j]+=x*cp
    assert all(x%D==0 for x in z)
    f=trim([x//D for x in z])
    assert f==add(a,conv(p,b))
    assert 4*sq(f)*D*D<=4*sq(goal)+len(R)*sq(p)*D*D
    assert l1(f)**2<=len(f)*sq(f)
    assert sum(divide(f,l))==sum(divide(p,m))
    return f,dict(width=L,quotient_mass=l1(a),filtered_mass_num=str(l1(goal)),den=str(D),exact=True)

def test(m,k):
    g,steps=seed(m)
    r=m//k;l=k*r
    d=len(g)-1
    for scale in [1,2,4,8,16,32,64]:
        L=1+scale*d//m
        sol=rounded(g,m,l,L)
        if sol:break
    assert sol,(m,k)
    u,stats=sol
    s=1
    vals=[(s+i)**r for i in range(len(u))]
    v=[sum(a*x**e for a,x in zip(u,vals)) for e in range(k+1)]
    assert all(x==0 for x in v[:-1]) and v[-1]==(-1)**l*factorial(l)*sum(divide(g,m))!=0
    assert all(sum(a*(x+5)**(r*e) for a,x in zip(u,range(len(u))))==v[e] for e in range(k+1))
    return dict(m=m,k=k,r=r,target=l,t=m-l,degree=d,steps=steps,output_degree=len(u)-1,
       mass=l1(u),maxbits=vals[-1].bit_length(),kth=str(v[-1]),**stats)

def main():
    assert __debug__
    report=[]
    for m in list(range(1,15))+[16,18,20]:
        cases=range(1,m+1) if m<13 else [3,m//2+1,m-1]
        for k in cases:
            a=test(m,k);report.append(a)
            if k==m//2+1:print(m,k,a['t'],a['degree'],a['output_degree'],a.get('quotient_mass'),a['mass'],flush=True)
    (PTH/'smoothing-check.json').write_text(json.dumps(report,indent=1)+'\n')
    print('passed',len(report),'tests, of which',sum(bool(a['t']) for a in report),'use nontrivial rounding')

if not __debug__:
    raise RuntimeError("Run without Python optimization so all checks execute")

if __name__=='__main__':main()
