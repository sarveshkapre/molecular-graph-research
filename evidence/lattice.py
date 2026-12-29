"""Exact graph/hexagon routines. Python 3.10+. Axial cell coordinates."""
from collections import Counter
from math import gcd
from verify_cells import arrival as routes
C=((1,1),(0,2),(-1,1),(-1,-1),(0,-2),(1,-1))
N=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))

def add(p,q):return (p[0]+q[0],p[1]+q[1])

def sub(p,q):return (p[0]-q[0],p[1]-q[1])

def center(p):return (2*p[0]+p[1],3*p[1])

def axial(p):
    a,b=p
    assert b%3==0 and (a-b//3)%2==0
    return ((a-b//3)//2,b//3)

def norm(P):
    m=min(P)
    return tuple(sorted(sub(p,m) for p in P))

def orbit(P):
    for i in range(6):
        yield norm(P)
        yield norm([(q,p) for p,q in P])
        P=[(-q,p+q) for p,q in P]

def canon(P):return min(orbit(P))

def boundary(P):
    P=set(P);return {add(p,n) for p in P for n in N}-P

def edges(P):
    e=Counter()
    for p in P:
        v=[add(center(p),c) for c in C]
        for i in range(6):e[tuple(sorted((v[i-1],v[i])))]+=1
    return e

def graph(P):
    e=edges(P)
    L=sorted({x for k in e for x in k});ids={x:i for i,x in enumerate(L)}
    g=[[] for v in L]
    for u,v in e:
        g[ids[u]].append(ids[v]);g[ids[v]].append(ids[u])
    assert all(2<=len(a)<=3 for a in g)
    return [sorted(a) for a in g],L

def induced(P):
    g,L=graph(P);l=set(L)
    return all(len(a)==sum(add(v,b) in l for b in [(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)]) for a,v in zip(g,L))

def powers(g):
    """First nonzero coefficients of integer walk powers. No BFS."""
    n=len(g);D=[];Q=[]
    assert all(i not in e and sorted(set(e))==list(e) and all(i in g[j] for j in e) for i,e in enumerate(g))
    for i in range(n):
        row=[int(i==j) for j in range(n)];d=[-1]*n;q=[0]*n
        for k in range(n):
            for j,r in enumerate(row):
                if d[j]<0 and r>0:d[j]=k;q[j]=r
            if min(d)>=0:break
            row=[sum(row[v] for v in e) for e in g]
        assert min(d)>=0
        D.append(d);Q.append(q)
    assert all((D[i][j],Q[i][j])==(D[j][i],Q[j][i]) for i in range(n) for j in range(n))
    return D,Q


def profile(d,q,i,j):
    return sorted(zip(d[i],q[i],d[j],q[j]))


def counts(d,q):
    return Counter((d[i][j],q[i][j]) for i in range(len(d)) for j in range(i))


def moments(H,k):
    return tuple(tuple(sum(v*q**e for (a,q),v in H.items() if a==d) for d in range(1,max(x for x,_ in H)+1)) for e in range(k+1))


def delta(F,G):return [(d,q,F[d,q]-G[d,q]) for d,q in sorted(set(F)|set(G)) if F[d,q]!=G[d,q]]

def euclid(a,b):
    assert 1<=a<=b and gcd(a,b)==1
    w=[]
    while a!=b:
        if b-a>=a:b-=a;w.append('L')
        else:a,b=b-a,a;w.append('A')
    return ''.join(reversed(w))

def distH(P):
    g,V=graph(P);Z=Counter()
    for i in range(len(g)):
        d,q=routes(g,i)
        Z.update(zip(d[:i],q[:i]))
    return Z


def seam(P,u,v):
    g,L=graph(P);d,q=powers(g);return Counter(profile(d,q,L.index(u),L.index(v)))
