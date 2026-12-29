"""Re-enumerate connected subcubic graphs without the Lean catalogue."""
if not __debug__:
    raise RuntimeError("Run without -O")
from itertools import combinations
from collections import defaultdict,Counter
def canonical(G):
 n=len(G)
 def ref(c):
  while 1:
   b=[(c[i], tuple(sorted(c[u] for u in G[i]))) for i in range(n)]
   ix={k:i for i,k in enumerate(sorted(set(b)))}
   a=[ix[x] for x in b]
   if a==c:break
   c=a
  if len(ix)==n:
   return tuple(tuple(sorted(c[v] for v in G[u])) for u in sorted(range(n),key=c.__getitem__))
  j=min((c.count(a),a) for a in ix.values() if c.count(a)>1)[1]
  return min(ref(c[:v]+[len(ix)]+c[v+1:]) for v in range(n) if c[v]==j)
 return ref([0]*n)
def data(G):
 H=Counter()
 for i in range(len(G)):
  a=[0]*len(G);a[i]=1;seen={i}
  for d in range(1,len(G)):
   a=[sum(a[t] for t in row) for row in G]
   for j,c in enumerate(a):
    if c and j not in seen:
     seen.add(j)
     if i<j:H[d,c]+=1
   if len(seen)==len(G):break
 key=tuple(sum(h*c**e for (t,c),h in H.items() if d==t) for d in range(1,len(G)) for e in range(3))
 return key,H
graphs={((),)};special=[]
for n in range(1,10):
 if n>1:
  graphs={canonical(tuple([s+((n-1,) if v in add else ()) for v,s in enumerate(g)]+[add])) for g in graphs for deg in range(1,4) for add in combinations([u for u,row in enumerate(g) if len(row)<3],deg)}
 groups=defaultdict(list)
 for g in graphs:
  key,H=data(g);groups[key].append((g,H))
 pairs=[(a,b) for z in groups.values() for a,b in combinations(z,2) if a[1]!=b[1]]
 assert len(graphs)==(0,1,1,2,6,10,29,64,194,531)[n]
 print(n,len(graphs),len(pairs))
 special+=pairs
def listed(edges):
 adj=[[] for _ in range(9)]
 for t in edges.split():
  i,j=map(int,t);adj[i].append(j);adj[j].append(i)
 return canonical(adj)
A,B=map(listed,['01 05 12 16 23 28 34 45 48 56 67 78','01 04 12 17 23 34 38 45 56 58 67 78'])
assert len(special)==1 and {G for G,H in special[0]}=={A,B}
difference=data(A)[1].copy()
difference.subtract(data(B)[1])
assert difference==Counter({(3,1):-1,(3,2):3,(3,3):-3,(3,4):1})
print('Verified the unique exception and its four changed bins.')
