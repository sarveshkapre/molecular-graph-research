// Free cell sets in the regular hexagonal tiling. C++17, no external libraries.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
#include <fstream>
using namespace std;
constexpr int M=14, V=4*M+2, SPACE=128, OFF=SPACE*64+64;
using P=pair<int,int>;
using Shape=array<unsigned short,M>;
using Key=uint64_t;
struct H {
  size_t operator()(Shape const &a)const{
    Key h=123456713;for(auto x:a)h=(h^x)*1099511628211ULL;return h^(h>>32);
  }
};
const int Nb[6]={SPACE,1,-SPACE+1,-SPACE,-1,SPACE-1};
const int Corn[6]={SPACE+1,2,1-SPACE,-SPACE-1,-2,SPACE-1};
Shape canonical(const int *xx,int n){
  Shape best={65535};
  int u[M],v[M];
  for(int t=0;t<n;t++){
    int b=xx[t]+OFF;u[t]=b/SPACE-64;v[t]=b%SPACE-64;
  }
  for(int r=0;r<6;r++){
    for(int j=0;j<2;j++){
      Shape out={};int m=65535;
      for(int t=0;t<n;t++) {
        int y=OFF+(j?v[t]*SPACE+u[t]:u[t]*SPACE+v[t]);
        out[t]=y;m=min(m,y);
      }
      for(int t=0;t<n;t++)out[t]-=m;
      sort(out.begin(),out.begin()+n);
      if(out<best)best=out;
    }
    for(int t=0;t<n;t++){int a=u[t]; u[t]=-v[t]; v[t]+=a;}
  }
  return best;
}
int adj[V][3],deg[V],idy[SPACE*SPACE],loc[V],n;
int build(const Shape &A,int m){
  n=0;int E=0;
  for(int i=0;i<m;i++){
    int x=(A[i]+OFF)/SPACE-64,y=(A[i]+OFF)%SPACE-64;
    int z=OFF+(2*x+y)*SPACE+3*y;
    int w[6];
    for(int j=0;j<6;j++){
      int u=z+Corn[j];assert(u>=0 && u<SPACE*SPACE);
      if(!idy[u]){assert(n<V);loc[n]=u;deg[n]=0;idy[u]=++n;}
      w[j]=idy[u]-1;
    }
    for(int j=0;j<6;j++){
      int a=w[j],b=w[(j+1)%6];
      if(find(adj[a],adj[a]+deg[a],b)==adj[a]+deg[a]){
        assert(deg[a]<3 && deg[b]<3);
        adj[a][deg[a]++]=b;adj[b][deg[b]++]=a;++E;
      }
    }
  }
  bool induced=true;
  for(int i=0;i<n;i++){
    int x=0;
    for(int c:Corn)x+=!!idy[loc[i]+c];
    if(x>deg[i])induced=false;
  }
  for(int i=0;i<n;i++)idy[loc[i]]=0;
  assert(E-n+1>=m);
  return E-n+1!=m ? 0:1+int(induced);
}
int match[V],col[V],seen[V],tick;
bool dfs(int i){
  if(seen[i]==tick)return false;seen[i]=tick;
  for(int j=0;j<deg[i];j++){
    int u=adj[i][j];if(match[u]<0 || dfs(match[u])){match[u]=i;return true;}
  }
  return false;
}
bool matchable(){
  if(n%2)return false;
  int t=0,l=0;
  for(int i=0;i<n;i++){
    match[i]=-1;
    int x=loc[i]%SPACE-64;col[i]=(x+192)%3;l+=col[i]==1;
    assert(col[i]!=0);
  }
  if(2*l!=n)return false;
  for(int i=0;i<n;i++)if(col[i]==1){
    ++tick;if(!dfs(i))return false;++t;
  }
  return 2*t==n;
}
Key signature(){
  // A bucket index only. All candidates are re-tested with exact integers by Python.
  Key b[V]={},s[V]={}; int stack[V],d[V];Key w[V];
  for(int a=0;a<n-1;a++){
    fill(d,d+n,-1);d[a]=0;w[a]=1;stack[0]=a;
    int tail=1;
    for(int t=0;t<tail;t++){
      int i=stack[t],l=d[i]+1;
      for(int u=0;u<deg[i];u++){
        int j=adj[i][u];if(d[j]==-1){d[j]=l;w[j]=0;stack[tail++]=j;}
        if(d[j]==l)w[j]+=w[i];
      }
    }
    assert(tail==n);
    for(int c=a+1;c<n;c++){++b[d[c]];s[d[c]]+=w[c];}
  }
  Key h=n;
  for(int i=1;i<n;i++){h=1315423911ULL*h+b[i];h=1315423911ULL*h+s[i];}
  return h;
}
struct Record{Key key;Shape a;int code;};
void dump(ostream &out,const Record &r,int m){
  out<<'['<<r.code<<",[";
  for(int j=0;j<m;j++){int x=OFF+r.a[j];if(j)out<<',';out<<'['<<x/SPACE-64<<','<<x%SPACE-64<<']';}
  out<<"]]";
}
int main(int argc,char** argv){
  assert(argc==3);const int stop=atoi(argv[1]);assert(stop>=1&&stop<=M);
  string dir=argv[2];ofstream p(dir+"/candidates.jsonl"),table(dir+"/enumerated.csv"),shapes(dir+"/small.jsonl");
  assert(p&&table&&shapes);vector<Shape> parents(1);
  table<<"cells,free,disks,induced,kekule,kekule_induced,cata,cata_induced,buckets,possible_pairs"<<endl;
  for(int m=1;m<=stop;m++){
    if(m>1){
      unordered_set<Shape,H> next;next.reserve(parents.size()*5);
      for(auto &a:parents){
        int x[M]={};for(int i=0;i<m-1;i++)x[i]=a[i];
        int cand[6*M];int r=0;
        for(int i=0;i<m-1;i++)for(int u:Nb)cand[r++]=a[i]+u;
        sort(cand,cand+r);
        for(int j=0;j<r;j++)if((!j||cand[j]!=cand[j-1])&&!binary_search(x,x+m-1,cand[j])){
          x[m-1]=cand[j];next.insert(canonical(x,m));
        }
      }
      parents.assign(next.begin(),next.end());sort(parents.begin(),parents.end());
    }
    vector<Record> list;list.reserve(parents.size());
    int ni=0,nk=0,nki=0,nc=0,nci=0,nb=0,np=0;
    for(auto &a:parents){
      int c=build(a,m);if(!c)continue;
      bool b=matchable();bool cat=n==4*m+2;
      ni+=c==2;nk+=b;nki+=b&&c==2;nc+=cat;nci+=cat&&c==2;
      list.push_back(Record{signature(),a,c+4*b+8*cat});
      if(m<=9){dump(shapes,list.back(),m);shapes<<'\n';}
    }
    sort(list.begin(),list.end(),[](const Record&a,const Record&b){return a.key<b.key || (a.key==b.key&&a.a<b.a);});
    for(size_t i=0;i<list.size();){
      size_t j=i+1;while(j<list.size() && list[j].key==list[i].key)++j;
      if(j>i+1){
        ++nb;np+=(j-i)*(j-i-1)/2;
        p<<'[';for(auto r=i;r<j;r++){if(r>i)p<<',';dump(p,list[r],m);}p<<"]\n";
      }
      i=j;
    }
    p.flush();shapes.flush();
    for(auto out:{&cout,(ostream*)&table})
      *out<<m<<','<<parents.size()<<','<<list.size()<<','<<ni<<','<<nk<<','<<nki<<','<<nc<<','<<nci<<','<<nb<<','<<np<<endl;
  }
}
