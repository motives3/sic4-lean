// Mixed products over F3. Read the output of graphs_eight on standard input.
// Build with C++17 and run with assertions enabled.
#include <cstdint>
#include <cstdio>
#include <array>
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstring>
#ifdef _MSC_VER
#include <intrin.h>
static inline int ctz(uint64_t a){unsigned long r;_BitScanForward64(&r,a);return int(r);}
#else
static inline int ctz(uint64_t a){return __builtin_ctzll(a);}
#endif
using namespace std;
using U = uint64_t;
struct Row {
 U p=0,m=0;
 void add(Row r) {
  U z=~(p | m), w=~(r.p | r.m);
  U l=(z&r.p)|(p&w)|(m&r.m), n=(z&r.m)|(m&w)|(p&r.p);
  p=l; m=n;
 }
 Row neg() const {return {m,p};}
 void put(int col,int val){
  U mask=1ULL<<col;
  if((val+12)%3==1) p|=mask;
  if((val+12)%3==2) m|=mask;
 }
 U nz() const {return p|m;}
 int entry(int col) const {return int(p>>col&1) - int(m>>col&1);}
};
struct System {
 int n=0,rk=0;
 Row basis[64]{};
 void insert(Row r){
  while(r.nz()){int j=ctz(r.nz());
   int c=r.entry(j);
   if(!c) continue;
   if(!basis[j].nz()) {basis[j]=c>0?r:r.neg();rk++;return;}
   r.add(c>0?basis[j].neg():basis[j]);
  }
 }
 void reduce(){
  for(int j=n-1;j>=0;j--) if (basis[j].nz()){
   for(int l=j+1;l<n;l++) if (basis[l].nz()){
    int c=basis[j].entry(l);
    if(c) basis[j].add(c>0?basis[l].neg():basis[l]);
   }
  }
 }
 bool fixed(int t){return basis[t].nz() && (basis[t].nz()&((1ULL<<n)-1))==(1ULL<<t);}
};
int n,m;
int h[8][8], deg[8],sgn[8][8][8],idx[8][8][8];
long long counters[9][10];
void stats(const char* label){
 fprintf(stderr,"%s",label);for(int i=0;i<6;i++)fprintf(stderr," %lld",counters[n][i]);fprintf(stderr,"\n");
}

#include <string>
#include <iostream>
constexpr int nw=10;
struct Block {
 Row a[nw]{};
 void insert(int idx,int val){
  a[idx/64].put(idx%64,val);
 }
 void add(const Block &r,int sign,int lo=0,int hi=nw){
  for(int j=lo;j<hi;++j)a[j].add(sign>0?r.a[j]:r.a[j].neg());
 }
};
struct Large {
 int nblocks,rk;
 Block rows[64*nw];
 void clear(int dim){
  assert(dim<=nw*64);
  nblocks=(dim+63)/64; rk=0;
  memset(rows,0,dim*sizeof(Block));
 }
 bool reduce(Block &b,bool saving){
  for(int j=0;j<nblocks;++j)while(b.a[j].nz()) {
   int q=ctz(b.a[j].nz()),sign=b.a[j].entry(q);
   auto &v=rows[64*j+q];
   if(!v.a[j].nz()){
    if(saving){
     for(int t=j;t<nblocks;++t)v.a[t]=sign==1?b.a[t]:b.a[t].neg();
     rk++;
    }
    return false;
   }
   b.add(v,-sign,j,nblocks);
  }
  return true;
 }
};
Large L;
int S[56][56],R[56][56];
int ns,nr;
int solution(System &a,int out[][56],bool affine){
 int dim=0;
 for(int k=0;k<=m;k++)if(!a.basis[k].nz() && (affine||k!=m)){
  for(int j=0;j<m;j++)out[j][dim]=j==k?1:-a.basis[j].entry(k);
  dim++;
 }
 return dim;
}
void mixed(Block &q,int x,int y,int sign){
 for(int i=0;i<ns;i++)if(S[x][i]){
  Block t;
  for(int j=0;j<nr;j++)if(R[y][j])t.insert(i*nr+j,R[y][j]);
  q.add(t,sign*S[x][i],i*nr/64,((i+1)*nr+63)/64);
 }
}
bool avoid(System &A,System &B,bool check){
 auto forced=[&](int i,int j,int k){
  int t=idx[i][j][k];
  if(A.fixed(t)||B.fixed(t))return true;
  if(!check)return false;
  Block u;for(int a=0;a<nr;a++)if(R[t][a])u.insert((ns-1)*nr+a,R[t][a]);
  return L.reduce(u,false);
 };
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){
  if(int(forced(i,j,k))+forced(i,j,l)+forced(i,k,l)+forced(j,k,l)>=3)return false;
 }
 return true;
}
bool test(){
 System A,B;
 A.n=B.n=m;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
  Row s,b;int d=0;
  for(int l=0;l<n;l++) if(h[i][l]){
   d+=h[i][l]; if(l==j)continue;
   s.put(idx[i][j][l],h[i][l]);
   b.put(idx[i][j][l],sgn[i][j][l]*h[i][l]);
  }
  s.put(m,d+h[i][j]); A.insert(s); B.insert(b);
  assert(!A.basis[m].nz());
 }
 A.reduce(); B.reduce();
 assert(avoid(A,B,false));
 ns=solution(A,S,true);
 nr=solution(B,R,false);
 if(ns*nr>64*nw)return true;
 L.clear(ns*nr);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){
  int t[4]={idx[i][j][k],idx[i][j][l],idx[i][k][l],idx[j][k][l]};
  for(int next=1;next<4;next++){
   int u[4]={0,next,0,0};int a=2;
   for(int c=1;c<4;c++)if(c!=next)u[a++]=c;
   Block r;
   for(int c=0;c<4;c++)mixed(r,t[u[c^1]],t[u[c]],u[c]%2 ? -1 : 1);
   L.reduce(r,true);
  }
  if(L.rk==ns*nr)return false;
 }
 return avoid(A,B,true);
}
int main(){
 n=8;m=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  int a[3]={i,j,k};
  do{
   int u=a[0],v=a[1],w=a[2];
   idx[u][v][w]=m;
   sgn[u][v][w]=((u>v)+(v>w)+(u>w))%2?-1:1;
  }while(next_permutation(a,a+3));
  m++;
 }
 string w;
 int c,a,b;
 ios::sync_with_stdio(false);
 while(cin>>c>>a>>b>>w){
  assert(c==8 && w.size()==28);
  int pos=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   char ch=w[pos++];
   h[i][j]=h[j][i]=ch=='+'?1:ch=='-'?-1:0;
  }
  counters[n][0]++;
  if(test()){
   counters[n][1]++;
   cout<<n<<" "<<a<<" "<<b<<" "<<w<<"\n";
  }
 }
 stats("mixed");
}
