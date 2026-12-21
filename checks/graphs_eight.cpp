// Exact linear exclusions over F3 for small signed equilibria at three.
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
void test(){
 counters[n][0]++;if(counters[n][0]%1000000==0) stats("million");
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
  if(A.basis[m].nz())return;
 }
 counters[n][1]++;
 A.reduce(); B.reduce();
 auto forced=[&](int i,int j,int k){int t=idx[i][j][k];return A.fixed(t)||B.fixed(t);};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){
  if(int(forced(i,j,k))+forced(i,j,l)+forced(i,k,l)+forced(j,k,l)>=3)return;
 }
 counters[n][2]++;
 printf("%d %d %d ",n,m-A.rk,m-B.rk);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)printf("%c","-0+"[h[i][j]+1]);
 puts("");
}
void go(int i){
 if(i==n){test(); return;}
 // Each prefix class of the remaining vertices is sorted by the next edge.
 // Choose the first vertex to minimize degree then number of positive incident edges.
 int fixed=0,np=0;
 for(int j=0;j<i;j++)if(h[i][j]) { fixed++; np+=h[i][j]==1;}
 if(fixed+n-i-1<5) return;
 int maxval=1;for(int j=i+1;j<n;j++)maxval*=3;
 for(int mask=0;mask<maxval;mask++){
  int val=mask,d=fixed,p=np; bool ok=true;
  for(int j=i+1;j<n;j++){
   int c=val%3-1;val/=3;
   if(j>i+1 && c<h[i][j-1]){
    int a=0;
    while(a<i&&h[a][j]==h[a][j-1])a++;
    if(a==i){ok=false;break;}
   }
   h[i][j]=h[j][i]=c; d+=c!=0;p+=c==1;
  }
  if(!ok||d<5)continue;
  if(i==0 && 2*p>d)continue;
  deg[i]=d*10+p;
  if(i>0 && deg[i]<deg[0])continue;
  bool bad=false;
  for(int a=1;a<i;a++){
   int c=0;
   while(c<a&&h[c][a]==h[c][i])c++;
   if(c==a){
    int b=0;
    for(;b<n;b++)if(b!=a&&b!=i&&h[a][b]!=h[i][b])break;
    if(b<n&&h[a][b]>h[i][b]){bad=true;break;}
   }
  }
     if(i>0 && d==deg[0]/10 && d-p<deg[0]%10)continue;
   for(int a=0;a<i;a++) {
    int diff=0,opp=0;
    for(int b=0;b<n;b++)if(b!=a&&b!=i){
     diff+=h[a][b]!=h[i][b];opp+=h[a][b]!=-h[i][b];
    }
    if(diff==1||opp==1||(!opp&&h[a][i])){bad=true;break;}
   }
  if(!bad)go(i+1);
 }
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
 go(0);
 stats("summary");
}
