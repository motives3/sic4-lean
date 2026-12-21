// Replay row operations over F_3[j], j^2=-1, using little-endian records.
// Usage: tool verify 3 systems.bin witnesses.bin. Both inputs are read-only.
#ifdef NDEBUG
#error Keep assertions enabled for certificate verification.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
using namespace std;
using elem=uint16_t;
const int n=1820,N=455;
int deg[n],prod[13][N];
struct Row {
   vector<elem> x,y;
   bool present() const {return !x.empty();}
   void resize(int k){x.resize(k);y.resize(k);}
};
struct Step {uint16_t number,variable,lead;};
static_assert(sizeof(Step)==6,"unexpected alignment");
template<int p> int inverse(int a){
   for(int i=1;i<p;i++)if(i*a%p==1)return i;
   abort();
}
template<int p> int addrow(Row& r,vector<Row>& piv){
   int cnt=0;
   elem *x=r.x.data(),*y=r.y.data();
   for(int j=int(r.x.size())-1;j>=0;j--){
     int a=x[j]%p,b=y[j]%p;
     if(!a&&!b)continue;
     if(!piv[j].present()){
       auto &t=piv[j];t.resize(j+1);
       int u=inverse<p>((a*a+b*b)%p);
       int A=u*a%p,B=u*b%p;
       for(int l=0;l<=j;l++){
         t.x[l]=(x[l]*A+y[l]*B)%p;
         t.y[l]=(y[l]*A+x[l]*(p-B))%p;
       }
       assert(t.x[j]==1&&t.y[j]==0);
       return j;
     }
     if(cnt==300){
       for(int l=0;l<j;l++){x[l]%=p;y[l]%=p;}
       cnt=0;
     }
     const elem *u=piv[j].x.data(), *v=piv[j].y.data();
     // At p=3 each component accumulates at most 2 + 300*8.
     elem A=(p-a)%p,B=(p-b)%p,D=b;
     if(!B){
        for(int l=0;l<j;l++){x[l]+=A*u[l];y[l]+=A*v[l];}
     } else {
        for(int l=0;l<j;l++){x[l]+=A*u[l]+D*v[l];y[l]+=A*v[l]+B*u[l];}
     }
     cnt++;
   }
   return -1;
}
void setup(){
 int i=0;
 map<array<int,4>,int> sys;
 for(int a=0;a<13;a++)for(int b=a;b<13;b++)for(int c=b;c<13;c++)
 for(int d=c;d<13;d++){
   sys[{a,b,c,d}]=i;
   deg[i++]=(a>0)+(b>0)+(c>0)+(d>0);
 }
 assert(i==n);
 for(auto &t:sys)if(deg[t.second]<4){
    for(int b=1;b<13;b++){
       auto a=t.first;
       a[0]=b;
       sort(a.begin(),a.end());
       prod[b][t.second]=sys.at(a);
    }
 }
}
template<int p> void run(FILE *f,FILE *out){
 uint16_t data[5];
 while(true){
    size_t nr=fread(data,2,5,f);
    if(!nr){assert(feof(f));return;}
    assert(nr==5);
    int target=data[3],eqn=data[4];
    vector<Row> eq(eqn),piv(n);
    for(auto &e:eq){
       uint8_t bytes[n];assert(fread(bytes,1,n,f)==n);
       int k=n;while(k&&!bytes[k-1])--k;
       e.resize(k);
       for(int j=0;j<k;j++){assert(bytes[j]<p*p);e.x[j]=bytes[j]%p;e.y[j]=bytes[j]/p;}
    }
    vector<Step> path;
    auto use=[&](int k,int t){
       Row row;
       if(!t){assert(k<eqn);row=eq[k];}
       else {
          assert(k<path.size()&&t<=12);
          int j=path[k].lead;
          assert(j<N);
          row.resize(prod[t][j]+1);
          for(int l=0;l<=j;l++){
             int m=prod[t][l];
             row.x[m]=piv[j].x[l];row.y[m]=piv[j].y[l];
          }
       }
       int j=addrow<p>(row,piv);
       if(j>=0)path.push_back({uint16_t(k),uint16_t(t),uint16_t(j)});
       return j;
    };
    uint16_t in[6];assert(fread(in,2,6,out)==6);
    assert(equal(data,data+5,in)&&in[5]<=n);
    for(int z=0;z<in[5];z++){
       Step step;assert(fread(&step,sizeof(step),1,out)==1);
       assert(use(step.number,step.variable)==step.lead);
    }
    assert((!target && piv[0].present())||(target&&int(path.size())>=n-target));
    printf("%d %d %d target %d left %d%s",data[0],data[1],data[2],target,n-int(path.size()),piv[0].present()?" unit":"");
    for(int d=0;d<=4;d++){
       int z=0;for(int j=0;j<n;j++)if(deg[j]==d&&!piv[j].present())z++;
       printf(" %d",z);
    }
    printf("\n");fflush(stdout);
 }
}
int main(int argc,char **argv){
 assert(argc==5);
 assert(string(argv[1])=="verify"&&string(argv[2])=="3");
 setup();
 FILE *input=fopen(argv[3],"rb");assert(input);
 FILE *out=fopen(argv[4],"rb");assert(out);
 run<3>(input,out);
 assert(fgetc(out)==EOF);
 fclose(input);fclose(out);
}
