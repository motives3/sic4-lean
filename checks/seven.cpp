// Seven labels, no nine-field quartet. A pivot of four labels
// and a triangle on three further labels. Retain all degenerate charts.
#ifdef NDEBUG
#error Enable assertions for this check
#endif
// C++17, with optional OpenMP. Compile with assertions turned on.
// Arguments: split or inert, then optional first and past-last orbit indices.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
#include <string>
using namespace std;
using ll = long long;
using Row = array<int,4>;
using Matrix = array<Row,4>;
constexpr int B=81, Z=B*B, D=9, D2=D*D*D*D;
int plus2[B][B],times2[B][B],neg2[B],recip[Z],pack[Z],limit,m;
bool unitary;
vector<int> phase,logs,classes;
int mod(int a){return (a%m+m)%m;}
int add(int a,int b){
    if(!unitary)return plus2[a][b];
    return plus2[a%B][b%B]+B*plus2[a/B][b/B];
}
int neg(int a){
    if(!unitary)return neg2[a];
    return neg2[a%B]+B*neg2[a/B];
}
int mul(int a,int b){
    if(!unitary)return times2[a][b];
    int u=a%B,v=a/B,w=b%B,t=b/B;
    return plus2[times2[u][w]][times2[9][times2[v][t]]]
        + B*plus2[times2[v][w]][times2[u][t]];
}
int power(int a,int n){
    int b=1;
    for(;n;n/=2,a=mul(a,a)) if(n%2)b=mul(a,b);
    return b;
}
void setup(){
    m=unitary?82:80; limit=unitary?Z:B;
    for(int a=0;a<B;a++) for(int b=0;b<B;b++){
        auto sum=[](int x,int y){return (x+y)%3+3*((x/3+y/3)%3);};
        auto prod=[](int x,int y){
            return (6+(x%3)*(y%3)-(x/3)*(y/3))%3+3*(((x%3)*(y/3)+(y%3)*(x/3))%3);
        };
        // s^2=-1, t^2=2+s
        int i=a%9,j=a/9,k=b%9,l=b/9;
        plus2[a][b]=sum(i,k)+9*sum(j,l);
        neg2[a]=prod(2,i)+9*prod(2,j);
        times2[a][b]=sum(prod(i,k),prod(5,prod(j,l)))+9*sum(prod(j,k),prod(i,l));
    }
    for(int a=0;a<limit;a++){
        recip[a]=power(a,limit-2);
        if(a)assert(mul(recip[a],a)==1);
        pack[a]=0; for(int j=0,d=1,t=a;j<8;j++,t/=3,d*=D) pack[a]+=d*(t%3);
    }
    int g=2;
    for(;g<limit;g++){
        int x=1,n=0;
        do{x=mul(x,g);n++;}while(x!=1);
        if(n==m)break;
    }
    assert(g<limit);
    logs.assign(limit,-1);
    for(int a=1,i=0;i<m;i++,a=mul(g,a)){
        assert(logs[a]<0);
        logs[a]=i; phase.push_back(a);
    }
    cout<<"alphabet "<<m<<" generator "<<g<<endl;
}
bool inverse(Matrix a,Matrix& b){
    b={};
    for(int i=0;i<4;i++) b[i][i]=1;
    for(int i=0;i<4;i++){
        int j=i;
        while(j<4&&!a[j][i])j++;
        if(j==4)return false;
        swap(a[i],a[j]);swap(b[i],b[j]);
        int c=recip[a[i][i]];
        for(int k=0;k<4;k++){
            a[i][k]=mul(c,a[i][k]);b[i][k]=mul(c,b[i][k]);
        }
        for(j=0;j<4;j++) if(i!=j){
            int d=neg(a[j][i]);
            for(int k=0;k<4;k++){
                a[j][k]=add(a[j][k],mul(d,a[i][k]));
                b[j][k]=add(b[j][k],mul(d,b[i][k]));
            }
        }
    }
    return true;
}
int code(int a,int b,int c){return (a*m+b)*m+c;}
struct Pivot{int a,b,c,size;Matrix inv;};
vector<Pivot> pivots;
void orbits(){
    classes.assign(m*m*m,-1);
    int singular=0;
    for(int a=0;a<m;a++) for(int b=0;b<m;b++) for(int c=0;c<m;c++){
        if(classes[code(a,b,c)]!=-1)continue;
        Matrix e={},g={},inv;
        e[1][2]=a;e[1][3]=b;e[2][3]=c;
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            if(j<i)e[i][j]=-e[j][i];
            g[i][j]=i==j?3:phase[mod(e[i][j])];
        }
        bool nonsing=inverse(g,inv);
        int group=nonsing?int(pivots.size()):m*m*m, size=0;
        Row s={0,1,2,3};
        do{
            auto t=[&](int i,int j){return e[s[0]][s[i]]+e[s[i]][s[j]]+e[s[j]][s[0]];};
            int u=t(1,2),v=t(1,3),w=t(2,3);
            for(int f:{1,-1,3,-3,9,-9,27,-27}){
                const int shift=(abs(f)==3||abs(f)==27)?m/2:0;
                int& z=classes[code(mod(f*u+shift),mod(f*v+shift),mod(f*w+shift))];
                assert(z<0||z==group);
                if(z<0){z=group;size++;}
            }
        }while(next_permutation(s.begin(),s.end()));
        if(nonsing)pivots.push_back({a,b,c,size,inv});
        else singular+=size;
    }
    int total=singular;
    for(auto &p:pivots)total+=p.size;
    assert(total==m*m*m && *min_element(classes.begin(),classes.end())>=0);
    cout<<"pivots "<<pivots.size()<<" singular "<<singular<<" total "<<total<<endl;
}
struct Point{int i,j,k;};
bool rational(int a,int b,int c){
    int step=unitary?41:10;
    return a%step==0 && b%step==0 && c%step==0;
}
vector<Point> vertices(int index){
    auto &p=pivots[index]; int a=p.a,b=p.b,c=p.c,d=mod(a+c-b);
    if(rational(a,b,c))return {};
    // Diagonal equation: constant plus six functions of differences.
    int h[4][4][122]={};
    int diag=neg(3);
    for(int r=0;r<4;r++){
        diag=add(diag,p.inv[r][r]);
        for(int s=r+1;s<4;s++)for(int t=0;t<m;t++)
            h[r][s][t]=add(mul(p.inv[r][s],phase[t]),mul(p.inv[s][r],recip[phase[t]]));
    }
    vector<Point> out;
    // Targets of L k + R/k = t, with (i,j) fixed. Scan alphabet for k.
    for(int i=0;i<m;i++){
        int u[122];
        for(int k=0;k<m;k++)u[k]=add(h[0][3][k],h[1][3][mod(k-i)]);
        for(int j=0;j<m;j++)if(classes[code(a,i,j)]>=index){
            int z=neg(add(add(diag,h[0][1][i]),add(h[0][2][j],h[1][2][mod(j-i)])));
            int e=mod(a+j-i);
            for(int k=0;k<m;k++){
                if(add(u[k],h[2][3][k>=j?k-j:k-j+m])!=z)continue;
                if(classes[code(b,i,k)]<index||classes[code(c,j,k)]<index||
                   classes[code(d,e,mod(b+k-i))]<index)continue;
                if(rational(a,i,j)||rational(b,i,k)||rational(c,j,k)||
                   rational(d,e,mod(b+k-i)))continue;
                out.push_back({i,j,k});
            }
        }
    }
    return out;
}
uint8_t reduce2[D2],test[B][B];
void table(){
    for(int w=0;w<D2;w++)reduce2[w]=0;
    for(int w=0;w<D2;w++)for(int t=w,c=1;c<B;t/=D,c*=3) reduce2[w]+=c*(t%D%3);
    for(int a=0;a<B;a++)for(int b=0;b<B;b++)
        test[a][b]=unitary?(logs[a+B*b]>=0):(times2[a][b]==1);
}
// Linear constraint from the edge (0,1). The nine missing labels h give
// B_h=T[A,h]T[h,A] on the pivot A, with all four diagonal entries tau=1.
// s=(tau,B10,B12,B13,B20,B30), p=(B01,B02,B03,B21,B23,B31,B32).
// f=B01 and f*s=(B01,tau,B02,B03,B21,B31). Slot 7 denotes tau=B00.
constexpr int pr[8]={0,0,0,2,2,3,3,0},pc[8]={1,2,3,1,3,1,2,0};
constexpr int sr[6]={0,1,1,1,2,3},sc[6]={0,0,2,3,0,0};
constexpr int fs[6]={0,7,1,2,3,5};
using Equation=array<int,13>;
using Moment=array<array<int,8>,6>;
Equation equation(const Matrix& z,int rhs){
    // sum_ab z_ab B_ab = rhs * tau
    Equation e;
    for(int i=0;i<7;i++)e[i]=z[pr[i]][pc[i]];
    e[7]=neg(rhs);
    for(int i=0;i<4;i++)e[7]=add(e[7],z[i][i]);
    for(int i=1;i<6;i++)e[7+i]=z[sr[i]][sc[i]];
    return e;
}
struct Geometry{
    Equation trace;
    Moment pivot_sum;
    vector<Equation> eq;
    vector<Moment> delta;
    void setup(const Pivot& p,int n){
        eq.resize(n);delta.resize(n);
        Matrix c={},z={};
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            c[i][j]=(i==j?3:1);
            z[i][j]=p.inv[j][i];
        }
        c[1][2]=phase[p.a];c[1][3]=phase[p.b];c[2][3]=phase[p.c];
        c[2][1]=recip[c[1][2]];c[3][1]=recip[c[1][3]];c[3][2]=recip[c[2][3]];
        trace=equation(z,3);
        // Sum B_h(a,b)*B_h(d,e) over all labels except the pivot.
        for(int i=0;i<6;i++)for(int j=0;j<8;j++){
            int a=pr[fs[i]],b=pc[fs[i]],d=pr[j],e=pc[j];
            int t=add(mul(c[a][b],c[d][e]),mul(c[a][e],c[d][b]));
            for(int h=0;h<4;h++)t=add(t,neg(mul(mul(c[a][h],c[h][b]),mul(c[d][h],c[h][e]))));
            pivot_sum[i][j]=t;
        }
    }
    void vertex(int x,const Row& u,const Row& r,const Row& d){
        Matrix z;
        for(int a=0;a<4;a++)for(int b=0;b<4;b++)z[a][b]=mul(r[a],d[b]);
        eq[x]=equation(z,1);
        int e[8];
        for(int i=0;i<8;i++)e[i]=mul(u[pr[i]],recip[u[pc[i]]]);
        for(int i=0;i<6;i++)for(int j=0;j<8;j++)
            delta[x][i][j]=neg(mul(e[fs[i]],e[j]));
    }
    // Return -1 for a contradiction, 0..6 for a consistent linear system
    // of that rank, and 7 for a degenerate chart retained without filtering.
    int test_edge(int a,int b,int c)const{
        Equation e[4]={trace,eq[a],eq[b],eq[c]};
        int piv[4],r=0;
        bool used[7]={};
        for(int j=0;j<7&&r<4;j++){
            int i=r;while(i<4&&!e[i][j])i++;
            if(i==4)continue;
            swap(e[i],e[r]);
            int t=recip[e[r][j]];
            for(int k=j;k<13;k++)e[r][k]=mul(t,e[r][k]);
            for(i=0;i<4;i++)if(i!=r&&e[i][j]){
                int f=neg(e[i][j]);
                for(int k=j;k<13;k++)e[i][k]=add(e[i][k],mul(f,e[r][k]));
            }
            used[j]=true;piv[r++]=j;
        }
        if(r<4)return 7;
        // Write p = Y q + X s, where q consists of the three free p slots.
        int free[3],nf=0,y[7][3]={};
        for(int i=0;i<7;i++)if(!used[i]){free[nf]=i;y[i][nf++]=1;}
        assert(nf==3);
        for(int i=0;i<4;i++)for(int j=0;j<3;j++)y[piv[i]][j]=neg(e[i][free[j]]);
        // h records the s-rows against (p,tau) of Z=sum_h f * (p,s)(p,s)^t.
        int h[6][8];
        for(int i=0;i<6;i++)for(int j=0;j<8;j++)
            h[i][j]=add(add(pivot_sum[i][j],delta[a][i][j]),add(delta[b][i][j],delta[c][i][j]));
        // K=X Z_sp. The fixed part of Z_pp is K+Y(K[:,free])^t.
        int k[7][7]={};
        for(int i=0;i<4;i++)for(int d=0;d<6;d++){
            int f=neg(e[i][7+d]);
            for(int j=0;j<7;j++)k[piv[i]][j]=add(k[piv[i]][j],mul(f,h[d][j]));
        }
        auto fixed=[&](int i,int j){
            if(i==7)return h[0][j];
            if(j==7)return h[0][i];
            int t=k[i][j];
            for(int d=0;d<3;d++)t=add(t,mul(y[i][d],k[j][free[d]]));
            return t;
        };
        // Remaining 3-by-3 array of slots, after deleting row 1 and column 0.
        // [[0,1,2],[3,7,4],[5,6,7]]
        constexpr int det[9][4]={{0,7,1,3},{0,4,2,3},{1,4,2,7},
                                 {0,6,1,5},{0,7,2,5},{1,7,2,6},
                                 {3,6,7,5},{3,7,4,5},{7,7,4,6}};
        int z[9][7]={};
        for(int t=0;t<9;t++){
            for(int sign=0;sign<2;sign++){
                int i=det[t][2*sign],j=det[t][2*sign+1];
                int v=fixed(i,j);
                z[t][6]=add(z[t][6],sign?neg(v):v);
                if(i==7||j==7)continue;
                int col=0;
                for(int d=0;d<3;d++)for(int g=d;g<3;g++){
                    v=mul(y[i][d],y[j][g]);
                    if(d!=g)v=add(v,mul(y[i][g],y[j][d]));
                    z[t][col]=add(z[t][col],sign?neg(v):v);col++;
                }
            }
        }
        r=0;
        for(int j=0;j<6;j++){
            int i=r;while(i<9&&!z[i][j])i++;
            if(i==9)continue;
            swap(z[i],z[r]);
            int t=recip[z[r][j]];
            for(int k=j;k<7;k++)z[r][k]=mul(t,z[r][k]);
            for(i=r+1;i<9;i++)if(z[i][j]){
                int f=neg(z[i][j]);
                for(int k=j;k<7;k++)z[i][k]=add(z[i][k],mul(f,z[r][k]));
            }
            r++;
        }
        for(int i=r;i<9;i++)if(z[i][6])return -1;
        return r;
    }
};
constexpr int cap=65536;
struct Stats{ll n=0,pairs=0,edges=0,hits=0;array<ll,9> ranks={};};
struct Clique{
    vector<Point> v;
    vector<uint64_t> adj;
    int index,n,width;
    int list[3];
    Geometry geo;
    Stats stat;
    stringstream solutions;
    bool link(int i,int j)const{
        return (adj[size_t(i)*width+j/64]>>(j%64))&1;
    }
    void dfs(int depth,const vector<int>& cand){
        if(depth==2){
            for(int y:cand){
                list[2]=y;
                int rank=geo.test_edge(list[0],list[1],list[2]);
                stat.ranks[rank+1]++;
                if(rank<0)continue;
                if(stat.hits<cap){ solutions<<"solution "<<index<<" "<<rank;
                for(int l:list)solutions<<" "<<code(v[l].i,v[l].j,v[l].k);
                solutions<<"\n";}stat.hits++;
            }
            return;
        }
        vector<int> next;
        for(int j=0;j+3-depth<=int(cand.size());j++){
            list[depth]=cand[j];next.clear();
            for(int k=j+1;k<int(cand.size());k++)if(link(cand[j],cand[k]))next.push_back(cand[k]);
            if(int(next.size())>=2-depth)dfs(depth+1,next);
        }
    }
    void run(int idx){
        index=idx;v=vertices(index);
        auto &p=pivots[index];
        n=int(v.size());width=(n+63)/64;stat.n=n;
        if(n<3)return;
        geo.setup(p,n);
        stat.pairs=ll(n)*(n-1)/2;
        adj.assign(size_t(width)*n,0);
        vector<vector<int>> edges(n);
        constexpr int left[6]={0,0,0,1,1,2};
        constexpr int right[6]={1,2,3,2,3,3};
        int l[6]={0,0,0,p.a,p.b,p.c};
        vector<array<int,6>> ts(n);
        vector<Row> columns(n);
        for(int x=0;x<n;x++){
            columns[x]={0,v[x].i,v[x].j,v[x].k};
            for(int j=0;j<6;j++)
                ts[x][j]=mod(l[j]+columns[x][right[j]]-columns[x][left[j]]);
        }
        for(int x=0;x<n;x++){
            Row u={1,phase[v[x].i],phase[v[x].j],phase[v[x].k]},f={},g={};
            for(int j=0;j<4;j++)for(int k=0;k<4;k++){
                f[j]=add(f[j],mul(recip[u[k]],p.inv[k][j]));
                g[j]=add(g[j],mul(p.inv[j][k],u[k]));
            }
            geo.vertex(x,u,f,g);
            int lookup[4][122];
            for(int r=0;r<4;r++)for(int t=0;t<m;t++){
                lookup[r][t]=pack[mul(f[r],phase[t])];
                if(!unitary)lookup[r][t]+=D2*pack[mul(g[r],recip[phase[t]])];
            }
            auto value=[&](int y){
                return lookup[0][0]+lookup[1][v[y].i]+lookup[2][v[y].j]+lookup[3][v[y].k];
            };
            int z=value(x);
            assert(reduce2[z%D2]==3 && reduce2[z/D2]==(unitary?0:3));
            for(int y=x+1;y<n;y++){
                z=value(y);
                if(test[reduce2[z%D2]][reduce2[z/D2]]){
                    int angle=logs[unitary?(reduce2[z%D2]+B*reduce2[z/D2]):reduce2[z%D2]];
                    assert(angle>=0);
                    // The six quartets formed with two old anchors and x,y.
                    bool ok=true;
                    for(int j=0;j<6;j++){
                        int a=ts[x][j],b=ts[y][j],
                            c=mod(columns[x][left[j]]+angle-columns[y][left[j]]);
                        if(rational(a,b,c)||classes[code(a,b,c)]<index){ok=false;break;}
                    }
                    if(!ok)continue;
                    adj[size_t(x)*width+y/64]|=uint64_t(1)<<(y%64);
                    edges[x].push_back(y);
                    stat.edges++;
                }
            }
        }
        for(int x=0;x<n;x++)if(edges[x].size()>=2){
            list[0]=x;dfs(1,edges[x]);
        }
    }
};
int main(int argc,char** argv){
    assert(argc>=2);
    string mode=argv[1];
    assert(mode=="split"||mode=="inert");
    unitary=mode=="inert";
    setup();orbits();table();
    assert(pivots.size()==(unitary?3163:3017));
    int start=argc>2?atoi(argv[2]):0;
    int stop=argc>3?atoi(argv[3]):int(pivots.size());
    assert(0<=start&&start<=stop&&stop<=int(pivots.size()));
    auto t=chrono::steady_clock::now();
    array<ll,9> ranks={};
    ll skipped=0,kept=0;
    for(int first=start;first<stop;first+=32){
        int last=min(stop,first+32);
        vector<Stats> results(last-first);
        vector<string> records(last-first);
        #pragma omp parallel for schedule(dynamic,1) num_threads(4)
        for(int i=first;i<last;i++){
            Clique graph;graph.run(i);results[i-first]=graph.stat;
            records[i-first]=graph.solutions.str();
        }
        ll count=0,n=0,pairs=0,edges=0,hits=0;
        for(int i=first;i<last;i++){
            auto &s=results[i-first];count+=pivots[i].size;
            n+=s.n;pairs+=s.pairs;edges+=s.edges;hits+=s.hits;
            for(int r=0;r<=8;r++)ranks[r]+=s.ranks[r];
            kept+=s.hits;
            if(s.hits>cap)skipped+=s.hits-cap;
            if(s.hits){
                auto &p=pivots[i];
                cout<<"seed "<<i<<" "<<p.a<<" "<<p.b<<" "<<p.c<<"\n"<<records[i-first];
            }
        }
        cout<<"block "<<first<<" "<<last<<" "<<count<<" "<<n<<" "<<pairs<<" "<<edges<<" "<<hits<<endl;
        cerr<<last<<"/"<<stop<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"s\n";
    }
    for(int r=0;r<=8;r++)if(ranks[r])cout<<"rank "<<r-1<<" "<<ranks[r]<<endl;
    assert(kept==accumulate(ranks.begin()+1,ranks.end(),0LL));
    cout<<"total "<<accumulate(ranks.begin(),ranks.end(),0LL)
        <<" kept "<<kept<<" truncated "<<skipped<<endl;
}
