// Uniform square alphabets. Each matrix line records a pivot orbit
// and the fifteen upper exponents after dephasing at the first label.
#include "field.hpp"

int code(int a,int b,int c){return (a*m+b)*m+c;}
struct Pivot{int a,b,c,size;Matrix inv;};
vector<Pivot> pivots;
vector<int> classes;
void orbits(){
    // Pure and singular quartets receive the sentinel index m^3.
    int all=m*m*m;
    classes.assign(all,-1);
    int pure=0,singular=0;
    for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int c=0;c<m;c++){
        if(((a|b|c)&1)==0){classes[code(a,b,c)]=all; pure++; continue;}
        if(classes[code(a,b,c)]!=-1)continue;
        Matrix e={},g={},inv;
        e[1][2]=a;e[1][3]=b;e[2][3]=c;
        for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            if(j<i)e[i][j]=-e[j][i];
            g[i][j]=i==j?3:phase[mod(e[i][j])];
        }
        bool nonsing=inverse(g,inv);
        int group=nonsing?int(pivots.size()):all, size=0;
        Row s={0,1,2,3};
        do{
            auto t=[&](int i,int j){return e[s[0]][s[i]]+e[s[i]][s[j]]+e[s[j]][s[0]];};
            int u=t(1,2),v=t(1,3),w=t(2,3);
            for(int h=0,f=1;h<8;h++,f*=3)for(int sign:{1,-1}){
                const int shift=h%2?m/2:0;
                int& z=classes[code(mod(sign*f*u+shift),mod(sign*f*v+shift),mod(sign*f*w+shift))];
                assert(z<0||z==group);
                if(z<0){z=group;size++;}
            }
        }while(next_permutation(s.begin(),s.end()));
        if(nonsing)pivots.push_back({a,b,c,size,inv});
        else singular+=size;
    }
    int total=singular+pure;
    for(auto &p:pivots)total+=p.size;
    assert(total==all&&*min_element(classes.begin(),classes.end())>=0);
    cout<<"pivots "<<pivots.size()<<" singular "<<singular<<" base "<<pure<<" total "<<total<<endl;
}
struct Stats{
    ll total=0,n=0,pairs=0,edges=0,free=0;
    array<ll,5> cliques={};
};
struct Clique{
    vector<Row> v;
    vector<vector<int>> edges;
    Stats s;
    // C is the pivot. Its inverse L gives the row factor e L from
    // the reciprocal row e. Test e L d = j for d = (1,p,q,z).
    void vertices(int idx){
        auto &p=pivots[idx]; int a=p.a,b=p.b,c=p.c,d=mod(a+c-b);
        Matrix L=p.inv;
        int diag=op[3];
        for(int i=0;i<4;i++)diag=add(diag,L[i][i]);
        int h[3][3][H]={},left[3][H],right[3][H];
        for(int i=0;i<3;i++)for(int t=0;t<m;t++){
            left[i][t]=mul(L[i][3],recip[phase[t]]);
            right[i][t]=mul(L[3][i],phase[t]);
            for(int j=i+1;j<3;j++)
                h[i][j][t]=add(mul(L[i][j],phase[t]),mul(L[j][i],recip[phase[t]]));
        }
        for(int i=0;i<m;i++){
            int u=add(left[0][0],left[1][i]),v0=add(right[0][0],right[1][i]);
            int t=add(diag,h[0][1][i]);
            for(int j=0;j<m;j++)if(classes[code(a,i,j)]>=idx){
                int A=add(u,left[2][j]),B=add(v0,right[2][j]);
                int C=add(t,add(h[0][2][j],h[1][2][j>=i?j-i:j-i+m]));
                // A z^2 + C z + B = 0. 4=1, 1/2=-1.
                auto append=[&](int z){
                    int k=ln[z]; if(k<0)return;
                    assert(!add(mul(z,add(mul(A,z),C)),B));s.total++;
                    if(classes[code(b,i,k)]<idx||classes[code(c,j,k)]<idx||
                       classes[code(d,mod(a+j-i),mod(b+k-i))]<idx)return;
                    v.push_back({0,i,j,k});
                };
                if(!A){
                    if(C)append(mul(op[B],recip[C]));
                    else if(!B){s.free++;for(int k=0;k<m;k++)append(phase[k]);}
                }else{
                    int r=rt[add(mul(C,C),op[mul(A,B)])];if(r<0)continue;
                    append(mul(add(C,r),recip[A]));
                    if(r)append(mul(add(C,op[r]),recip[A]));
                }
            }
        }
        s.n=ll(v.size());
    }
    string out;
    void run(int idx){
        vertices(idx);int n=int(v.size());
        s.pairs=ll(n)*(n-1)/2;
        assert(n<10000);
        const Matrix& L=pivots[idx].inv;
        vector<Row> a(n),b(n);
        for(int x=0;x<n;x++){
            for(int j=0;j<4;j++)for(int k=0;k<4;k++){
                a[x][j]=add(a[x][j],mul(recip[phase[v[x][k]]],L[k][j]));
                b[x][j]=add(b[x][j],mul(L[j][k],phase[v[x][k]]));
            }
        }
        edges.resize(n);
        for(int x=0;x<n;x++){
            int f[4][H],g[4][H];
            for(int j=0;j<4;j++)for(int k=0;k<m;k++){
                f[j][k]=mul(a[x][j],phase[k]);
                g[j][k]=mul(b[x][j],recip[phase[k]]);
            }
            auto dot=[](int w[4][H],const Row& y){
                return add(add(w[0][0],w[1][y[1]]),add(w[2][y[2]],w[3][y[3]]));
            };
            assert(dot(f,v[x])==3 && dot(g,v[x])==3);
            for(int y=x+1;y<n;y++){
                int z=dot(f,v[y]);if(ln[z]<0)continue;
                if(dot(g,v[y])!=recip[z])continue;
                edges[x].push_back(y);
                s.edges++;
            }
        }
        s.cliques[1]=n;s.cliques[2]=s.edges;
        // Retain a graph triangle only if its pivot minimizes the orbit
        // index among all nonsingular quartets with a non-base face.
        for(int x=0;x<n;x++) for(int y:edges[x]) for(int z:edges[y]){
            if(!binary_search(edges[x].begin(),edges[x].end(),z))continue;
            s.cliques[3]++;
            const Pivot& P=pivots[idx];
            int N[7][7]={};
            N[1][2]=P.a;N[1][3]=P.b;N[2][3]=P.c;
            int id[]={x,y,z};
            for(int i=0;i<3;i++){
                for(int r=0;r<4;r++) N[r][4+i]=v[id[i]][r];
                for(int j=i+1;j<3;j++){
                    int z0=0;
                    for(int r=0;r<4;r++)z0=add(z0,mul(a[id[i]][r],phase[v[id[j]][r]]));
                    int e=ln[z0];assert(e>=0);N[4+i][4+j]=e;
                }
            }
            for(int i=0;i<7;i++)for(int j=0;j<i;j++)N[i][j]=-N[j][i];
            bool ok=true;
            for(int r=0;r<4&&ok;r++)for(int t=r+1;t<5&&ok;t++)
            for(int u=t+1;u<6&&ok;u++)for(int w=u+1;w<7&&ok;w++){
                auto tri=[&](int i,int j){return mod(N[r][i]+N[i][j]+N[j][r]);};
                int orbit=classes[code(tri(t,u),tri(t,w),tri(u,w))];
                if(orbit<idx)ok=false;
            }
            if(!ok)continue;
            s.cliques[4]++;
            out+="matrix "+to_string(idx);
            for(int i=1;i<7;i++)for(int j=i+1;j<7;j++)out+=" "+to_string(N[i][j]);
            out+="\n";
        }
    }
};
int main(int argc,char** argv){
    assert(argc>=2);m=atoi(argv[1]);assert(m==160||m==164);
    setup();
    cout<<"alphabet "<<m<<" generator "<<phase[1]<<'\n';
    orbits();
    int start=argc>2?atoi(argv[2]):0;
    int stop=argc>3?atoi(argv[3]):int(pivots.size());
    assert(0<=start&&start<=stop&&stop<=int(pivots.size()));
    Stats totals;
    ll covered=0,maximum=0;
    for(int first=start;first<stop;first+=128){
        int last=min(stop,first+128);
        vector<Stats> results(last-first);
        vector<string> rows(last-first);
        #pragma omp parallel for schedule(dynamic,1) num_threads(4)
        for(int i=first;i<last;i++){
            Clique graph;graph.run(i);results[i-first]=graph.s;rows[i-first]=graph.out;
        }
        for(int i=first;i<last;i++){
            auto &s=results[i-first];covered+=pivots[i].size;
            maximum=max(maximum,s.n);
            totals.total+=s.total;totals.n+=s.n;totals.pairs+=s.pairs;
            totals.edges+=s.edges;totals.free+=s.free;
            for(int k=1;k<=4;k++)totals.cliques[k]+=s.cliques[k];
            cout<<rows[i-first];
        }
        cout<<"block "<<first<<" "<<last<<" "<<covered<<" "<<totals.n<<" "<<totals.pairs<<" "<<totals.edges<<" "<<totals.cliques[3]<<" "<<totals.cliques[4]<<endl;
    }
    cout<<"sum "<<start<<" "<<stop<<" "<<covered<<" "<<maximum<<" "<<totals.total<<" "<<totals.free<<" "<<totals.pairs;
    for(int k=1;k<=4;k++)cout<<" "<<totals.cliques[k];
    cout<<endl;
}
