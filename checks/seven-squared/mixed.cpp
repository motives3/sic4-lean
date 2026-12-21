// Additional test for simultaneous membership of all directed
// triangle products in the union of mu_160 and mu_164.
// In a mixed quartet choose 012,123 red and 013,023 blue.
#include "field.hpp"

// Colour bit 1 means membership in mu_160. Bit 2 means mu_164.
int colour(int x){return x%41?(x%40?0:2):(x%40?1:3);}
int per(int x){return (x%6560+6560)%6560;}
using item=array<int,3>;
struct Mixed{
    int a,b,c;
    Matrix inv;
    // Preserve the pair of red faces and the pair of blue faces.
    bool canonical(){
        Matrix e={};
        e[1][2]=a;e[1][3]=b;e[2][3]=c;
        for(int i=1;i<4;i++)for(int j=0;j<i;j++)e[i][j]=-e[j][i];
        for(int i:{0,3})for(int j:{1,2}){
            int k=3-j,h=3-i;
            auto tri=[&](int u,int v){return e[i][u]+e[u][v]+e[v][i];};
            for(int t=0,f=1;t<8;t++,f*=3)for(int s:{1,-1}){
                auto image=[&](int z){return per(s*f*z+(t%2?3280:0));};
                item x={image(tri(j,k)),image(tri(j,h)),image(tri(k,h))};
                assert(colour(x[0])==1&&colour(x[1])==2&&colour(x[2])==2&&
                       colour(x[1]-x[2])==3);
                if(x<item{a,b,c})return false;
            }
        }
        return true;
    }
};
vector<int> choices;
int seen[6561];
vector<Mixed> all;
void generate(){
    for(int t=0;t<6560;t++)if(colour(t)){
        choices.push_back(t);seen[pw[t]]=1;
    }
    assert(choices.size()==320);
    int raw=0;
    for(int a:choices)if(colour(a)==1)for(int b:choices)if(colour(b)==2)
    for(int t=0;t<4;t++){
        int c=per(b+1640*t);
        Matrix C={{{3,1,1,1},{1,3,pw[a],pw[b]},{1,recip[pw[a]],3,pw[c]},
                   {1,recip[pw[b]],recip[pw[c]],3}}},D;
        raw++; assert(inverse(C,D));
        Mixed p={a,b,c,D};if(p.canonical())all.push_back(p);
    }
    cout<<"raw "<<raw<<" canonical "<<all.size()<<endl;
}
struct Step{
    int n=0,free=0,edges=0,tris=0,kept=0;
    ll pairs=0;
    string out;
    void run(int idx){
        Mixed p=all[idx];auto& L=p.inv;
        int a=p.a,b=p.b,c=p.c;
        int diag=op[3];
        for(int j=0;j<4;j++)diag=add(diag,L[j][j]);
        auto h=[&](int i,int j,int e){
            int f=pw[per(e)];
            return add(mul(L[i][j],f),mul(L[j][i],recip[f]));
        };
        vector<Row> v;
        for(int i:choices){
            int left=add(L[0][3],mul(L[1][3],recip[pw[i]]));
            int right=add(L[3][0],mul(L[3][1],pw[i]));
            int t=add(diag,h(0,1,i));
            for(int j:choices)if(colour(a+j-i)){
                int A=add(left,mul(L[2][3],recip[pw[j]])),B=add(right,mul(L[3][2],pw[j]));
                int C=add(t,add(h(0,2,j),h(1,2,j-i)));
                auto append=[&](int z){
                    if(!seen[z])return;
                    int k=lg[z];assert(!add(mul(z,add(mul(A,z),C)),B));
                    if(colour(b+k-i)&&colour(c+k-j))v.push_back({0,i,j,k});
                };
                if(!A){
                    if(C)append(mul(op[B],recip[C]));
                    else if(!B){free++;for(int k:choices)append(pw[k]);}
                }else{
                    int r=rt[add(mul(C,C),op[mul(A,B)])];if(r<0)continue;
                    append(mul(add(C,r),recip[A]));
                    if(r)append(mul(add(C,op[r]),recip[A]));
                }
            }
        }
        n=int(v.size());pairs=ll(n)*(n-1)/2;
        vector<Row> f(n);
        vector<vector<int>> edge(n);
        for(int x=0;x<n;x++)for(int r=0;r<4;r++)for(int s=0;s<4;s++)
            f[x][r]=add(f[x][r],mul(recip[pw[v[x][s]]],L[s][r]));
        auto dot=[&](int x,int y){
            int z=0;for(int r=0;r<4;r++)z=add(z,mul(f[x][r],pw[v[y][r]]));return z;
        };
        auto agree=[&](int x,int y){
            int z=dot(x,y);if(!seen[z]||dot(y,x)!=recip[z])return false;
            for(int r=1;r<4;r++)if(!colour(v[x][r]+lg[z]-v[y][r]))return false;
            return true;
        };
        for(int x=0;x<n;x++){
            assert(dot(x,x)==3);
            for(int y=x+1;y<n;y++)if(agree(x,y)){edge[x].push_back(y);edges++;}
        }
        for(int x=0;x<n;x++)for(int y:edge[x])for(int z:edge[y]){
            if(!binary_search(edge[x].begin(),edge[x].end(),z))continue;
            tris++;
            if(!colour(lg[dot(x,y)]+lg[dot(y,z)]-lg[dot(x,z)]))continue;
            kept++;
            int N[7][7]={};
            N[1][2]=a;N[1][3]=b;N[2][3]=c;
            int id[]={x,y,z};
            for(int i=0;i<3;i++){
                for(int r=0;r<4;r++)N[r][4+i]=v[id[i]][r];
                for(int j=i+1;j<3;j++)N[4+i][4+j]=lg[dot(id[i],id[j])];
            }
            out+="matrix "+to_string(idx);
            for(int i=1;i<7;i++)for(int j=i+1;j<7;j++)out+=" "+to_string(N[i][j]);
            out+="\n";
        }
    }
};
int main(){
    m=0;setup();
    cout<<"mixed\n";
    generate();Step total;
    ll npairs=0;
    for(int first=0;first<int(all.size());first+=128){
        int last=min(int(all.size()),first+128);
        vector<Step> work(last-first);
        #pragma omp parallel for schedule(dynamic,1) num_threads(4)
        for(int idx=first;idx<last;idx++)work[idx-first].run(idx);
        for(auto& s:work){
            total.n+=s.n;total.free+=s.free;npairs+=s.pairs;
            total.edges+=s.edges;total.tris+=s.tris;total.kept+=s.kept;
            cout<<s.out;
        }
        cout<<"block "<<first<<" "<<last<<" "<<total.n<<" "<<total.free<<" "<<npairs
            <<" "<<total.edges<<" "<<total.tris<<" "<<total.kept<<endl;
    }
}
