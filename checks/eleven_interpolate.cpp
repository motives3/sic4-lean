// Exact resultants over F3 by interpolation on F_(3^10)^*.
// Input for each bivariate form: number of terms, then triples i j c
// representing c*rho^i*Z^j. The first form is paired with all others.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <thread>
#include <vector>
using namespace std;

constexpr int n=59048,half=n/2,zero=n;
using word=uint16_t;
using poly=vector<word>;
void check(bool c){if(!c)throw runtime_error("invalid interpolation");}
int mod(int64_t a){a%=n;return int(a<0?a+n:a);}
int reduce1(int a){return a>=n?a-n:a;}
array<word,2*n> add_log{};

void init_field(){
    // x^10=1-x+x^4+x^5+x^6. Check a single orbit of all nonzero vectors.
    vector<int> lg(n+1,-1), exp(n);
    const int c[10]={1,2,0,0,1,1,1,0,0,0};
    array<int,10> a{};a[0]=1;
    auto encode=[&](){int u=0;for(int j=9;j>=0;--j)u=u*3+a[j];return u;};
    for(int k=0;k<n;++k){
        int u=encode(); check(u && lg[u]<0);
        lg[u]=k;exp[k]=u;
        int b=a[9];
        for(int j=9;j>=0;--j)a[j]=((j?a[j-1]:0)+b*c[j])%3;
    }
    check(encode()==1 && exp[half]==2);
    for(int i=0;i<n;++i){
        int s=exp[i]; s+=s%3==2?-2:1;
        add_log[i]=add_log[i+n]=word(s?lg[s]:zero);
    }
}
inline word plus_f(word a,word b){
    if(a==zero)return b;
    if(b==zero)return a;
    int g=add_log[n+int(a)-int(b)];
    return g==zero?zero:word(reduce1(g+b));
}
inline word mul_x(word x,int exp){return x==zero?zero:word(reduce1(x+exp));}
int deg(const poly& f){
    int d=int(f.size())-1;while(d>=0&&f[d]==zero)--d;return d;
}
// Specialization uses the formal Sylvester degrees. If both leading
// coefficients vanish, both homogenized forms vanish at infinity.
word resultant(poly a,poly b){
    int m=int(a.size())-1,k=int(b.size())-1,i=deg(a),j=deg(b);
    if(i<0||j<0||(i<m&&j<k))return zero;
    int64_t u=0;
    if(i<m)u+=int64_t(m-i)*(b[j]+(k%2?half:0));
    if(j<k)u+=int64_t(k-j)*a[i];
    m=i;k=j;
    // Res(a,b)=(-1)^(m*k) lead(b)^(m-deg(rem)) Res(b,rem).
    while(k>0){
        if((m&k&1)!=0)u+=half;
        int lead=b[k],invneg=mod(half-lead);
        int h=m;
        while(h>=k){
            int d0=reduce1(a[h]+invneg);
            for(int t=0;t<k;++t){
                auto& q=a[h-k+t];
                q=plus_f(q,mul_x(b[t],d0));
            }
            do{--h;}while(h>=0&&a[h]==zero);
        }
        if(h<0)return zero;
        u+=int64_t(m-h)*lead;
        a.swap(b);m=k;k=h;
    }
    return word(mod(u+int64_t(m)*b[0]));
}
struct Form{
    int dr=0,dz=0;
    vector<array<int,3>> terms;
    void read(){
        int t;check(bool(cin>>t)&&t>0&&t<300000);
        terms.resize(t);
        for(auto& q:terms){
            int a,b,c;check(bool(cin>>a>>b>>c));
            check(0<=a&&a<500&&0<=b&&b<500&&(c==1||c==2));
            dr=max(dr,a);dz=max(dz,b);q={a,b,c==1?0:half};
        }
        check(dz>0);
    }
    poly eval(int x) const{
        poly a(dz+1,zero);
        for(const auto& t:terms)a[t[1]]=plus_f(a[t[1]],word((x*t[0]+t[2])%n));
        return a;
    }
};
poly invert(const poly& y){
    // Split the sample index modulo a factor of the group order.
    int d=int(y.size());
    if(d==1)return y;
    int p=2;while(d%p)++p;
    const int m=d/p;
    vector<poly> part(p);
    for(int i=0;i<p;++i){
        poly row(m);
        for(int j=0;j<m;++j)row[j]=y[p*j+i];
        part[i]=invert(row);
    }
    poly f(d,zero);
    for(int j=0;j<d;++j){
        int step=mod(-j*(n/d)),shift=0;
        for(int i=0;i<p;++i){
            f[j]=plus_f(f[j],mul_x(part[i][j%m],shift));
            shift=reduce1(shift+step);
        }
    }
    return f;
}
int main(){
    init_field();
    int count;check(bool(cin>>count)&&count>=2&&count<=12);
    vector<Form> forms(count);
    for(auto& f:forms)f.read();
    vector<poly> samples(count,poly(n,zero));
    for(int j=1;j<count;++j)check(forms[0].dr*forms[j].dz+forms[j].dr*forms[0].dz<n);
    atomic<int> next(0);
    vector<thread> threads;
    for(int w=0;w<4;++w)threads.emplace_back([&]{
        while(true){
            int offset=next.fetch_add(32);if(offset>=n)break;
            for(int t=offset;t<min(offset+32,n);++t){
                auto a=forms[0].eval(t);
                for(int j=1;j<count;++j)samples[j][t]=resultant(a,forms[j].eval(t));
            }
        }
    });
    for(auto& th:threads)th.join();
    // n = -1 modulo three. Divide the unnormalized transform by n.
    for(int j=1;j<count;++j){
        auto f=invert(samples[j]);
        check(deg(f)<=forms[0].dr*forms[j].dz+forms[j].dr*forms[0].dz);
        for(auto c:f){
            check(c==zero||c==0||c==half);
            cout<<(c==zero?'0':(c==0?'2':'1'));
        }
        cout<<'\n';
    }
}
