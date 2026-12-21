// F_6561 in the base-three coordinates of the seven-label test.
// j^2 = -1, theta^2 = 2+j, eta^2 = theta. Codes 3, 9, 81.
#pragma once
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using ll=long long;
using Row=array<int,4>;
using Matrix=array<Row,4>;
constexpr int BaseSize=81,Z=BaseSize*BaseSize,H=164;
// Codes for F_81 range from zero to BaseSize-1.
int plus2[BaseSize][BaseSize],times2[BaseSize][BaseSize],neg2[BaseSize];
int recip[Z],op[Z],rt[Z],lg[Z],pw[2*Z],ln[Z],phase[H],m;
int mod(int a){return (a%m+m)%m;}
int add(int a,int b){return plus2[a%BaseSize][b%BaseSize]+BaseSize*plus2[a/BaseSize][b/BaseSize];}
int baseMul(int a,int b){
    int u=a%BaseSize,v=a/BaseSize,w=b%BaseSize,t=b/BaseSize;
    return plus2[times2[u][w]][times2[9][times2[v][t]]]
        + BaseSize*plus2[times2[v][w]][times2[u][t]];
}
int mul(int a,int b){return a&&b?pw[lg[a]+lg[b]]:0;}
void setup(){
    for(int a=0;a<BaseSize;a++)for(int b=0;b<BaseSize;b++){
        auto sum=[](int x,int y){return (x+y)%3+3*((x/3+y/3)%3);};
        auto prod=[](int x,int y){
            return (6+(x%3)*(y%3)-(x/3)*(y/3))%3+3*(((x%3)*(y/3)+(y%3)*(x/3))%3);
        };
        // s^2=-1, t^2=2+s, z^2=t
        int i=a%9,j=a/9,k=b%9,l=b/9;
        plus2[a][b]=sum(i,k)+9*sum(j,l);
        neg2[a]=prod(2,i)+9*prod(2,j);
        times2[a][b]=sum(prod(i,k),prod(5,prod(j,l)))+9*sum(prod(j,k),prod(i,l));
    }
    // The first code of period 6560 fixes the exponent convention.
    int g=2;
    for(;g<Z;g++){
        int x=1,n=0;
        do{x=baseMul(x,g);assert(x&&n<Z-1);n++;}while(x!=1);
        if(n==Z-1)break;
    }
    assert(g<Z);
    fill(lg,lg+Z,-1);fill(ln,ln+Z,-1);fill(rt,rt+Z,-1);
    for(int x=1,i=0;i<Z-1;i++,x=baseMul(x,g)){
        assert(lg[x]<0&&x);lg[x]=i;pw[i]=pw[i+Z-1]=x;
    }
    for(int i=0;i<Z;i++){
        op[i]=neg2[i%BaseSize]+BaseSize*neg2[i/BaseSize];assert(!add(i,op[i]));
        recip[i]=i?pw[Z-1-lg[i]]:0;
        if(i)assert(baseMul(recip[i],i)==1);
        rt[baseMul(i,i)]=i;
    }
    assert(m==160||m==164||m==0);
    if(m==0)return;  // A mixed record uses powers of the full generator.
    assert((Z-1)%m==0);
    for(int i=0;i<m;i++){phase[i]=pw[(Z-1)/m*i];ln[phase[i]]=i;}
    assert(phase[m/2]==2&&mul(3,3)==2);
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
            int d=op[a[j][i]];
            for(int k=0;k<4;k++){
                a[j][k]=add(a[j][k],mul(d,a[i][k]));
                b[j][k]=add(b[j][k],mul(d,b[i][k]));
            }
        }
    }
    return true;
}
