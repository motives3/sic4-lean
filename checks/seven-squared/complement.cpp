// Check retained seven-label blocks with the 9-dimensional orthogonal
// complement. Only the field arithmetic is shared with the enumerators.
#include "field.hpp"
#include <sstream>
#include <map>
using Mat=vector<vector<int>>;
Mat zero(int n,int cols){return Mat(n,vector<int>(cols));}
Mat trans(const Mat& a){
    Mat b=zero(int(a[0].size()),int(a.size()));
    for(int i=0;i<int(a.size());i++)for(int j=0;j<int(a[i].size());j++)b[j][i]=a[i][j];
    return b;
}
Mat times(const Mat& a,const Mat& b){
    int d=int(b.size()),n=int(a.size()),cols=int(b[0].size());
    assert(d==int(a[0].size()));
    Mat c=zero(n,cols);
    for(int i=0;i<n;i++)for(int j=0;j<d;j++)for(int k=0;k<cols;k++)
        c[i][k]=add(c[i][k],mul(a[i][j],b[j][k]));
    return c;
}
Mat kernel(Mat a){
    int rows=int(a.size()),n=int(a[0].size()),r=0;
    vector<int> piv(n,-1);
    for(int j=0;j<n&&r<rows;j++){
        int i=r;while(i<rows&&!a[i][j])i++;
        if(i==rows)continue;
        swap(a[r],a[i]);
        int q=recip[a[r][j]];
        for(int t=j;t<n;t++)a[r][t]=mul(q,a[r][t]);
        for(i=0;i<rows;i++)if(i!=r&&a[i][j]){
            q=op[a[i][j]];
            for(int t=j;t<n;t++)a[i][t]=add(a[i][t],mul(q,a[r][t]));
        }
        piv[j]=r++;
    }
    Mat K;
    for(int j=0;j<n;j++)if(piv[j]<0){
        vector<int> v(n);v[j]=1;
        for(int k=0;k<n;k++)if(piv[k]>=0)v[k]=op[a[piv[k]][j]];
        K.push_back(v);
    }
    return K;
}
int diff(int a,int b){return add(a,op[b]);}
Mat mat(const vector<int>& z){
    Mat M=zero(9,9);int t=0;
    for(int i=0;i<9;i++)for(int j=i;j<9;j++)M[i][j]=M[j][i]=z[t++];
    return M;
}
string check(const Mat& T){
    Matrix C,R;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)C[i][j]=T[i][j];
    assert(inverse(C,R));
    Mat U=zero(7,4),V=zero(7,4),E=zero(7,16);
    for(int i=0;i<7;i++)for(int a=0;a<4;a++){
        U[i][a]=T[a][i];
        for(int b=0;b<4;b++)V[i][a]=add(V[i][a],mul(T[i][b],R[b][a]));
    }
    assert(times(V,trans(U))==T);
    for(int i=0;i<7;i++)for(int a=0;a<4;a++)for(int b=0;b<4;b++)
        E[i][4*a+b]=add(a==b?3:0,mul(V[i][a],U[i][b]));
    // W = orthogonal complement of the seven known dyads.
    Mat W=kernel(E);assert(W.size()==9);
    Mat g=zero(9,9);
    for(int i=0;i<9;i++)for(int h=0;h<9;h++)for(int a=0;a<4;a++)for(int b=0;b<4;b++){
        g[i][h]=add(g[i][h],add(mul(W[i][4*a+b],W[h][4*b+a]),mul(W[i][5*a],W[h][5*b])));
    }
    assert(kernel(g).empty());
    // Expand the 36 minors in the 45 entries of a symmetric matrix.
    Mat Phi;
    for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)
    for(int c=0;c<4;c++)for(int d=c+1;d<4;d++){
        vector<int> row;
        auto pair=[&](int i,int h){return diff(mul(W[i][4*a+c],W[h][4*b+d]),
                                               mul(W[i][4*a+d],W[h][4*b+c]));};
        for(int i=0;i<9;i++)for(int h=i;h<9;h++)row.push_back(add(pair(i,h),i==h?0:pair(h,i)));
        Phi.push_back(row);
    }
    Mat M=kernel(Phi);int n=int(M.size());
    assert(n>=9);
    string tag=to_string(45-n)+" ";
    vector<Mat> A;
    for(auto& row:M)A.push_back(times(mat(row),g));
    // At rank 36 the missing dyad squares would span this entire
    // kernel, and all operators Z g would be simultaneously diagonal.
    if(n==9){
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)
            if(times(A[i],A[j])!=times(A[j],A[i]))return tag+"commute";
    }
    auto forms=[&](int i,int j){
        Mat f=zero(8,9);
        for(int h=0;h<9;h++)for(int a=0;a<4;a++)for(int b=0;b<4;b++){
            f[b][h]=add(f[b][h],mul(V[j][a],W[h][4*a+b]));
            f[4+a][h]=add(f[4+a][h],mul(W[h][4*a+b],U[i][b]));
        }
        return f;
    };
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(i!=j){
        // E Z g = E', E=(v_j X, X u_i), E'=(v_i X, X u_j)
        Mat F=forms(i,j),B=forms(j,i),L=zero(72,n+1);
        for(int t=0;t<=n;t++){
            Mat D=t==n?B:times(F,A[t]);
            for(int a=0;a<8;a++)for(int b=0;b<9;b++)
                L[9*a+b][t]=t==n?op[D[a][b]]:D[a][b];
        }
        Mat K=kernel(L); int p=0;while(p<int(K.size())&&K[p][n]==0)p++;
        if(p==int(K.size()))return tag+"linear";
    }
    return tag+"survivor";
}
int main(){
    string line,word;
    assert(getline(cin,line));istringstream first(line);
    first>>word;
    bool mixed=(word=="mixed");
    if(mixed){m=0;setup();}
    else{
        assert(word=="alphabet");int gen;
        assert(first>>m>>word>>gen);
        assert(word=="generator"&&(m==160||m==164));
        setup();assert(phase[1]==gen);
    }
    map<string,int> counts;
    int seen=0;
    while(getline(cin,line)){
        istringstream in(line);in>>word;
        assert(word=="matrix");
        int idx;in>>idx;
        Mat T=zero(7,7);bool odd=false;
        for(int i=0;i<7;i++){
            T[i][i]=3;
            for(int j=i+1;j<7;j++){
                int t=0;if(i)assert(in>>t);
                assert(t>=0&&t<(mixed?6560:m));
                if(j<4&&(mixed?t%40!=0:t%2!=0))odd=true;
                T[i][j]=mixed?pw[t]:phase[t];T[j][i]=recip[T[i][j]];
            }
        }
        assert(odd&&!(in>>word));
        if(mixed){
            bool red=false,blue=false;
            for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){
                int t=lg[mul(mul(T[i][j],T[j][k]),T[k][i])];assert(t>=0);
                assert(t%41==0 || t%40==0);
                if(k<4){if(t%40)red=true;if(t%41)blue=true;}
            }
            assert(red&&blue);
        }
        string outcome=check(T);
        if(outcome.find("survivor")!=string::npos)cout<<line<<'\n';
        counts[outcome]++;seen++;
    }
    for(auto& a:counts)cout<<a.first<<" "<<a.second<<'\n';
    cout<<"seen "<<seen<<endl;
}
