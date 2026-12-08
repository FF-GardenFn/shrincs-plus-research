// Nonmatching owners hit the target child set with probability <=rho/u.
// Grant all sibling blocks of size <=h when h foreign donors hit this set.
#include <algorithm>
#include <vector>
#include <iostream>
#include <iomanip>
using namespace std;
using V=vector<double>;using M=vector<V>;
M bin(double p,int q){M a{{1}};for(int n=1;n<=q;n++){a.emplace_back(n+1,0);for(int j=0;j<n;j++){a[n][j]+=(1-p)*a[n-1][j];a[n][j+1]+=p*a[n-1][j];}}return a;}
int main(){int R,u,H,Q,K;cin>>R>>u>>H>>Q>>K;vector<int> d(R),g(R),h(R);
 vector<vector<M>> laws(R);vector<M> a(R),b(R);auto root=bin(1./H,Q);
 for(int i=0;i<R;i++){cin>>d[i]>>g[i]>>h[i];laws[i].resize(K+1);
  for(int m=0;m<=K;m++){laws[i][m].resize(m+1);
   for(auto& row:laws[i][m]){row.resize(d[i]+2);for(auto& x:row)cin>>x;}}
  a[i]=bin(1./(1<<d[i]),Q);b[i]=bin(h[i]/double(u),Q);}
 cout<<setprecision(17);
 for(int waive=0;waive<2;waive++){for(int q=0;q<=Q;q++){V f(q+1,1),w(q+1);
  for(int i=R-1;i>=0;i--){for(int m=0;m<=q;m++){double prob=0;
   for(int v=0;v<=m;v++){if(g[i]&&!v)continue;double term=0;
    for(int t=0;t<=q-m;t++){int n=t,bits=0;while(n){bits++;n>>=1;}
     int k=g[i]?d[i]+1:max(0,d[i]-bits);
     double l=(waive&&!g[i]&&!g[i+1])||m>K?1.:laws[i][m][v][k];
     term+=b[i][q-m][t]*l*f[v+t];
    }prob+=a[i][m][v]*term;
   }w[m]=min(1.,max(prob,m?w[m-1]:0.));}f.swap(w);}
  double ans=0;for(int m=0;m<=q;m++)ans+=root[q][m]*f[m];cout<<ans<<" ";
 } cout<<"\n";}
}
