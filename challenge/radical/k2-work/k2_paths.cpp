// Exact maxima of all time-inhomogeneous kernels (path length fits uint64).
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
int main() {
 int H,u,n;cin>>H>>u>>n;
 vector<int>a(n*H*u);for(auto &x:a)cin>>x;
 for(int i=0;i<n;i++){
  vector<unsigned long long>v(H*H),w(H*H);for(int h=0;h<H;h++)v[h*H+h]=1;
  for(int j=i;j<n;j++){
   fill(w.begin(),w.end(),0);
   for(int h=0;h<H;h++)for(int x=0;x<H;x++){
    auto cnt=v[h*H+x];if(cnt)for(int e=0;e<u;e++)w[h*H+a[(j*H+x)*u+e]]+=cnt;
   }
   cout<<*max_element(w.begin(),w.end())<<" ";w.swap(v);
  }
  cout<<"\n";
 }
}
