// Suffix-match transfer for a u-ary shift, memory 1, 2 or 3.
// Input: local tables followed by cases (see k2_run.py). All sums are nonnegative.
#include <algorithm>
#include <array>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
const int Q=94, NN=Q+1;
using Vec=vector<double>;
using Tri=vector<Vec>;
struct Shape {
 int D,g,K,H; int needsforeign;
 vector<array<double,2>> table;
 double law(int v,int o,int h,int up) const {
   if(g && !v) return 0;
   if(needsforeign!=1) h=0;
   if(needsforeign==2)o=0;
   if(v+o>K || h>H) return up;
   return table[((v+o)*(v+o+1)/2+v)*(H+1)+h][up];
 }
};
map<int,Tri> binoms;
const Tri& bin(int D) {
 if(binoms.count(D))return binoms.at(D);
 Tri p(NN); double a=1./D,b=1.-a;
 p[0]={1.}; for(int i=1;i<=Q;i++) {
   p[i].assign(i+1,0); for(int j=0;j<i;j++){p[i][j]+=b*p[i-1][j];p[i][j+1]+=a*p[i-1][j];}
 }return binoms[D]=std::move(p);
}
struct Kernel {vector<Tri> a; Vec term;};
using Key=array<int,3>;
map<Key,Kernel> cacheK;
vector<Shape> shapes;
const Kernel& kern(int id,int up,int q) {
 Key key={id,up,q};if(cacheK.count(key))return cacheK.at(key);
 auto& s=shapes[id]; auto& p=bin(s.D);
 Kernel k;k.a.resize(q+1);k.term.resize(q+1);
 for(int y=0;y<=q;y++){
  k.a[y].resize(y+1);
  for(int z=0;z<=y;z++){
   Vec vj(y+1);
   for(int v=0;v<=z;v++)for(int w=0;w<=y-z;w++)
     vj[v+w]+=p[z][v]*p[y-z][w]*s.law(v,z-v,y-z-w,up);
   k.a[y][z]=std::move(vj);
  }
  for(int v=0;v<=y;v++)k.term[y]+=p[y][v]*s.law(v,y-v,0,up);
 }
 return cacheK[key]=std::move(k);
}
int tix(int y,int z){return y*(y+1)/2+z;}
int cix(int x,int y,int z){return x*(x+1)*(x+2)/6+tix(y,z);}
int idx(int mem,int x,int y,int z){
 return mem==3?cix(x,y,z):mem==2?tix(y,z):z;
}
double run(int D,int mem,int rootbits,const vector<int>& ss,const vector<int>& ins,int q,int up,int qm) {
 int d=0;while((1<<d)<D)d++;
 const int Z=idx(mem,q,q,q)+1;
 Vec old(Z),nw(Z),h(Z);
 const auto &end=kern(ss.back(),up,qm);
 for(int x=(mem==3?0:q);x<=q;x++)for(int y=(mem>=2?0:x);y<=x;y++)
  for(int z=0;z<=y;z++)old[idx(mem,x,y,z)]=end.term[z];
 for(int r=(int)ss.size()-2;r>=0;r--){
  const auto &K=kern(ss[r],up,qm); const auto& p=bin(shapes[ss[r]].D);
  for(int x=(mem==3?0:q);x<=q;x++){
   if(mem==3 && ins[r]==2){
    for(int j2=0;j2<=x;j2++)for(int j=0;j<=j2;j++){
     double t=0;
     for(int i=0;i<=q-x;i++) t+=p[q-x][i]*old[cix(i+j2,j2,j)];
     h[tix(j2,j)]=t;
    }
   }
   for(int y=(mem>=2?0:x);y<=x;y++){
    double b[NN];
    for(int j=0;j<=y;j++){
     if(ins[r]==0) {b[j]=old[idx(mem,x,y,j)];continue;}
     double t=0;
     for(int i=0;i<=x-y;i++)t+=p[x-y][i]*(mem==3?(ins[r]==2?h[tix(j+i,j)]:old[cix(x,j+i,j)]):old[tix(j+i,j)]);
     b[j]=t;
    }
    for(int z=0;z<=y;z++){
     double t=0;for(int j=0;j<=y;j++)t+=K.a[y][z][j]*b[j];
     nw[idx(mem,x,y,z)]=t;
    }
   }
  }
  old.swap(nw);
 }
 int ds[3];for(int i=0;i<mem;i++)ds[i]=1<<max(0,min(d,abs(rootbits)-i*d));
 if(rootbits<0)reverse(ds,ds+mem);
 double ret=0;
 if(mem==3)for(int x=0;x<=q;x++)for(int y=0;y<=x;y++)for(int z=0;z<=y;z++)
   ret+=bin(ds[0])[q][x]*bin(ds[1])[x][y]*bin(ds[2])[y][z]*old[cix(x,y,z)];
 if(mem==2)for(int y=0;y<=q;y++)for(int z=0;z<=y;z++)
   ret+=bin(ds[0])[q][y]*bin(ds[1])[y][z]*old[tix(y,z)];
 if(mem==1)for(int z=0;z<=q;z++)ret+=bin(ds[0])[q][z]*old[z];
 return ret;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);cout<<setprecision(17);
 int ns;cin>>ns;shapes.resize(ns);
 for(auto& s:shapes){
  int needs;cin>>s.D>>s.g>>s.K>>s.H>>needs;s.needsforeign=needs;
  s.table.resize((s.K+1)*(s.K+2)/2*(s.H+1));
  for(auto& a:s.table)cin>>a[0]>>a[1];
 }
 int D,m,rb,n,up,q0,q1;
 while(cin>>D>>m>>rb>>n>>up>>q0>>q1){
  if(q1>Q||m<1||m>3||n<1)return 2;
  vector<int> ids(n);for(int& i:ids) cin>>i;
  vector<int> ins(n-1);for(int& i:ins)cin>>i;
  for(int q=q0;q<=q1;q++) cout<<run(D,m,rb,ids,ins,q,up,q1)<<' ';
  cout<<'\n';
 }
}
