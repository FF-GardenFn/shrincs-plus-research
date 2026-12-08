/* Five raw counters <-> one 110-bit rank. No oracle, embedded data, or heap. */
typedef unsigned long U;
typedef unsigned char B;
#define MASK 4294967295UL
static U mul(U a,U b){U x;__asm__("mul %0, %1, %2":"=r"(x):"r"(a),"r"(b));return x;}
static U divu(U a,U b){U x;__asm__("divu %0, %1, %2":"=r"(x):"r"(a),"r"(b));return x;}
static U remu(U a,U b){U x;__asm__("remu %0, %1, %2":"=r"(x):"r"(a),"r"(b));return x;}
static U radix(U i){U r=94753;if(i==2)r=112646;__asm__ volatile("":"+r"(r));return i==3?87945:r;}
static U width(U i){return i==0?25:i==4?22:23;}
static U min(U a,U b){return a<b?a:b;}
static U cap(U s){return min(1UL<<25,mul(258605,137-s));}
static U get(B *p,U start,U count){U x=0;for(U i=0;i<count;i++){U k=start+i;x|=((U)(p[k>>3]>>(k&7))&1)<<i;}return x;}
static void put(B *p,U start,U count,U x){for(U i=0;i<count;i++){U k=start+i;U m=1UL<<(k&7);p[k>>3]=(p[k>>3]&~m)|((x>>i&1)<<(k&7));}}
void *memset(void *x,int b,U n){volatile B *p=x;for(U i=0;i<n;i++)p[i]=b;return x;}
/* width of the next row is the cumulative width of its admissible suffixes. */
__attribute__((section(".start"))) U entry(B *sig){
    B *p=sig+2913;U ub[53],tb[58],sb[62];ub[0]=tb[0]=sb[0]=0;
    for(U i=0;i<52;i++)ub[i+1]=ub[i]+min(i+1,47);
    for(U i=0;i<57;i++)tb[i+1]=tb[i]+ub[min(i+1,52)];
    for(U i=0;i<61;i++)sb[i+1]=sb[i]+mul(tb[min(i+1,57)],cap(i));
    U f,h[4],m[4],a[4]={0,0,0,0},s,t,u,v,pos=2,top;
#if ENCODE
    if(get(p,118,2))return 1;
    f=get(p,pos,25);pos+=25;
    for(U i=0;i<4;i++){U b=width(i+1),g=get(p,pos,b),r=radix(i);pos+=b;h[i]=divu(g,r);m[i]=remu(g,r);}
    v=h[3];u=h[2]+v;t=h[1]+u;s=h[0]+t;
    if(s>=61||t>=57||u>=52||v>=47||f>=cap(s))return 1;
    top=sb[s]+mul(tb[t]+ub[u]+v,cap(s))+f;a[0]=top&MASK;a[1]=top>>32;
    for(U i=4;i>0;){--i;U carry=m[i],r=radix(i);
        for(U k=0;k<4;k++){U z=mul(a[k],r)+carry;a[k]=z&MASK;carry=z>>32;}if(carry)return 1;}
    if(a[3]>=(1UL<<14))return 1;
    for(U i=0;i<4;i++)put(p,2+32*i,i==3?14:32,a[i]);
    p[14]=0;
#else
    for(U i=0;i<4;i++)a[i]=get(p,2+32*i,i==3?14:32);
    for(U i=0;i<4;i++){U rem=0,r=radix(i);
        for(U k=4;k>0;){--k;U z=(rem<<32)|a[k];a[k]=divu(z,r);rem=remu(z,r);}m[i]=rem;}
    if(a[2]||a[3])return 1;top=a[0]|(a[1]<<32);
    if(top>=sb[61])return 1;
    for(s=0;sb[s+1]<=top;s++){}
    U delta=top-sb[s],o=divu(delta,cap(s));f=remu(delta,cap(s));
    for(t=0;tb[t+1]<=o;t++){}o-=tb[t];
    for(u=0;ub[u+1]<=o;u++){}v=o-ub[u];
    h[0]=s-t;h[1]=t-u;h[2]=u-v;h[3]=v;
    put(p,pos,25,f);pos+=25;
    for(U i=0;i<4;i++){U b=width(i+1);put(p,pos,b,mul(h[i],radix(i))+m[i]);pos+=b;}
    put(p,118,2,0);
#endif
    return 0;
}
