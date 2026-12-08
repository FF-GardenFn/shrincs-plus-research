/* Root20 fixed-format operations. The only hash here is the terminal public root. */
typedef unsigned long long U;
typedef unsigned W;
typedef unsigned char B;
typedef unsigned __int128 Wide;
#include "parameters.h"
extern const Wide counts[];
static U *const ctr=(U *)0x1350;
#define AT(i) ((U *)0x3000+4*(i))
#define S 2888
#define L 38
#define NW (S/8+2)
#define M ((Wide)67<<121)
static U dv(U a,U n){U q;__asm__("divu %0,%1,%2":"=r"(q):"r"(a),"r"(n));return q;}
/* Divide a 128-bit word by a small integer, no runtime library division. */
static Wide split(Wide a,U n,U *rem){
    U r=0;Wide q=0;
    for(int j=3;j>=0;j--){U v=(r<<32)|(W)(a>>(32*j));U z=dv(v,n);r=v-z*n;q=(q<<32)|z;}
    *rem=r;return q;
}
static Wide combine(U lo,U hi){return ((Wide)hi<<64)|lo;}
static Wide pt(const Wide *row,int k){return k<0?0:row[k]-(k?row[k-1]:0);}
__attribute__((noinline)) U full_decode(unsigned layer,U target){
    const U *p=(const U *)0x1200;U c=p[2]&255,den=carries[layer];Wide u=0;
    for(int j=3;j>=0;j--){U v=(c<<32)|(W)(p[j/2]>>(32*(j%2)));U z=dv(v,den);c=v-z*den;u=(u<<32)|z;}
    if(target!=65536 && c!=target)return 0;
    if(!u || u>limit[layer])return 0;
    U rem;Wide r=split(u-1,489,&rem);
    int n=layer<2?20:22,w=layer<2?65:43,s=sums[layer],stride=layer<2?522:401;
    const Wide *block=counts+(layer<2?0:20880)+2*(n-1)*stride;
    int allow=1;unsigned special=0;
    B *ds=(B *)0x1300;
    for(int m=n-1;m>0;m--,block-=2*stride){
        const Wide *row=block+(allow?stride:0);int lo=s>w-3?s-w+3:0,d;
        Wide top=row[s],ordinary=top-(lo?row[lo-1]:0);
        if(r<ordinary){
            Wide z=top-1-r;int low=lo,hi=s;
            while(low<hi){int mid=low+(hi-low)/2;if(row[mid]<=z)low=mid+1;else hi=mid;}
            d=s-low;r-=top-row[low];
        }else{
            r-=ordinary;Wide k=allow?pt(block,s-w+2):0;
            if(r<k){d=w-2;allow=0;special=(unsigned)(n-1-m);}
            else{d=w-1;r-=k;if(s<d||r>=pt(row,s-d))return 0;}
        }
        ds[n-1-m]=(B)d;s-=d;
    }
    if(r || s<0 || s>=w || (!allow && s==w-2))return 0;
    ds[n-1]=(B)s;if(s==w-2)special=(unsigned)(n-1);
    return 1|((U)special<<1)|(c<<6);
}
static unsigned slot(unsigned i){return i==144?0:i==153?1:i==162?2:i==172?3:4;}
static unsigned width(unsigned i){return i<12?121:i==12?94:i<141?122:slot(i)<4?99:i==180?95:121;}
#if PACK
__attribute__((noinline)) U target_carry(U layer,U lo,U hi){U r;split(combine(lo,hi),carries[layer],&r);return r;}
static U muladd(W *a,U m,U y){for(int j=0;j<L;j++){U t=(U)a[j]*m+y;a[j]=(W)t;y=t>>32;}return y;}
static void raw_write(U *a,unsigned b,unsigned n,U lo,U hi){
    U *p=a+(b>>6);unsigned s=b&63;hi&=(1ULL<<(n-64))-1;p[0]|=lo<<s;
    if(s){p[1]|=(lo>>(64-s))|(hi<<s);p[2]|=hi>>(64-s);}else p[1]|=hi;
}
__attribute__((noinline)) U full_wire(void){
    U raw[NW];W a[L];W high[181];
    for(unsigned j=0;j<NW;j++)((volatile U *)raw)[j]=0;
    for(unsigned j=0;j<L;j++)((volatile W *)a)[j]=0;
    unsigned b=1216;
    for(unsigned i=0;i<181;i++){
        unsigned n=width(i),k=slot(i);U *p=AT(i),lo=p[0],hi=p[1],e=p[2];
        if(k<4||i==180){
            Wide x=combine(lo,hi);if(e||x>=M)return 1;
            U unused;Wide z=split(x,k<4?carries[k]:1310720,&unused);lo=(U)z;hi=(U)(z>>64);e=0;
        }
        if(e>1)return 1;
        U h=(hi>>(n-64))|(e<<(128-n));if(h>=radhi[i])return 1;high[i]=(W)h;
        raw_write(raw,b,n,lo,hi);b+=n;
    }
    for(int j=176;j>=0;j-=4){
        U v=0,m=1;
        for(int t=3;t>=0;t--){unsigned ix=j+t,i=ix+(ix>=12);U r=radhi[i];v=v*r+high[i];m*=r;}
        if(muladd(a,m,v))return 1;
    }
    for(int j=3;j>=0;j--){U r=radctr[j],v=ctr[1+j];if(v>=r||muladd(a,r,v))return 1;}
    for(unsigned j=0;j<L;j++)raw[j/2]|=(U)a[j]<<((j&1)*32);
    for(unsigned j=0;j<S/8;j++)((U *)80)[j]=raw[j];
    return b!=8*S;
}
#else
static U peel(W *a,U n){U r=0;for(int j=L-1;j>=0;j--){U v=(r<<32)|a[j],q=dv(v,n);a[j]=(W)q;r=v-q*n;}return r;}
static void raw_read(const U *a,unsigned b,unsigned n,U *lo,U *hi){
    const U *p=a+(b>>6);unsigned s=b&63;U x=p[0]>>s,y=p[1]>>s;
    if(s){x|=p[1]<<(64-s);y|=p[2]<<(64-s);}*lo=x;*hi=y&((1ULL<<(n-64))-1);
}
__attribute__((noinline)) U full_wire(void){
    U raw[NW];W a[L],high[181];const U *src=(const U *)80;
    for(unsigned j=0;j<S/8;j++)raw[j]=src[j];raw[S/8]=raw[S/8+1]=0;
    for(unsigned j=0;j<L;j++)a[j]=(W)(raw[j/2]>>((j&1)*32));
    for(unsigned j=0;j<4;j++)ctr[j+1]=peel(a,radctr[j]);
    high[12]=0;
    for(unsigned j=0;j<180;j+=4){
        U m=1;for(unsigned t=0;t<4;t++){unsigned ix=j+t;m*=radhi[ix+(ix>=12)];}
        U v=peel(a,m);
        for(unsigned t=0;t<4;t++){unsigned ix=j+t,i=ix+(ix>=12);U r=radhi[i],q=dv(v,r);high[i]=(W)(v-q*r);v=q;}
    }
    for(unsigned j=0;j<L;j++)if(a[j])return 1;
    unsigned b=1216;
    for(unsigned i=0;i<181;i++){
        unsigned n=width(i),k=slot(i);U lo,hi,h=high[i];raw_read(raw,b,n,&lo,&hi);b+=n;
        U *p=AT(i);
        if(k<4||i==180){
            unsigned ix=k<4?k:4;Wide z=combine(lo,hi)|(Wide)h<<n;
            if(z>=qsize[ix])return 1;
            Wide v=z*(k<4?carries[k]:1310720);p[0]=(U)v;p[1]=(U)(v>>64);p[2]=0;
        }else{p[0]=lo;p[1]=hi|(h<<(n-64));p[2]=h>>(128-n);}
    }
    return b!=8*S;
}
__attribute__((noinline)) U splice_carry(unsigned l,U c){
    U *p=AT(sib[l]);Wide x=combine(p[0],p[1])+c;
    if(x>=M)return 1;p[0]=(U)x;p[1]=(U)(x>>64);return 0;
}
static void last_hash(void){
    register U t0 __asm__("t0")=0,a0 __asm__("a0")=0x1000,a1 __asm__("a1")=64,a2 __asm__("a2")=0x1200;
    __asm__ volatile("ecall":"+r"(t0),"+r"(a0),"+r"(a1),"+r"(a2)::"memory");
}
__attribute__((noinline)) U full_root(void){
    const volatile U *out=(const volatile U *)0x1200,*pk=(const volatile U *)32;
    unsigned side=1-(unsigned)(*(volatile U *)0x1240>>63);U *p=(U *)0x1010+side*2;
    for(unsigned j=0;j<20;j++){
        if(out[0]==pk[0]&&out[1]==pk[1])return 0;
        Wide v=combine(p[0],p[1])+65536;
        if(j==19||v>=M)break;p[0]=(U)v;p[1]=(U)(v>>64);last_hash();
    }
    return 1;
}
#endif
