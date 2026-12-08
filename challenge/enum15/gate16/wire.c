/* Combined #356 message-gate and Enum15 WOTS codec; little-endian RV64IM. */
#include "../unrank.c"
typedef unsigned W;
static U *const ctr=(U *)0x1350;
static U *const nodes=(U *)0x3000;
#define AT(i) (nodes+4*(i))
#define S 2889
#define LIMBS 37
#define WORDS 364
#define MASK64 (~0ULL)

__attribute__((noinline)) U full_decode(unsigned l,U target) {
    B tmp[28];
    if(!digits(l,(const U *)0x1200,target,tmp))return 0;
    unsigned n=l<2?20:22,special=l<2?63:41;
    B *v=(B *)0x1300;
    unsigned at=0;
    for(unsigned k=0;k<n;k++){v[k]=tmp[3+k];if(v[k]==special)at=k;}
    return 1ULL|((U)at<<1)|((U)((unsigned)tmp[1]+256U*tmp[2])<<6);
}
static unsigned carried(unsigned i){return i==144||i==153||i==162||i==172;}
static unsigned width(unsigned i){return i<12?121:i==12?94:i<141?122:carried(i)?106:i==180?105:121;}
static U basehi(unsigned i){return i<12||i>=141?57:58;}
static U radix(unsigned l){return l<2?557441:1101883;}
static U divu(U p,U n){U q;__asm__("divu %0,%1,%2":"=r"(q):"r"(p),"r"(n));return q;}

#if PACK
static U muladd(W *a,U n,U y){
    for(unsigned j=0;j<LIMBS;j++){U t=(U)a[j]*n+y;a[j]=(W)t;y=t>>32;}
    return y;
}
static void write_raw(U *a,unsigned bit,unsigned w,U x,U y){
    U *p=a+(bit>>6);unsigned s=bit&63;
    y&=(1ULL<<(w-64))-1;
    p[0]|=x<<s;
    if(s){p[1]|=(x>>(64-s))|(y<<s);p[2]|=y>>(64-s);}
    else p[1]|=y;
}
__attribute__((noinline)) U full_wire(void){
    U raw[WORDS];W a[LIMBS];
    for(unsigned j=0;j<WORDS;j++)((volatile U *)raw)[j]=0;
    for(unsigned j=0;j<LIMBS;j++)((volatile W *)a)[j]=0;
    for(int j=176;j>=0;j-=4){
        U r=j<12?141:67,y=0;
        for(int k=3;k>=0;k--){
            unsigned t=(unsigned)(j+k),i=t+(t>=12);
            U *p=AT(i),s=basehi(i),z=(p[1]>>s)|(p[2]<<(64-s));
            if(p[2]>1 || z>=r)return 1;
            y=y*r+z;
        }
        if(muladd(a,j<12?395254161:20151121,y))return 1;
    }
    U parity=0;
    for(int j=3;j>=0;j--){
        U b=radix(j),v=ctr[1+j];
        if(j<2){parity|=(v&1)<<j;v>>=1;}
        if(v>=b || muladd(a,b,v))return 1;
    }
    for(unsigned j=0;j<LIMBS;j++)raw[j/2]|=(U)a[j]<<((j&1)*32);
    unsigned bit=1184;
    for(unsigned i=0;i<181;i++){
        unsigned w=width(i); U x=AT(i)[0], y=AT(i)[1];
        /* #356's message gate supplies the original low 16 bits of slot 180. */
        if(i==180){x=(x>>16)|(y<<48);y>>=16;}
        write_raw(raw,bit,w,x,y);bit+=w;
    }
    if(bit!=23110)return 1;
    raw[bit/64]|=parity<<(bit%64);
    U *dest=(U *)80;
    for(unsigned j=0;j<S/8;j++)dest[j]=raw[j];
    for(unsigned j=8*(S/8);j<S;j++)((B *)dest)[j]=((B *)raw)[j];
    return 0;
}
#else
static U peel(W *a,U n){
    U r=0;
    for(int j=LIMBS-1;j>=0;j--){U v=(r<<32)|a[j],q=divu(v,n);a[j]=(W)q;r=v-q*n;}
    return r;
}
static void read_raw(const U *a,unsigned bit,unsigned w,U *lo,U *hi){
    const U *p=a+(bit>>6);unsigned s=bit&63;
    U x=p[0]>>s, y=p[1]>>s;
    if(s){x|=p[1]<<(64-s);y|=p[2]<<(64-s);}
    *lo=x;*hi=y&((1ULL<<(w-64))-1);
}
__attribute__((noinline)) U full_wire(void){
    U raw[WORDS];W a[LIMBS];B highs[180];
    const U *src=(const U *)80;
    for(unsigned j=0;j<S/8;j++)raw[j]=src[j];
    for(unsigned j=S/8;j<WORDS;j++)raw[j]=0;
    for(unsigned j=8*(S/8);j<S;j++)((B *)raw)[j]=((const B *)src)[j];
    for(unsigned j=0;j<LIMBS;j++)a[j]=(W)(raw[j/2]>>((j&1)*32));
    U parity=raw[23110/64]>>(23110%64);
    for(unsigned j=0;j<4;j++){
        U v=peel(a,radix(j));ctr[j+1]=j<2?(v<<1)|((parity>>j)&1):v;
    }
    for(unsigned j=0;j<180;j+=4){
        U r=j<12?141:67,y=peel(a,j<12?395254161:20151121);
        for(unsigned k=0;k<4;k++){U q=divu(y,r);highs[j+k]=(B)(y-q*r);y=q;}
    }
    for(unsigned j=0;j<LIMBS;j++)if(a[j])return 1;
    unsigned bit=1184;
    for(unsigned i=0;i<181;i++){
        U x,y,z=i==12?0:highs[i-(i>12)];
        unsigned w=width(i);
        read_raw(raw,bit,w,&x,&y);bit+=w;
        U *p=AT(i);p[0]=x;
        if(i==180){ /* Leave the low 16 bits clear for the public H_msg gate. */
            p[0]=x<<16;p[1]=(x>>48)|(y<<16)|(z<<57);p[2]=0;
        }
        else if(carried(i)){p[1]=y;p[2]=z;} /* later splice this base-67 digit with the recovered 15 bits */
        else if(i==12){p[1]=y;p[2]=0;}
        else{unsigned s=basehi(i);p[1]=y|(z<<s);p[2]=z>>(64-s);}
    }
    return bit!=23110;
}
#endif
