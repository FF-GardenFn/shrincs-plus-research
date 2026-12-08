/* Standalone RV64IM Enum15 rank-to-digits decoder. No hash calls or host arithmetic. */
typedef unsigned long long U;
typedef unsigned char B;
typedef unsigned __int128 Wide;
extern const Wide counts[];
#include "constants.h"

static Wide div489(Wide x) {
    U limb[4]={(unsigned)x,(unsigned)(x>>32),(unsigned)(x>>64),(U)(x>>96)};
    U rem=0, den=489;
    Wide result=0;
    for (int i=3;i>=0;--i) {
        U v=(rem<<32)|limb[i],q;
        __asm__ ("divu %0,%1,%2":"=r"(q):"r"(v),"r"(den));
        rem=v-q*489;
        result=(result<<32)|q;
    }
    return result;
}

static Wide point(const Wide *row,int k) {
    if(k<0)return 0;
    return row[k]-(k?row[k-1]:0);
}

/* target 0..32767 for signing; 32768 requests the public verifier's carry.
   Writes only on this fixture's scratch path. An invalid digest never enters unranking. */
__attribute__((noinline)) static U digits(unsigned layer,const U *in,U target,B *out) {
    U c=in[0]&32767;
    Wide u=((Wide)(((in[1]>>15)|((in[2]&255)<<49)))<<64)|((in[0]>>15)|(in[1]<<49));
    unsigned type=layer>>1;
    Wide cap=type?LIMIT2:LIMIT0;
    if(!u || u>cap || (target!=32768 && target!=c))return 0;
    Wide r=div489(u-1);
    int L=type?22:20,w=type?43:65,s=type?402:524;
    int stride=s+1;
    const Wide *base=counts+(type?21000:0);
    const Wide *block=base+2*(L-1)*stride;
    int allow=1;
    B *dest=out+3;
    for(int m=L-1;m>0;--m,block-=2*stride) {
        const Wide *row=block+(allow?stride:0);
        int lo=s>w-3?s-w+3:0;
        Wide top=row[s];
        Wide before=top-(lo?row[lo-1]:0);
        int digit;
        if(r<before) {
            Wide threshold=top-1-r;
            int l=lo,h=s;
            while(l<h) {
                int mid=l+(h-l)/2;
                if(row[mid]<=threshold)l=mid+1;else h=mid;
            }
            digit=s-l;
            r-=top-row[l];
        } else {
            r-=before;
            Wide k=allow?point(block,s-w+2):0;
            if(r<k) { digit=w-2;allow=0; }
            else { digit=w-1;r-=k;if(s<digit || r>=point(row,s-digit))return 0; }
        }
        *dest++=(B)digit;
        s-=digit;
    }
    if(r || s<0 || s>=w || (!allow && s==w-2))return 0;
    *dest=(B)s;
    out[0]=1;out[1]=(B)c;out[2]=(B)(c>>8);
    return 1;
}

__attribute__((used)) U fixture(void) {
    U mask=0;
    for(unsigned l=0;l<4;l++) {
        const U *in=(const U *)(256ULL+40*l);
        mask|=digits(l,in,in[4],(B *)(1024ULL+32*l))<<l;
    }
    return mask;
}

__attribute__((naked,used,section(".start"))) void entry(void) {
    __asm__ volatile("lui sp, 0x100\ncall fixture\nli t0, 1\necall");
}
