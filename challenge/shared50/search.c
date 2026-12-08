/* Shared50 public counter search. The entry point is an isolated component fixture;
   a complete verifier must supply each pair of child roots from its own tree walk. */
typedef unsigned long long U;
typedef unsigned char B;
#include "caps.h"

static void hash64(U *query, U *out) {
    register U a0 __asm__("a0")=(U)query, a1 __asm__("a1")=64, a2 __asm__("a2")=(U)out;
    register U t0 __asm__("t0")=0;
    __asm__ volatile("ecall" : "+r"(a0),"+r"(a1),"+r"(a2),"+r"(t0) :: "memory");
}

static U accept(unsigned l, const U out[4], B *digits) {
    U w=rad[l], h=half[l], box=boxes[l], hi=out[2]&255, lo=out[1];
    if(out[0]>=box || hi>limhi[l] || (hi==limhi[l] && lo>=limlo[l])) return 0;
    U second=lo%box, add=pow64mod[l];
    /* box < 2^62; these sums are ordinary non-overflowing 64-bit additions. */
    for(U k=hi;k;k>>=1) {
        if(k&1) { second+=add; if(second>=box)second-=box; }
        add+=add; if(add>=box)add-=box;
    }
    U x=out[0],sum=0,special=0;
    for(unsigned i=0;i<2*h;i++) {
        if(i==h)x=second;
        U d=x%w;x/=w;sum+=d;special+=d==w-2;digits[i]=(B)d;
    }
    return sum==targetSum[l] && special<=1;
}

/* On success the remaining rank and number of reserved probes feed the next layer.
   Frames are 64-byte official H_wots inputs with the 24 counter bits initially clear. */
U shared_layer(unsigned l, U *budget, U *state, U frame[8], U *counter, B *digits) {
    U b=*budget, s=*state;
    if(l>=4 || b<4-l || b>50) return 0;
    U n=limits[l], m=(l==0?START:tail[l-1][b]), start=0;
    if(s>=m)return 0;
    U head=frame[0]&~(0xffffffULL<<24);
    for(U k=1;k<=b-(4-l)+1 && start<n;k++) {
        U stride=l==3?1:tail[l][b-k], width=m/stride;
        if(width>n-start)width=n-start;
        U j=s/stride;
        if(j<width) {
            U out[4], value=start+j;frame[0]=head|(value<<24);
            hash64(frame,out);
            if(accept(l,out,digits)) {
                *counter=value;*state=s%stride;*budget=b-k;return 1;
            }
        }
        start+=width;
    }
    return 0;
}

U fixture(void) {
    U *input=(U*)256, *out=(U*)1024, state=input[0], b=50;
    if(state>=START)return 1;
    for(unsigned l=0;l<4;l++) {
        if(!shared_layer(l,&b,&state,input+1+8*l,out+l,(B*)(out+5)+24*l))return 1;
    }
    out[4]=b;
    return state!=0;
}
__attribute__((naked,section(".start"))) void entry(void) {
    __asm__ volatile("lui sp, 0x100\ncall fixture\nli t0, 1\necall");
}
