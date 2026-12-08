/* The build extracts unchanged frame, leaf, merge and physical-cache helpers from
   upperpad/pad.c at its recorded signed revision. All new matching logic is here. */
#include "compact-helpers.h"
#define LM 160U
#define LCAP 1024U
#define RCAP 32768U
#define MATCHMASK 0x7fff0000ULL
#define LOOK ((volatile unsigned *)0xc0000)
#if KG || SG
static unsigned try_path(unsigned side,unsigned j){
    unsigned h0=side?6:5,i=7;N x=pad(side,j);TREE[(1U<<(9-h0))+i]=x;
    for(unsigned h=h0;h<8;h++){
        N b=TREE[(1U<<(9-h))+(i^1)];
        x=(i&1)?combine(h,i>>1,b,x):combine(h,i>>1,x,b);i>>=1;TREE[(1U<<(8-h))+i]=x;
    }
    return (unsigned)((x.lo>>16)&32767);
}
__attribute__((used,noinline)) void make_cache(void){
    for(unsigned i=1;i<1024;i++)TREE[i].live=0;
    for(unsigned i=0;i<416;i++)TREE[512+i+(i>=224?32:0)]=makeleaf(i);
    for(unsigned h=0;h<8;h++){unsigned n=1U<<(8-h);
        for(unsigned i=0;i<n;i++){unsigned a=2*(n+i);
            if(TREE[a].live && TREE[a+1].live)TREE[n+i]=combine(h,i,TREE[a],TREE[a+1]);
        }
    }
    for(unsigned i=0;i<32768;i++)LOOK[i]=0;
    unsigned n=0;for(unsigned j=0;j<LCAP && n<LM;j++){
        unsigned y=try_path(0,j);if(!LOOK[y]){LOOK[y]=j+1;n++;}
    }
    if(n<LM)halt(1);
    unsigned left=0,matched=0;
    for(unsigned j=0;j<RCAP;j++){
        matched=try_path(1,j);left=LOOK[matched];if(left)break;
    }
    if(!left||try_path(0,left-1)!=matched)halt(1);
    TREE[1]=combine(8,0,TREE[2],TREE[3]);
#if KG
    ((volatile U *)32)[0]=OUT[0];((volatile U *)32)[1]=OUT[1];halt(0);
#endif
}
#endif
static U getbit(unsigned i){return (DATA[i>>3]>>(i&7))&1;}
static void setbit(unsigned i,U x){unsigned b=i>>3,m=1U<<(i&7);DATA[b]=(B)((DATA[b]&~m)|((0-(unsigned)x)&m));}
#if SG
__attribute__((used,noinline)) void finish15(void){
    U known=(TREE[2].lo&MATCHMASK)>>16;
    if(((TREE[3].lo&MATCHMASK)>>16)!=known || getbit(23103))halt(1);
    for(unsigned j=0;j<15;j++)if(getbit(23013+j)!=((known>>j)&1))halt(1);
    for(unsigned j=23013;j<23088;j++)setbit(j,getbit(j+15));
    halt(0);
}
#endif
#if !KG && !SG
__attribute__((used,noinline)) void expand15(void){
    DATA[2886]=DATA[2887]=0;
    for(unsigned j=23102;j>=23028;j--)setbit(j,getbit(j-15));
    for(unsigned j=23013;j<23028;j++)setbit(j,0);
}
#endif
