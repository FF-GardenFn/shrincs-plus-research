/* UpperPad7 on the public #370 compact parent. The logical WOTS addresses remain
   0..415. All Merkle combines and cached paths use physical tree addresses. */
typedef unsigned long long U;
typedef unsigned char B;
typedef struct {U lo,hi,e,live;} N;
#define PCAP 16384
#define BUF ((volatile U *)0xb0000)
#define OUT ((volatile U *)0xb0200)
#define TREE ((volatile N *)0x80000)
#define DATA ((volatile B *)80)
#define SK ((volatile U *)16)
static void hash(unsigned bytes){
    register U t0 __asm__("t0")=0,a0 __asm__("a0")=0xb0000,a1 __asm__("a1")=bytes,a2 __asm__("a2")=0xb0200;
    __asm__ volatile("ecall":"+r"(t0),"+r"(a0),"+r"(a1),"+r"(a2)::"memory");
}
__attribute__((noreturn)) static void halt(U status){
    register U t0 __asm__("t0")=1,a0 __asm__("a0")=status;
    __asm__ volatile("ecall":"+r"(t0),"+r"(a0)::"memory");__builtin_unreachable();
}
#if KG || SG
static void zero8(void){for(unsigned j=0;j<8;j++)BUF[j]=0;}
static N value(unsigned bits,U r){
    U d; __asm__("remu %0,%1,%2":"=r"(d):"r"(OUT[2]),"r"(r)); unsigned s=bits-64;
    return (N){OUT[0],(OUT[1]&(((U)1<<s)-1))|(d<<s),d>>(64-s),1};
}
static N makeleaf(unsigned i){
    N end[22];
    for(unsigned j=0;j<11;j++){
        zero8();BUF[0]=1|3ULL<<12|(U)i<<16|(U)j<<28;BUF[2]=SK[0];BUF[3]=SK[1];hash(64);
        N pair[2]={{OUT[0],OUT[1],0,1},{OUT[2],OUT[3],0,1}};
        for(unsigned half=0;half<2;half++){
            N x=pair[half];unsigned k=2*j+half;
            for(unsigned st=0;st<42;st++){
                zero8();BUF[0]=3ULL<<12|(U)i<<16|(U)k<<28|(U)st<<33|x.e<<40;
                BUF[2]=x.lo;BUF[3]=x.hi;hash(64);x=value(121,st?132:137);
            }
            end[k]=x;
        }
    }
    for(unsigned j=0;j<48;j++)BUF[j]=0;
    U head=1ULL<<8|3ULL<<12|(U)i<<16;
    for(unsigned j=0;j<22;j++){
        head |= end[j].e<<(40+j);BUF[2+2*j]=end[j].lo;BUF[3+2*j]=end[j].hi;
    }
    BUF[0]=head;hash(384);return value(120,132);
}
static N combine(unsigned h,unsigned i,N a,N b){
    zero8();BUF[0]=2ULL<<8|3ULL<<12|(U)i<<16|(U)h<<28;
    BUF[2]=a.lo;BUF[3]=a.hi;BUF[4]=b.lo;BUF[5]=b.hi;hash(64);return value(120,132);
}
static N pad(unsigned side,unsigned j){
    zero8();BUF[0]=5;BUF[1]=side;BUF[2]=j;BUF[3]=SK[0];BUF[4]=SK[1];
    hash(64);return value(120,132);
}
static U grind(unsigned side){
    unsigned h0=side?6:5;
    for(unsigned j=0;j<PCAP;j++){
        N x=pad(side,j);unsigned i=7;
        TREE[(1U<<(9-h0))+i]=x;
        for(unsigned h=h0;h<8;h++){
            unsigned ix=(1U<<(9-h))+(i^1);
            N b=TREE[ix];x=(i&1)?combine(h,i>>1,b,x):combine(h,i>>1,x,b);
            i>>=1;TREE[(1U<<(8-h))+i]=x;
        }
        if(((x.lo>>16)&127)==0)return 1;
    }
    return 0;
}
__attribute__((noinline,used)) void make_cache(void){
    /* Only live flags must be cleared, including the two collapsed subtrees. */
    for(unsigned i=1;i<1024;i++)TREE[i].live=0;
    for(unsigned i=0;i<416;i++)TREE[512+i+(i>=224?32:0)]=makeleaf(i);
    for(unsigned h=0;h<8;h++){
        unsigned n=1U<<(8-h);
        for(unsigned i=0;i<n;i++){
            unsigned x=2*(n+i);
            if(TREE[x].live && TREE[x+1].live)TREE[n+i]=combine(h,i,TREE[x],TREE[x+1]);
        }
    }
    if(!grind(0)||!grind(1))halt(1);
    TREE[1]=combine(8,0,TREE[2],TREE[3]);
#if KG
    ((volatile U *)32)[0]=OUT[0];((volatile U *)32)[1]=OUT[1];halt(0);
#endif
}
#endif
/* Bits 23013..23019 and the parent pad 23103 are zero. Only the final
   twelve bytes move. Avoid reading a byte beyond the short input during expansion. */
static U getbit(unsigned i){return (DATA[i>>3]>>(i&7))&1;}
static void setbit(unsigned i,U v){unsigned b=i>>3,m=1U<<(i&7);DATA[b]=(B)((DATA[b]&~m)|((0-(unsigned)v)&m));}
#if SG
__attribute__((noinline,used)) void finish7(void){
    for(unsigned j=23013;j<23020;j++)if(getbit(j))halt(1);
    if(getbit(23103))halt(1);
    for(unsigned j=23013;j<23096;j++)setbit(j,getbit(j+7));
    halt(0);
}
#endif
#if !KG && !SG
__attribute__((noinline,used)) void expand7(void){
    DATA[2887]=0;
    for(unsigned j=23102;j>=23020;j--)setbit(j,getbit(j-7));
    for(unsigned j=23013;j<23020;j++)setbit(j,0);
}
#endif
