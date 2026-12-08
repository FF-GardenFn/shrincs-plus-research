/* Fixed-sum 29, local RV64IM challenge experiment. No libc and no external data at runtime.
 * Addresses in the ABI are word-aligned; wire integers are little-endian.
 * The single writable arena never aliases the four input/output buffers or program data. */
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef struct { u64 x,y; } Node;
typedef struct { u64 v[4]; } Bits;
enum { L=29,W=25,T=337,D=5,HP=9,NX=512,K=8,A=16,NF=65536, S=5232 };
enum { NONCE=1,DIGEST,WPRF,STEP,WPUB,XNODE,FPRF,FLEAF,FNODE,FJOIN };
enum { MSG=512, SK=544, PK=576, SIG=640 };
#define PTR(type,addr) ((type *)(unsigned long)(addr))
#define TOP PTR(Node,0x08000)
#define POOL PTR(Node,0x10000)
#define NOINLINE __attribute__((noinline))
#if MODE != 0
#include "counts.h"
#endif

/* HASH returns 32 bytes and leaves registers intact in the challenge VM. */
static inline Bits oracle(const void *buf, u64 size) {
    Bits out;
    register u64 t0 __asm__("t0") = 0;
    register const void *a0 __asm__("a0") = buf;
    register u64 a1 __asm__("a1") = size;
    register void *a2 __asm__("a2") = &out;
    __asm__ volatile ("ecall" : : "r"(t0),"r"(a0),"r"(a1),"r"(a2) : "memory");
    return out;
}
static inline Node trunc16(Bits b){ return (Node){b.v[0],b.v[1]}; }
static inline Node hdr(u32 tag,u32 layer,u32 height,u32 index,u64 tree){
    return (Node){(u64)tag | (u64)layer<<8 | (u64)height<<16 | (u64)index<<32, tree};
}
static inline Node h64(Node addr,Node a,Node b){
    Node buf[4]={addr,a,b,{0,0}};
    return trunc16(oracle(buf,64));
}
static const Node zero = {0,0};
static inline Node secret(Node addr){
    const Node *sk=PTR(Node,SK);
    return h64(addr,sk[0],sk[1]);
}
#if MODE != 0
/* Counts of the remaining coordinate vectors. All table entries fit in 128 bits.
 * At each step the chosen interval is less than the previous remaining cardinality. */
static NOINLINE void digits(Node rank,u8 out[L]){
    u32 rem=T;
    for(u32 j=0;j<L;j++){
        u32 left=L-1-j;
        for(u32 v=0;v<W && v<=rem;v++){
            Node n=counts[left][rem-v];
            if(rank.y<n.y || (rank.y==n.y && rank.x<n.x)){
                out[j]=(u8)v; rem-=v; break;
            }
            rank.y-=n.y+(rank.x<n.x);
            rank.x-=n.x;
        }
    }
}
static Bits binding(u32 mode,Node r,Node pk){
    const Node *msg=PTR(Node,MSG),*sk=PTR(Node,SK);
    Node in[8]={hdr(mode,0,0,0,0),zero,zero,msg[0],msg[1],zero,zero,zero};
    if(mode==NONCE){in[1]=sk[0]; in[2]=sk[1];}
    else{in[1]=pk;in[2]=r;}
    return oracle(in,128);
}
static Node forest_join(u64 leaf, const Node roots[K]){
    Node in[12]={hdr(FJOIN,0,0,0,leaf)};
    for(u32 i=0;i<K;i++) in[i+1]=roots[i];
    return trunc16(oracle(in,192));
}
#endif
static inline Node step(u32 layer,u64 leaf,u32 j,u32 p,Node x){
    return h64(hdr(STEP,layer,p,j,leaf),x,zero);
}
static inline Node branch(u32 tag,u32 layer,u32 h,u32 index,u64 id,Node a,Node b){
    return h64(hdr(tag,layer,h,index,id),a,b);
}
/* For an entire WOTS leaf: initialize all chains from the secret (keygen/sign)
 * or continue all chains from a signature (verify). Sign records the selected openings. */
static NOINLINE Node wleaf(u32 layer,u64 id,Node *opening,const u8 *suffix){
    Node in[32]={hdr(WPUB,layer,0,0,id)};
    for(u32 j=0;j<L;j++){
#if MODE == 2
        u32 p=W-1-suffix[j];
        Node x=opening[j];
        for(;p<W-1;p++) x=step(layer,id,j,p,x);
#else
        Node x=secret(hdr(WPRF,layer,0,j,id));
        for(u32 p=0;p<W-1;p++){
#if MODE == 1
            if(suffix && p==W-1-(u32)suffix[j]) opening[j]=x;
#endif
            x=step(layer,id,j,p,x);
        }
#if MODE == 1
        if(suffix && suffix[j]==0) opening[j]=x;
#endif
#endif
        in[1+j]=x;
    }
    return trunc16(oracle(in,512));
}
#if MODE != 2
static NOINLINE void make_leaves(u32 layer,u64 tree,Node *out,u32 target,Node *sig,const u8 *d){
    for(u32 pos=0;pos<NX;pos++) out[pos]=wleaf(layer,(tree<<HP)+pos,sig,pos==target?d:0);
}
/* Reduce POOL in place. At each level copy the sibling before overwriting that row. */
static NOINLINE Node reduce(u32 f,u32 part,u64 tree,u32 pos,Node *path){
    u32 depth=f?A:HP;
    for(u32 h=1;h<=depth;h++){
        if(path) path[h-1]=POOL[pos^1];
        pos>>=1;
        u32 width=1u<<(depth-h);
        for(u32 i=0;i<width;i++){
            Node a=POOL[2*i],b=POOL[2*i+1];
            POOL[i]=f?branch(FNODE,0,h,(part<<A)|i,tree,a,b)
                     :branch(XNODE,part,h,0,(tree<<(HP-h))+i,a,b);
        }
    }
    return POOL[0];
}
#endif
#if MODE == 2
static NOINLINE Node climb(Node x,u32 f,u32 part,u64 tree,u32 pos,const Node *path){
    u32 depth=f?A:HP;
    for(u32 h=1;h<=depth;h++){
        Node a=x,b=path[h-1];
        if(pos&1){a=b;b=x;}
        pos>>=1;
        x=f?branch(FNODE,0,h,(part<<A)|pos,tree,a,b)
           :branch(XNODE,part,h,0,(tree<<(HP-h))+pos,a,b);
    }
    return x;
}
#endif
#if MODE == 1
static NOINLINE void sign_prefix(u32 layer,u64 id,const u8 *suf,Node *out){
    for(u32 j=0;j<L;j++){
        Node x=secret(hdr(WPRF,layer,0,j,id));
        for(u32 p=0;p<W-1-(u32)suf[j];p++) x=step(layer,id,j,p,x);
        out[j]=x;
    }
}
#endif
__attribute__((used,noinline)) u32 run(void){
#if MODE == 0
    make_leaves(D-1,0,POOL,NX,0,0);
    *PTR(Node,PK)=reduce(0,D-1,0,0,0);
    return 0;
#else
    Node *sig=PTR(Node,SIG);
    Node pk,r;
#if MODE == 1
    make_leaves(D-1,0,TOP,NX,0,0);
    for(u32 i=0;i<NX;i++) POOL[i]=TOP[i];
    pk=reduce(0,D-1,0,0,0);
    r=trunc16(binding(NONCE,zero,zero)); *sig++=r;
#else
    pk=*PTR(Node,PK); r=*sig++;
#endif
    Bits b=binding(DIGEST,r,pk);
    u64 idx=b.v[2]&((1ull<<(D*HP))-1);
    Node roots[K];
    for(u32 part=0;part<K;part++){
        u32 target=(b.v[part/4]>>(16*(part%4)))&65535;
#if MODE == 1
        for(u32 i=0;i<NF;i++){
            u32 n=(part<<A)|i;
            Node v=secret(hdr(FPRF,0,0,n,idx));
            if(i==target) *sig=v;
            POOL[i]=h64(hdr(FLEAF,0,0,n,idx),v,zero);
        }
        roots[part]=reduce(1,part,idx,target,sig+1);
#else
        Node v=h64(hdr(FLEAF,0,0,(part<<A)|target,idx),*sig,zero);
        roots[part]=climb(v,1,part,idx,target,sig+1);
#endif
        sig+=1+A;
    }
    Node root=forest_join(idx,roots);
    for(u32 layer=0;layer<D;layer++){
        u32 pos=idx&(NX-1);
        u64 tree=idx>>HP;
        u8 ds[L]; digits(root,ds);
#if MODE == 1
        if(layer==D-1){
            sign_prefix(layer,idx,ds,sig);
            for(u32 i=0;i<NX;i++) POOL[i]=TOP[i];
        }else make_leaves(layer,tree,POOL,pos,sig,ds);
        root=reduce(0,layer,tree,pos,sig+L);
#else
        Node v=wleaf(layer,idx,sig,ds);
        root=climb(v,0,layer,tree,pos,sig+L);
#endif
        sig+=L+HP; idx=tree;
    }
    return (root.x!=pk.x || root.y!=pk.y);
#endif
}
__attribute__((naked,used,section(".start"))) void entry(void){
    __asm__ volatile("call run\n\tli t0,1\n\tecall");
}
/* Clang may lower a zero initializer to a freestanding call. */
__attribute__((noinline)) void *memset(void *to,int c,unsigned long n){
    volatile u8 *p=to; for(unsigned long i=0;i<n;i++) p[i]=(u8)c; return to;
}
__attribute__((noinline)) void *memcpy(void *to,const void *from,unsigned long n){
    volatile u8 *p=to; const u8 *q=from; for(unsigned long i=0;i<n;i++) p[i]=q[i]; return to;
}
