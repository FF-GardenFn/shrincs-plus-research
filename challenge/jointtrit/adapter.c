/* In-place public wire adapter. Compile separately for each role; no hash calls.
   Every limb below holds at most 32 bits even though RV arithmetic uses XLEN. */
typedef unsigned long U;
typedef unsigned char B;
#define MASK32 4294967295UL
#define TR20 3486784401UL
#define TR40 12157665459056928801UL

/* Compiler-emitted aggregate zeroing has no host dependency. */
void *memset(void *dst,int c,U n) { volatile B *p=dst; for(U i=0;i<n;i++)p[i]=(B)c; return dst; }

static U divu(U a,U b) { U q; __asm__("divu %0, %1, %2":"=r"(q):"r"(a),"r"(b)); return q; }
static U mul(U a,U b) { U q; __asm__("mul %0, %1, %2":"=r"(q):"r"(a),"r"(b)); return q; }
static U remu(U a,U b) { U q; __asm__("remu %0, %1, %2":"=r"(q):"r"(a),"r"(b)); return q; }
static U radix(U i) {
    static const U rs[]={9229,11628,11942,8001};return rs[i];
}
static U cw(U i) {return i==0?22:i==1||i==4?19:20;}
static U slot(U j) {return 16*(j+(j<76?5:j<98?14:j<118?24:33))+15;}
static U cap(U s) {U z=mul(30377,148-s);return z<(1UL<<22)?z:(1UL<<22);}
static U choose(U n,U k) {
    if(k==1)return n;
    if(k==2)return mul(n,n-1)>>1;
    return divu(mul(mul(n,n-1),n-2),6);
}
static U getbits(const B *p,U at,U width) {
    U v=0;for(U i=0;i<width;i++)v|=((U)((p[(at+i)>>3]>>((at+i)&7))&1))<<i;
    return v;
}
static void putbits(B *p,U at,U width,U v) {
    for(U i=0;i<width;i++){U j=at+i;B m=1u<<(j&7);
        p[j>>3]=(p[j>>3]&~m)|((v>>i&1)<<(j&7));}
}
static U madd(U *a,U n,U m,U carry) {
    for(U i=0;i<n;i++){U t=mul(a[i],m)+carry;a[i]=t&MASK32;carry=t>>32;}return carry;
}
static U divsmall(U *a,U n,U d) {
    U r=0;while(n){--n;U t=(r<<32)|a[n];a[n]=divu(t,d);r=remu(t,d);}return r;
}

__attribute__((section(".start"))) U entry(B *sig) {
    B *tail=sig+2912;
    U tw[4]={0,0,0,0}, z[7]={0,0,0,0,0,0,0}, v[3]={0,0,0};
    U gs[5],h[4],ms[4],s=0,u=0,pos=32;
#if ENCODE
    for(U j=0;j<140;j++)tw[j>>6]|=(U)(sig[slot(j)]>>7)<<(j&63);
    tw[2]|=getbits(tail,132,52)<<12;tw[3]=getbits(tail,0,32);
    if(tw[0]>=TR40||tw[1]>=TR40||tw[2]>=TR40||tw[3]>=TR20)return 1;
    z[0]=tw[3];
    for(U n=3;n>0;){U x=tw[--n];
        if(madd(z,7,TR20,divu(x,TR20))||madd(z,7,TR20,remu(x,TR20)))return 1;}
    for(U i=0;i<5;i++){gs[i]=getbits(tail,pos,cw(i));pos+=cw(i);}
    for(U i=0;i<4;i++){h[i]=divu(gs[i+1],radix(i));ms[i]=remu(gs[i+1],radix(i));s+=h[i];}
    if(s>60 || gs[0]>=cap(s))return 1;
    for(U j=0;j<s;j++)u+=mul(choose(j+3,3),cap(j));
    U k=choose(h[1]+h[2]+h[3]+2,3)+choose(h[2]+h[3]+1,2)+h[3];
    u+=mul(k,cap(s))+gs[0];v[0]=u&MASK32;v[1]=u>>32;
    for(U n=4;n>0;){--n;if(madd(v,3,radix(n),ms[n]))return 1;}
    if(v[2]>=1UL<<30)return 1;
    for(U j=0;j<140;j++){U i=slot(j);sig[i]=(sig[i]&127)|((z[j>>5]>>(j&31)&1)<<7);}
    /* Binary limbs 4..6 contain bits 128..223; only bits 140..221 are on the tail. */
    putbits(tail,0,20,z[4]>>12);putbits(tail,20,32,z[5]);putbits(tail,52,30,z[6]);
    putbits(tail,82,32,v[0]);putbits(tail,114,32,v[1]);putbits(tail,146,30,v[2]);tail[22]=0;
#else
    for(U j=0;j<140;j++)z[j>>5]|=(U)(sig[slot(j)]>>7)<<(j&31);
    z[4]|=getbits(tail,0,20)<<12;z[5]=getbits(tail,20,32);z[6]=getbits(tail,52,30);
    for(U i=0;i<3;i++){U a=divsmall(z,7,TR20),b=divsmall(z,7,TR20);tw[i]=a+mul(b,TR20);}
    tw[3]=divsmall(z,7,TR20);
    for(U i=0;i<7;i++)if(z[i])return 1; /* represented integer must be <3^140 */
    v[0]=getbits(tail,82,32);v[1]=getbits(tail,114,32);v[2]=getbits(tail,146,30);
    for(U i=0;i<4;i++)ms[i]=divsmall(v,3,radix(i));
    if(v[2])return 1;
    u=v[0]|(v[1]<<32);
    for(;s<=60;s++){U width=mul(choose(s+3,3),cap(s));if(u<width)break;u-=width;}
    if(s>60)return 1;
    U k=divu(u,cap(s)),left=s;gs[0]=remu(u,cap(s));
    for(U j=3;j>0;j--){U x=left,c;
        while((c=choose(x+j-1,j))>k)x--;
        k-=c;h[3-j]=left-x;left=x;}
    h[3]=left;
    for(U i=0;i<4;i++){gs[i+1]=mul(h[i],radix(i))+ms[i];if(gs[i+1]>=(1UL<<cw(i+1)))return 1;}
    for(U j=0;j<140;j++){U i=slot(j);sig[i]=(sig[i]&127)|((tw[j>>6]>>(j&63)&1)<<7);}
    putbits(tail,0,32,tw[3]);
    for(U i=0;i<5;i++){putbits(tail,pos,cw(i),gs[i]);pos+=cw(i);}
    putbits(tail,132,52,tw[2]>>12);
#endif
    return 0;
}
