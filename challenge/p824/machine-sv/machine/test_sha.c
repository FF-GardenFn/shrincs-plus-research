/* Test oracle only. The ranked images still contain just HASH ecalls. */
#include <stdint.h>
#include <string.h>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
void sha_answer(const unsigned char *s, unsigned n, unsigned char *out) { CC_SHA256(s,n,out); }
#else
#include <openssl/sha.h>
void sha_answer(const unsigned char *s, unsigned n, unsigned char *out) { SHA256(s,n,out); }
#endif

/* Optional fixture discovery accelerator: first message draw passing the live digest gate.
   The machine signer and reference replay the actual salt loop without this shortcut. */
int first_draw(const unsigned char *sk, const unsigned char *msg, uint64_t r0, uint64_t r1,
               unsigned *l0, unsigned *l1) {
    uint64_t f[8]={2}, w[4];
    memcpy(f+1,sk,16); memcpy(f+3,msg,32);
    sha_answer((unsigned char *)f,64,(unsigned char*)w);
    f[0]=3; f[1]=w[0]; f[2]=(uint32_t)w[1];
    for (unsigned d=0;d<(1u<<26);d++) {
        sha_answer((unsigned char *)f,64,(unsigned char*)w);
        uint64_t hi=w[1]>>10;
        if (hi<18014398098209370ULL && w[2]<18446743709915648000ULL && w[3]<18446743709915648000ULL) {
            uint64_t gate=(hi/858793806ULL)*43076500ULL+w[2]/428232184832ULL;
            uint64_t p=hi%858793806ULL%12493;
            uint64_t lf3=(p/961)*32+((w[0]>>19)&31);
            if (gate<903589679164500ULL && gate%128500==(lf3<256?r0:r1)) {
                *l0=(p%31)*32+(w[0]&31); *l1=(p/31%31)*32+((w[0]>>5)&31);
                return (int)d;
            }
        }
        if (!++f[1]) f[2]=(uint32_t)(f[2]+1);
    }
    return -1;
}

/* Whole-program branch fixtures. Each is a pure function of the complete frame. */
static uint64_t word(const unsigned char *s) { uint64_t w; memcpy(&w,s,8); return w; }
static void abort_tree(const unsigned char *s,unsigned char *out,unsigned layer,unsigned k) {
    memset(out,0,32);
    if (word(s)==(0x200u | ((uint64_t)layer<<12) | (1u<<16) | ((uint64_t)k<<28)))
        out[0]=1;
}
void abort_top(const unsigned char *s,unsigned n,unsigned char *out) {
    (void)n; abort_tree(s,out,3,7);
}
void abort_lower(const unsigned char *s,unsigned n,unsigned char *out) {
    (void)n; abort_tree(s,out,0,8);
}
void abort_lower1(const unsigned char *s,unsigned n,unsigned char *out) {
    (void)n; abort_tree(s,out,1,8);
}
void retry_l2(const unsigned char *s,unsigned n,unsigned char *out) {
    (void)n; uint64_t w=word(s);
    memset(out,0,32);
    if ((w&0xffffff)==0x204) memset(out,255,32);
    if (w==3 && word(s+8)==2) out[1]=4;
}
