/* Test driver for the RV64IM subset actually present in the sign and verify images.
   All guest addresses are interpreted as integers. Fetch and data spaces are separate.
   mem/code passed in little endian; tests run on little-endian hosts. */
#include <stdint.h>
#include <string.h>

typedef uint64_t U;
enum { MEM = 1 << 24 };
typedef void (*Oracle)(const unsigned char *, unsigned, unsigned char *);
struct State { U x[32], pc, steps, cycles, blocks, calls; };

static U sx(unsigned u, unsigned n) {
    U sign = (U)1 << (n-1);
    return ((U)u ^ sign) - sign;
}
static int fits(U a, U n) { return n <= MEM && a <= MEM - n; }

/* Return 0/1 = HALT success/failure; 2 = reached stop PC; negative = test driver error. */
int run_words(const uint32_t *code, unsigned words, unsigned char *mem,
              struct State *s, U stop, U budget, Oracle hash) {
    while (s->steps < budget) {
        U pc = s->pc, next = pc + 4, v = 0;
        if (pc == stop) return 2;
        if (pc < 0x1000 || (pc & 3) || (pc-0x1000)/4 >= words) return -1;
        unsigned w = code[(pc-0x1000)/4], op = w & 127, rd = (w >> 7) & 31;
        unsigned f = (w >> 12) & 7, g = w >> 25, dest = 1;
        U a = s->x[(w >> 15) & 31], b = s->x[(w >> 20) & 31], i = sx(w >> 20, 12);
        U cost = 1;
        switch (op) {
        case 0x37: v = sx(w & 0xfffff000u, 32); break;
        case 0x13:
            switch (f) {
            case 0: v=a+i; break; case 1: v=a<<(i&63); break;
            case 4: v=a^i; break; case 5: v=a>>(i&63); break;
            case 6: v=a|i; break; case 7: v=a&i; break; default: return -2;
            }
            break;
        case 0x33:
            if (g==1) {
                cost=4;
                switch (f) {
                case 0: v=a*b; break;
                case 3: v=(U)(((__uint128_t)a*b)>>64); break;
                case 5: v=b?a/b:UINT64_MAX; break;
                case 7: v=b?a%b:a; break; default: return -2;
                }
            } else if (g==32 && f==0) v=a-b;
            else if (g==0) switch (f) {
                case 0: v=a+b; break; case 1: v=a<<(b&63); break;
                case 3: v=a<b; break; case 4: v=a^b; break;
                case 5: v=a>>(b&63); break; case 6: v=a|b; break;
                case 7: v=a&b; break; default: return -2;
            } else return -2;
            break;
        case 0x03: case 0x23: {
            int store=op==0x23;
            if (f!=3 && f!=(store?0:4)) return -2;
            unsigned len=f==3?8:1;
            U addr=a+(store?sx((g<<5)|rd,12):i);
            if ((addr&(len-1)) || !fits(addr,len)) return -3;
            if (store) { memcpy(mem+addr,&b,len); dest=0; }
            else memcpy(&v,mem+addr,len);
            break;
        }
        case 0x63: {
            unsigned imm=((w>>31)<<12)|(((w>>7)&1)<<11)|(((w>>25)&63)<<5)|(((w>>8)&15)<<1);
            int take;
            switch (f) {
                case 0: take=a==b; break; case 1: take=a!=b; break;
                case 4: take=(int64_t)a<(int64_t)b; break; case 5: take=(int64_t)a>=(int64_t)b; break;
                case 6: take=a<b; break; case 7: take=a>=b; break; default: return -2;
            }
            if (take) next=pc+sx(imm,13);
            dest=0; break;
        }
        case 0x6f:
            v=next; next=pc+sx(((w>>31)<<20)|(w&0xff000)|(((w>>20)&1)<<11)|(((w>>21)&1023)<<1),21); break;
        case 0x67: v=next; next=(a+i)&~(U)1; break;
        case 0x73: {
            if (w!=0x73) return -2;
            if (s->x[5]==1) { s->steps++; s->cycles++; return s->x[10]!=0; }
            U src=s->x[10], n=s->x[11], dst=s->x[12];
            if (s->x[5] || !n || (n&63) || ((src|dst)&7) || !fits(src,n) || !fits(dst,32)) return -4;
            unsigned char out[32]={0};
            if (hash) hash(mem+src,(unsigned)n,out);
            memcpy(mem+dst,out,32);
            s->blocks+=n/64; s->calls++; cost=130*(n/64); dest=0; break;
        }
        default: return -2;
        }
        if (dest && rd) s->x[rd]=v;
        s->pc=next; s->steps++; s->cycles+=cost;
    }
    return -5;
}
