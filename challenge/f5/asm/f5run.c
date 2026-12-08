/* F5 test interpreter: RV64IM plus the challenge's HASH/HALT ECALL, costs as in RULES.md (1 cycle per
 * instruction, 4 per M-extension instruction, 130 per compression for HASH, 1 for HALT). Not the organizer's
 * interpreter. SHA-256 (CommonCrypto) stands in for the oracle H.
 *
 * Copied from ../../carry1/asm/c1run.c (2026-12-05) and adapted to the accepted F5_2871 leader (organizer master
 * de9b7034946b): default signature 2,871 bytes; the layout is the same as before (sk 0, pk 32, message 48,
 * signature 80; claim.json). Changes against c1run: a decoded instruction that fails (an invalid or misaligned
 * load or store) and EBREAK are charged 1 cycle, as RULES.md "Failure costs" and Riscv.lean `execute` say (c1run
 * charged 0); the JSON reports sp_min (the lowest value an instruction wrote to sp; 2^64 - 1 if none); FENCE.I fails (c1run treated every MISC-MEM word as FENCE); new options --snap, --profile, --memmap
 * and --max-cycles.
 *
 * usage: f5run MODE CODE DATA INPUT [options]
 *   MODE   keygen | sign | verify | bare
 *   CODE   little-endian words; DATA raw bytes (loaded at 16*floor((2^24-|DATA|)/16), sp = that address)
 *   INPUT  keygen: sk (32 B); sign: sk (32) ++ msg (32); verify: pk (16) ++ msg (32) ++ sig (S bytes);
 *          bare: ignored (no input is written; memory is zero except DATA and --load)
 * options:
 *   --sig-bytes S        signature length S for verify input (default 2871)
 *   --snap PC ADDR LEN FILE  (up to 16) on every arrival at PC, before the instruction there runs, append one line
 *                        "n cycles x1 .. x31 bytes" (decimal arrival number and cycles, registers in hex, then the
 *                        memory [ADDR, ADDR+LEN) in hex; LEN <= 4096) to FILE
 *   --memmap BOUNDS FILE  per routine, the bytes it read and wrote: BOUNDS lists "first_word name" per routine
 *                        (ascending; a routine runs to the next one's first word); FILE receives "name R|W lo hi"
 *                        (hex, merged half-open ranges). A load or store counts for the routine holding its pc; a
 *                        HASH's input (read) and its 32-byte answer (written) count for the routine of its ECALL.
 *   --pc ADDR            start at ADDR instead of 0x1000 (test drivers; any mode)
 *   --poke PC NTH ADDR HEX  (up to 4) on the NTH arrival at PC (0 = every arrival), before the instruction there
 *                        runs, write the bytes HEX (hex string, up to 64 bytes) at ADDR: a test hook (forced answers)
 *   --max-cycles N       end the run as a fault ("termination ceiling") once N cycles are reached (default 2^36,
 *                        the rules' CYCLE_LIMIT); the tests pass C + 1 so that a run over the claimed C stops early
 *   --profile FILE       per code word: executions and cycles charged to it (a HASH's 130 per block counts at its
 *                        ECALL), one line "pc count cycles" (hex pc) for every word executed at least once
 *   --out FILE N         write N bytes of the output buffer (keygen: pk at 32; sign: signature at 80)
 *   --dump ADDR LEN FILE write memory [ADDR, ADDR+LEN) at the end of the run (up to 8)
 *   --load ADDR FILE     before the run, copy FILE's bytes to memory at ADDR (up to 8; test images only)
 *   --stop-pc PC         end the run (as if halted, exit 99) when the pc reaches PC
 *   --log-hash LO HI FILE  append (pc, len, input bytes, answer) of every HASH issued at pc in [LO,HI)
 *   --poison PC NTH REGMASK LO HI   (up to 4) on the NTH arrival at PC (0 = every arrival), before the
 *                        instruction there runs, mark the registers of REGMASK (bit i = x_i) and the memory
 *                        bytes [LO, HI) (inside [0x1000, 0x3000)) as poisoned; a read of a poisoned register or
 *                        byte before a write is a violation (reported once each).
 *   --measure PC CLOB FILE   (up to 8) every arrival at PC is a call: the cycles and steps from that arrival to
 *                        the first arrival at the return address (ra at entry) with sp equal to sp at entry are
 *                        appended to FILE as "cycles steps regviol"; regviol counts the registers x1..x31 outside
 *                        the bit mask CLOB whose value at the return differs from the value at the call.
 *   --wlog LO HI FILE    record every byte written by a store, or by HASH's 32-byte answer, issued at a pc in
 *                        [LO, HI); FILE receives the written bytes as merged half-open ranges "lo hi" (hex).
 *   --batch N            (verify mode) INPUT holds N inputs of 48 + S bytes; each runs from a fresh initial state
 *                        (written pages zeroed, data reloaded, registers and counters reset) and prints its own
 *                        JSON line; --out/--dump/--log-hash/--wlog/--rwatch/--poison are not allowed with it
 *   --interval A B FILE  (up to 4) cycles from each arrival at A to the next arrival at B, one line per pair
 *   --rwatch LO HI FILE  (HI - LO <= 4096) record which load instruction read which byte of [LO, HI); FILE
 *                        receives the distinct pairs "pc address" (hex).
 * Layout (the leader's claim.json): sk 0, pk 32, message 48, signature 80.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <CommonCrypto/CommonDigest.h>

typedef uint64_t U; typedef int64_t I; typedef uint32_t W;
#define MEM (1ull << 24)
static unsigned char *mem, *code; static U ncode;
static U x[32], pc = 0x1000, cycles, blocks, calls, steps, mops, spmin;
static U LIMIT = 1ull << 36;  /* CYCLE_LIMIT; --max-cycles lowers it */
static FILE *hlog; static U hlo, hhi; static U stop_pc = ~0ull;
static CC_SHA256_CTX qctx; /* digest of the ordered query transcript: (len32 LE, bytes) per call */
/* poison tracking */
#define PZ_LO 0x1000ull
#define PZ_HI 0x3000ull
static int npz; static U pz_pc[4], pz_nth[4], pz_seen[4], pz_mask[4], pz_lo[4], pz_hi[4];
static U preg; static unsigned char pmem[PZ_HI - PZ_LO]; static U pviol; static char pfirst[8][48];
static void pv(const char *what) { if (pviol < 8) snprintf(pfirst[pviol], 48, "%#" PRIx64 ":%s", pc, what); pviol++; }
static void prd(unsigned r) { if (r && (preg >> r & 1)) { char b[8]; snprintf(b, 8, "x%u", r); pv(b); preg &= ~(1ull << r); } }
static void pwr(unsigned r) { preg &= ~(1ull << r); }
static void pmrd(U a, U n) {  /* one violation per read; the bytes read are cleared after it */
  for (U i = a; i < a + n; i++) if (i >= PZ_LO && i < PZ_HI && pmem[i - PZ_LO]) {
    char m[24]; snprintf(m, 24, "mem%#" PRIx64, i); pv(m);
    for (U j = a; j < a + n; j++) if (j >= PZ_LO && j < PZ_HI) pmem[j - PZ_LO] = 0;
    return; } }
static void pmwr(U a, U n) { for (U i = a; i < a + n; i++) if (i >= PZ_LO && i < PZ_HI) pmem[i - PZ_LO] = 0; }
static void pz_arrive(void) {
  for (int k = 0; k < npz; k++) if (pc == pz_pc[k]) {
    pz_seen[k]++;
    if (pz_nth[k] == 0 || pz_seen[k] == pz_nth[k]) {
      preg |= pz_mask[k] & ~1ull;
      for (U i = pz_lo[k]; i < pz_hi[k]; i++) if (i >= PZ_LO && i < PZ_HI) pmem[i - PZ_LO] = 1;
    }
  }
}
/* call measurement (from c1run) */
#define MSTK 64
static int nms; static U ms_pc[8], ms_clob[8]; static FILE *ms_f[8];
static int msp; static struct { int k; U ra, sp, cyc, stp, r[32]; } mstk[MSTK];
static void ms_step(void) {
  while (msp && pc == mstk[msp - 1].ra && x[2] == mstk[msp - 1].sp) {
    msp--; int k = mstk[msp].k; U viol = 0;
    for (int i = 1; i < 32; i++) if (!(ms_clob[k] >> i & 1) && x[i] != mstk[msp].r[i]) viol++;
    fprintf(ms_f[k], "%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", cycles - mstk[msp].cyc, steps - mstk[msp].stp, viol);
  }
  for (int k = 0; k < nms; k++) if (pc == ms_pc[k]) {
    if (msp == MSTK) { fprintf(stderr, "f5run: measure stack overflow\n"); exit(3); }
    mstk[msp].k = k; mstk[msp].ra = x[1]; mstk[msp].sp = x[2]; mstk[msp].cyc = cycles; mstk[msp].stp = steps;
    memcpy(mstk[msp].r, x, sizeof x); msp++;
  }
}
/* intervals (from c1run) */
static int niv; static U iv_a[4], iv_b[4], iv_t[4]; static int iv_on[4]; static FILE *iv_f[4];
static void iv_step(void) {
  for (int k = 0; k < niv; k++) {
    if (iv_on[k] && pc == iv_b[k]) { fprintf(iv_f[k], "%" PRIu64 "\n", cycles - iv_t[k]); iv_on[k] = 0; }
    if (pc == iv_a[k]) { iv_on[k] = 1; iv_t[k] = cycles; }
  }
}
/* write log (from c1run) */
static unsigned char *wbits; static U wlo, whi; static const char *wfile;
static inline void wmark(U a, U n) { if (wbits && pc >= wlo && pc < whi) for (U i = a; i < a + n && i < MEM; i++) wbits[i >> 3] |= 1 << (i & 7); }
/* read watch (from c1run): which load pcs read which bytes of [rlo, rhi) (rhi - rlo <= 4096) */
static unsigned char *rbits; static U rlo, rhi; static const char *rfile;
static inline void rmark(U a, U n) {
  if (!rbits) return;
  for (U i = a; i < a + n; i++) if (i >= rlo && i < rhi) { U k = ((pc - 0x1000) >> 2) * (rhi - rlo) + (i - rlo); rbits[k >> 3] |= 1 << (k & 7); } }

/* snapshots (F5) */
static int nsn; static U sn_pc[16], sn_a[16], sn_l[16], sn_n[16]; static FILE *sn_f[16];
static void sn_step(void) {
  for (int k = 0; k < nsn; k++) if (pc == sn_pc[k]) {
    fprintf(sn_f[k], "%" PRIu64 " %" PRIu64, sn_n[k]++, cycles);
    for (int i = 1; i < 32; i++) fprintf(sn_f[k], " %" PRIx64, x[i]);
    fputc(' ', sn_f[k]); for (U i = 0; i < sn_l[k]; i++) fprintf(sn_f[k], "%02x", mem[sn_a[k] + i]);
    fputc('\n', sn_f[k]);
  }
}
/* poke (F5d test hook) */
static int npk; static U pk_pc[4], pk_nth[4], pk_seen[4], pk_addr[4], pk_len[4]; static unsigned char pk_b[4][64];
static void pk_step(void) {
  for (int k = 0; k < npk; k++) if (pc == pk_pc[k]) {
    pk_seen[k]++;
    if (pk_nth[k] == 0 || pk_seen[k] == pk_nth[k]) memcpy(mem + pk_addr[k], pk_b[k], pk_len[k]);
  }
}
/* profile (F5) */
static U *pf_cnt, *pf_cyc;
/* memmap (F5): per routine read and write bitmaps over the 16 MiB */
#define MM_MAX 64
static int mm_n; static U mm_first[MM_MAX]; static char mm_name[MM_MAX][48]; static unsigned char *mm_bits[MM_MAX][2];
static int *mm_of;  /* routine index of each code word */
static void mm_mark(int w, U a, U n) {
  if (!mm_of) return;
  int r = mm_of[(pc - 0x1000) >> 2]; if (r < 0) return;
  if (!mm_bits[r][w]) mm_bits[r][w] = calloc(1, MEM / 8);
  for (U i = a; i < a + n && i < MEM; i++) mm_bits[r][w][i >> 3] |= 1 << (i & 7);
}

static void die(const char *m) { fprintf(stderr, "f5run: %s at pc=%#" PRIx64 "\n", m, pc); exit(3); }
static unsigned char *slurp(const char *p, U *n) {
  FILE *f = fopen(p, "rb"); if (!f) die("cannot open file");
  fseek(f, 0, SEEK_END); long l = ftell(f); rewind(f);
  unsigned char *b = malloc(l + 8); if (l && fread(b, 1, l, f) != (size_t)l) die("read");
  fclose(f); *n = (U)l; return b;
}
static int fault(const char *why) {  /* a fault ends the run as a failure */
  fprintf(stderr, "f5run: fault: %s at pc=%#" PRIx64 "\n", why, pc); return 1;
}
static inline I sx(U v, int b) { return (I)(v << (64 - b)) >> (64 - b); }
static int ld(U a, int w, U *v) { if (a > MEM - w || (a & (w - 1))) return 0; *v = 0; memcpy(v, mem + a, w); return 1; }
static unsigned char dpg[MEM >> 12];  /* pages written (batch reset) */
static int st(U a, int w, U v) { if (a > MEM - w || (a & (w - 1))) return 0; memcpy(mem + a, &v, w); wmark(a, w);
  dpg[a >> 12] = dpg[(a + w - 1) >> 12] = 1; return 1; }
static U mulhu(U a, U b) { return (U)(((unsigned __int128)a * b) >> 64); }
static U mulh(I a, I b) { return (U)(((__int128)a * b) >> 64); }
static U mulhsu(I a, U b) { return (U)(((__int128)a * (unsigned __int128)b) >> 64); }

/* returns: 0 halted (exit code in *ec), 1 fault, 2 stop-pc */
static int run(U *ec) {
  for (;;) {
    if (cycles >= LIMIT) return fault("termination ceiling");
    if (pc == stop_pc) return 2;
    if (nms) ms_step();
    if (niv) iv_step();
    if (nsn) sn_step();
    if (npk) pk_step();
    if (pc < 0x1000 || pc - 0x1000 >= ncode || (pc & 3)) return fault("invalid fetch");
    W w; memcpy(&w, code + (pc - 0x1000), 4);
    U pfi = (pc - 0x1000) >> 2;
#define CHARGE1(why) do { cycles += 1; if (pf_cnt) { pf_cnt[pfi]++; pf_cyc[pfi] += 1; } return fault(why); } while (0)
    unsigned op = w & 127, rd = (w >> 7) & 31, f3 = (w >> 12) & 7, r1 = (w >> 15) & 31, r2 = (w >> 20) & 31, f7 = w >> 25;
    if (npz) {
      pz_arrive();
      if (op == 0x67 || op == 0x03 || op == 0x13 || op == 0x1b) prd(r1);
      else if (op == 0x63 || op == 0x23 || op == 0x33 || op == 0x3b) { prd(r1); prd(r2); }
      else if (op == 0x73) { prd(5); if (x[5] == 1) prd(10); else if (x[5] == 0) { prd(10); prd(11); prd(12);
        if (!(x[11] & 63) && x[11] && x[11] < MEM) pmrd(x[10], x[11]); pmwr(x[12], 32); } }
      if (op == 0x03) { static const int wd[8] = {1, 2, 4, 8, 1, 2, 4, 0}; pmrd(x[r1] + (U)sx(w >> 20, 12), wd[f3]); }
      if (op == 0x23) pmwr(x[r1] + (U)sx(((w >> 25) << 5) | ((w >> 7) & 31), 12), 1u << (f3 & 3));
      if (rd && op != 0x63 && op != 0x23 && op != 0x0f && op != 0x73) pwr(rd);
    }
    U a = x[r1], b = x[r2], v = 0, nx = pc + 4; int wr = 1; U cost = 1;
    I immi = sx(w >> 20, 12);
    steps++;
    switch (op) {
    case 0x37: v = (U)sx(w & 0xfffff000u, 32); break;
    case 0x17: v = pc + (U)sx(w & 0xfffff000u, 32); break;
    case 0x6f: v = pc + 4; nx = pc + (U)sx(((U)(w >> 31) << 20) | (w & 0xff000) | (((w >> 20) & 1) << 11) | (((w >> 21) & 1023) << 1), 21); break;
    case 0x67: if (f3) return fault("illegal"); v = pc + 4; nx = (a + (U)immi) & ~1ull; break;
    case 0x63: { I off = sx(((U)(w >> 31) << 12) | (((w >> 7) & 1) << 11) | (((w >> 25) & 63) << 5) | (((w >> 8) & 15) << 1), 13);
      int t;
      switch (f3) { case 0: t = a == b; break; case 1: t = a != b; break; case 4: t = (I)a < (I)b; break;
        case 5: t = (I)a >= (I)b; break; case 6: t = a < b; break; case 7: t = a >= b; break; default: return fault("illegal"); }
      if (t) nx = pc + (U)off; wr = 0; break; }
    case 0x03: { static const int wid[8] = {1, 2, 4, 8, 1, 2, 4, 0}; if (f3 == 7) return fault("illegal");
      if (!ld(a + (U)immi, wid[f3], &v)) CHARGE1("invalid load");
      rmark(a + (U)immi, wid[f3]); mm_mark(0, a + (U)immi, wid[f3]);
      if (f3 < 3) v = (U)sx(v, 8 * wid[f3]); break; }
    case 0x23: { if (f3 > 3) return fault("illegal"); I imm = sx(((w >> 25) << 5) | ((w >> 7) & 31), 12);
      if (!st(a + (U)imm, 1 << f3, b)) CHARGE1("invalid store"); mm_mark(1, a + (U)imm, 1u << f3); wr = 0; break; }
    case 0x13: { unsigned sh = (w >> 20) & 63, hi = w >> 26;
      switch (f3) { case 0: v = a + (U)immi; break; case 2: v = (I)a < immi; break; case 3: v = a < (U)immi; break;
        case 4: v = a ^ (U)immi; break; case 6: v = a | (U)immi; break; case 7: v = a & (U)immi; break;
        case 1: if (hi) return fault("illegal"); v = a << sh; break;
        case 5: if (hi == 0) v = a >> sh; else if (hi == 0x10) v = (U)((I)a >> sh); else return fault("illegal"); break; }
      break; }
    case 0x1b: { unsigned sh = (w >> 20) & 31;
      switch (f3) { case 0: v = (U)sx(a + (U)immi, 32); break;
        case 1: if (f7) return fault("illegal"); v = (U)sx(a << sh, 32); break;
        case 5: if (f7 == 0) v = (U)sx((U)((uint32_t)a >> sh), 32); else if (f7 == 0x20) v = (U)(I)((int32_t)a >> sh); else return fault("illegal"); break;
        default: return fault("illegal"); }
      break; }
    case 0x33:
      if (f7 == 1) { cost = 4; mops++;
        switch (f3) { case 0: v = a * b; break; case 1: v = mulh((I)a, (I)b); break; case 2: v = mulhsu((I)a, b); break;
          case 3: v = mulhu(a, b); break;
          case 4: v = b == 0 ? ~0ull : ((I)a == INT64_MIN && (I)b == -1) ? a : (U)((I)a / (I)b); break;
          case 5: v = b == 0 ? ~0ull : a / b; break;
          case 6: v = b == 0 ? a : ((I)a == INT64_MIN && (I)b == -1) ? 0 : (U)((I)a % (I)b); break;
          case 7: v = b == 0 ? a : a % b; break; }
      } else if (f7 == 0) {
        switch (f3) { case 0: v = a + b; break; case 1: v = a << (b & 63); break; case 2: v = (I)a < (I)b; break;
          case 3: v = a < b; break; case 4: v = a ^ b; break; case 5: v = a >> (b & 63); break; case 6: v = a | b; break; case 7: v = a & b; break; }
      } else if (f7 == 0x20 && f3 == 0) v = a - b;
      else if (f7 == 0x20 && f3 == 5) v = (U)((I)a >> (b & 63));
      else return fault("illegal");
      break;
    case 0x3b: {
      int32_t A = (int32_t)a, B = (int32_t)b; uint32_t ua = (uint32_t)a, ub = (uint32_t)b;
      if (f7 == 1) { cost = 4; mops++;
        switch (f3) { case 0: v = (U)(I)(int32_t)(ua * ub); break;
          case 4: v = B == 0 ? ~0ull : (A == INT32_MIN && B == -1) ? (U)(I)A : (U)(I)(A / B); break;
          case 5: v = ub == 0 ? ~0ull : (U)(I)(int32_t)(ua / ub); break;
          case 6: v = B == 0 ? (U)(I)A : (A == INT32_MIN && B == -1) ? 0 : (U)(I)(A % B); break;
          case 7: v = ub == 0 ? (U)(I)(int32_t)ua : (U)(I)(int32_t)(ua % ub); break;
          default: return fault("illegal"); }
      } else if (f7 == 0) {
        switch (f3) { case 0: v = (U)(I)(int32_t)(ua + ub); break; case 1: v = (U)(I)(int32_t)(ua << (ub & 31)); break;
          case 5: v = (U)(I)(int32_t)(ua >> (ub & 31)); break; default: return fault("illegal"); }
      } else if (f7 == 0x20 && f3 == 0) v = (U)(I)(int32_t)(ua - ub);
      else if (f7 == 0x20 && f3 == 5) v = (U)(I)(A >> (ub & 31));
      else return fault("illegal");
      break; }
    case 0x0f: if (f3 != 0) return fault("illegal (FENCE.I)"); wr = 0; break; /* FENCE: no effect; FENCE.I fails (RULES.md) */
    case 0x73:
      if (w == 0x00100073) CHARGE1("EBREAK");
      if (w != 0x73) return fault("illegal system instruction");
      if (x[5] == 1) { cycles += 1; if (pf_cnt) { pf_cnt[pfi]++; pf_cyc[pfi] += 1; } *ec = x[10]; return 0; }
      if (x[5] != 0) CHARGE1("unknown syscall");
      { U src = x[10], n = x[11], dst = x[12]; unsigned char d[32];
        if (!n || (n & 63) || (src & 7) || (dst & 7) || src > MEM || n > MEM - src || dst > MEM - 32) CHARGE1("HASH arguments");
        uint32_t n32 = (uint32_t)n; CC_SHA256_Update(&qctx, &n32, 4); CC_SHA256_Update(&qctx, mem + src, (CC_LONG)n);
        CC_SHA256(mem + src, (CC_LONG)n, d); mm_mark(0, src, n); mm_mark(1, dst, 32);
        if (hlog && pc >= hlo && pc < hhi) {
          fprintf(hlog, "%" PRIx64 " %" PRIu64 " ", pc, n);
          for (U i = 0; i < n; i++) fprintf(hlog, "%02x", mem[src + i]);
          fputc(' ', hlog); for (int i = 0; i < 32; i++) fprintf(hlog, "%02x", d[i]); fputc('\n', hlog);
        }
        memcpy(mem + dst, d, 32); wmark(dst, 32); dpg[dst >> 12] = dpg[(dst + 31) >> 12] = 1; calls++; blocks += n / 64; cost = 130 * (n / 64); wr = 0; }
      break;
    default: return fault("illegal instruction");
    }
    if (wr && rd) { x[rd] = v; if (rd == 2 && v < spmin) spmin = v; }
    if (pf_cnt) { pf_cnt[pfi]++; pf_cyc[pfi] += cost; }
    cycles += cost; pc = nx;
  }
}

int main(int argc, char **argv) {
  if (argc < 5) { fputs("usage: f5run MODE CODE DATA INPUT [options]\n", stderr); return 2; }
  const char *mode = argv[1]; U dn, in_n = 0; code = slurp(argv[2], &ncode); unsigned char *data = slurp(argv[3], &dn);
  int m = !strcmp(mode, "keygen") ? 0 : !strcmp(mode, "sign") ? 1 : !strcmp(mode, "verify") ? 2 : !strcmp(mode, "bare") ? 3 : -1;
  if (m < 0) die("mode");
  unsigned char *in = m == 3 ? 0 : slurp(argv[4], &in_n);
  U S = 2871, start_pc = 0x1000; const char *pfile = 0, *mmfile = 0; const char *outf = 0; U outn = 0; const char *dumpf[8]; U dumpa[8], dumpl[8]; int nd = 0;
  const char *loadf[8]; U loada[8]; int nl = 0; U batch = 0;
  for (int i = 5; i < argc; i++) {
    if (!strcmp(argv[i], "--sig-bytes")) S = strtoull(argv[++i], 0, 0);
    else if (!strcmp(argv[i], "--out")) { outf = argv[++i]; outn = strtoull(argv[++i], 0, 0); }
    else if (!strcmp(argv[i], "--dump") && nd < 8) { dumpa[nd] = strtoull(argv[++i], 0, 0); dumpl[nd] = strtoull(argv[++i], 0, 0); dumpf[nd++] = argv[++i]; }
    else if (!strcmp(argv[i], "--load") && nl < 8) { loada[nl] = strtoull(argv[++i], 0, 0); loadf[nl++] = argv[++i]; }
    else if (!strcmp(argv[i], "--stop-pc")) stop_pc = strtoull(argv[++i], 0, 0);
    else if (!strcmp(argv[i], "--log-hash")) { hlo = strtoull(argv[++i], 0, 0); hhi = strtoull(argv[++i], 0, 0); hlog = fopen(argv[++i], "w"); }
    else if (!strcmp(argv[i], "--poison") && npz < 4) { pz_pc[npz] = strtoull(argv[++i], 0, 0); pz_nth[npz] = strtoull(argv[++i], 0, 0);
      pz_mask[npz] = strtoull(argv[++i], 0, 0); pz_lo[npz] = strtoull(argv[++i], 0, 0); pz_hi[npz] = strtoull(argv[++i], 0, 0); npz++; }
    else if (!strcmp(argv[i], "--measure") && nms < 8) { ms_pc[nms] = strtoull(argv[++i], 0, 0); ms_clob[nms] = strtoull(argv[++i], 0, 0);
      ms_f[nms] = fopen(argv[++i], "w"); if (!ms_f[nms]) die("measure file"); nms++; }
    else if (!strcmp(argv[i], "--wlog")) { wlo = strtoull(argv[++i], 0, 0); whi = strtoull(argv[++i], 0, 0); wfile = argv[++i]; }
    else if (!strcmp(argv[i], "--snap") && nsn < 16) { sn_pc[nsn] = strtoull(argv[++i], 0, 0); sn_a[nsn] = strtoull(argv[++i], 0, 0);
      sn_l[nsn] = strtoull(argv[++i], 0, 0); sn_f[nsn] = fopen(argv[++i], "w");
      if (!sn_f[nsn] || sn_l[nsn] > 4096 || sn_a[nsn] + sn_l[nsn] > MEM) die("snap"); nsn++; }
    else if (!strcmp(argv[i], "--profile")) pfile = argv[++i];
    else if (!strcmp(argv[i], "--max-cycles")) LIMIT = strtoull(argv[++i], 0, 0);
    else if (!strcmp(argv[i], "--pc")) start_pc = strtoull(argv[++i], 0, 0);
    else if (!strcmp(argv[i], "--poke") && npk < 4) { pk_pc[npk] = strtoull(argv[++i], 0, 0); pk_nth[npk] = strtoull(argv[++i], 0, 0);
      pk_addr[npk] = strtoull(argv[++i], 0, 0); const char *h = argv[++i]; size_t n = strlen(h) / 2;
      if (n > 64 || pk_addr[npk] + n > MEM) die("poke");
      for (size_t k = 0; k < n; k++) { unsigned v; sscanf(h + 2 * k, "%2x", &v); pk_b[npk][k] = (unsigned char)v; }
      pk_len[npk++] = n; }
    else if (!strcmp(argv[i], "--memmap")) { FILE *b = fopen(argv[++i], "r"); mmfile = argv[++i]; if (!b) die("memmap bounds");
      while (mm_n < MM_MAX && fscanf(b, "%" SCNu64 " %47s", &mm_first[mm_n], mm_name[mm_n]) == 2) mm_n++; fclose(b); }
    else if (!strcmp(argv[i], "--batch")) batch = strtoull(argv[++i], 0, 0);
    else if (!strcmp(argv[i], "--interval") && niv < 4) { iv_a[niv] = strtoull(argv[++i], 0, 0); iv_b[niv] = strtoull(argv[++i], 0, 0);
      iv_f[niv] = fopen(argv[++i], "w"); if (!iv_f[niv]) die("interval file"); niv++; }
    else if (!strcmp(argv[i], "--rwatch")) { rlo = strtoull(argv[++i], 0, 0); rhi = strtoull(argv[++i], 0, 0); rfile = argv[++i];
      if (rhi <= rlo || rhi - rlo > 4096) die("rwatch range"); }
    else { fprintf(stderr, "unknown option %s\n", argv[i]); return 2; }
  }
  if (!ncode || ncode % 4) die("code size");
  mem = calloc(1, MEM);
  if (wfile) wbits = calloc(1, MEM / 8);
  if (rfile) rbits = calloc(1, (ncode / 4) * (rhi - rlo) / 8 + 1);
  if (pfile) { pf_cnt = calloc(ncode / 4, sizeof(U)); pf_cyc = calloc(ncode / 4, sizeof(U)); }
  if (mmfile) { mm_of = malloc(sizeof(int) * (ncode / 4));
    for (U w = 0; w < ncode / 4; w++) { mm_of[w] = -1; for (int r = 0; r < mm_n; r++) if (mm_first[r] <= w) mm_of[w] = r; } }
  U base = 16 * ((MEM - dn) / 16); memcpy(mem + base, data, dn); x[2] = base;
  if (batch) {
    if (m != 2 || outf || nd || hlog || wfile || rfile || npz || nl || nsn || pfile || mmfile) die("--batch: verify mode only, no output options");
    U one = 16 + 32 + S;
    if (in_n != batch * one) { fprintf(stderr, "batch input is %" PRIu64 " bytes, expected %" PRIu64 "\n", in_n, batch * one); return 2; }
    for (U k = 0; k < batch; k++) {
      for (U pg = 0; pg < (MEM >> 12); pg++) if (dpg[pg]) { memset(mem + (pg << 12), 0, 4096); dpg[pg] = 0; }
      memset(mem, 0, 0x1000); memcpy(mem + base, data, dn);
      memset(x, 0, sizeof x); x[2] = base; pc = 0x1000; cycles = blocks = calls = steps = mops = 0; msp = 0;
      const unsigned char *b = in + k * one;
      memcpy(mem + 32, b, 16); memcpy(mem + 48, b + 16, 32); memcpy(mem + 80, b + 48, S);
      CC_SHA256_Init(&qctx);
      U ec = ~0ull; int r = run(&ec);
      unsigned char qd[32]; CC_SHA256_Final(qd, &qctx);
      printf("{\"k\":%" PRIu64 ",\"status\":\"%s\",\"exit\":%" PRId64 ",\"cycles\":%" PRIu64 ",\"compressions\":%" PRIu64
             ",\"steps\":%" PRIu64 ",\"pc\":%" PRIu64 ",\"query_sha256\":\"", k, r == 0 ? "halt" : r == 2 ? "stop" : "fault",
             r == 0 ? (I)ec : (I)-1, cycles, blocks, steps, pc);
      for (int i = 0; i < 32; i++) printf("%02x", qd[i]);
      printf("\",\"open_measures\":%d}\n", msp);
    }
    for (int k = 0; k < nms; k++) fclose(ms_f[k]);
    return 0;
  }
  if (m < 3) {
    U want = m == 0 ? 32 : m == 1 ? 64 : 16 + 32 + S;
    if (in_n != want) { fprintf(stderr, "input is %" PRIu64 " bytes, expected %" PRIu64 "\n", in_n, want); return 2; }
  }
  if (m == 0) memcpy(mem + 0, in, 32);
  else if (m == 1) { memcpy(mem + 0, in, 32); memcpy(mem + 48, in + 32, 32); }
  else if (m == 2) { memcpy(mem + 32, in, 16); memcpy(mem + 48, in + 16, 32); memcpy(mem + 80, in + 48, S); }
  for (int i = 0; i < nl; i++) { U n; unsigned char *b = slurp(loadf[i], &n);
    if (loada[i] > MEM || n > MEM - loada[i]) die("load range"); memcpy(mem + loada[i], b, n); free(b); }
  CC_SHA256_Init(&qctx);
  pc = start_pc; spmin = ~0ull;
  U ec = ~0ull; int r = run(&ec);
  unsigned char qd[32]; CC_SHA256_Final(qd, &qctx);
  if (outf) { FILE *f = fopen(outf, "wb"); fwrite(mem + (m == 0 ? 32 : 80), 1, outn, f); fclose(f); }
  for (int i = 0; i < nd; i++) { FILE *f = fopen(dumpf[i], "wb"); fwrite(mem + dumpa[i], 1, dumpl[i], f); fclose(f); }
  if (hlog) fclose(hlog);
  for (int k = 0; k < nms; k++) fclose(ms_f[k]);
  for (int k = 0; k < niv; k++) fclose(iv_f[k]);
  for (int k = 0; k < nsn; k++) fclose(sn_f[k]);
  if (pfile) { FILE *f = fopen(pfile, "w");
    for (U w = 0; w < ncode / 4; w++) {
      if (pf_cnt[w]) fprintf(f, "%" PRIx64 " %" PRIu64 " %" PRIu64 "\n", 0x1000 + 4 * w, pf_cnt[w], pf_cyc[w]);
    }
    fclose(f); }
  if (mmfile) { FILE *f = fopen(mmfile, "w");
    for (int r = 0; r < mm_n; r++) for (int k = 0; k < 2; k++) { unsigned char *bm = mm_bits[r][k]; if (!bm) continue;
      U i = 0; while (i < MEM) { if (!(bm[i >> 3] >> (i & 7) & 1)) { i++; continue; }
        U j = i; while (j < MEM && (bm[j >> 3] >> (j & 7) & 1)) j++;
        fprintf(f, "%s %c %" PRIx64 " %" PRIx64 "\n", mm_name[r], k ? 'W' : 'R', i, j); i = j; } }
    fclose(f); }
  if (wfile) { FILE *f = fopen(wfile, "w"); U i = 0;
    while (i < MEM) { if (!(wbits[i >> 3] >> (i & 7) & 1)) { i++; continue; }
      U j = i; while (j < MEM && (wbits[j >> 3] >> (j & 7) & 1)) j++;
      fprintf(f, "%" PRIx64 " %" PRIx64 "\n", i, j); i = j; }
    fclose(f); }
  if (rfile) { FILE *f = fopen(rfile, "w"); U span = rhi - rlo;
    for (U w = 0; w < ncode / 4; w++) for (U o = 0; o < span; o++) { U k = w * span + o;
      if (rbits[k >> 3] >> (k & 7) & 1) fprintf(f, "%" PRIx64 " %" PRIx64 "\n", 0x1000 + 4 * w, rlo + o); }
    fclose(f); }
  printf("{\"mode\":\"%s\",\"status\":\"%s\",\"exit\":%" PRId64 ",\"cycles\":%" PRIu64 ",\"compressions\":%" PRIu64
         ",\"calls\":%" PRIu64 ",\"steps\":%" PRIu64 ",\"m_ops\":%" PRIu64 ",\"pc\":%" PRIu64 ",\"sp_min\":%" PRIu64
         ",\"query_sha256\":\"",
         mode, r == 0 ? "halt" : r == 2 ? "stop" : "fault", r == 0 ? (I)ec : (I)-1, cycles, blocks, calls, steps, mops, pc, spmin);
  for (int i = 0; i < 32; i++) printf("%02x", qd[i]);
  printf("\",\"poison_violations\":%" PRIu64 ",\"poison_first\":\"", pviol);
  for (U i = 0; i < pviol && i < 8; i++) printf("%s%s", i ? " " : "", pfirst[i]);
  printf("\",\"open_measures\":%d}\n", msp);
  return 0;
}
