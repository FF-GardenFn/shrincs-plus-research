"""The one parameter record of the 2,851-byte dense images on pull request 483's tree (submission 5e052658).

Every script of this directory (dense_ref, tables, mk_src, build_f5d, emit_lean) reads its numbers here, so a change
of a sum, a width or a wire constant is a regeneration. Authority: CH/p851/PORT.md (design freeze) and
CH/p851/PORTMAP-483.md sections 2 and 4. TEXT ONLY until 483 is merged: nothing built from 483's words is run.

    python3 -B params.py        prints the record and checks its arithmetic
"""
import math

# layers: N's (L, w); target sums 483's 507, 507, 624, 834 with one step more on layer 1; dense labels P = 15
LAYERS = [dict(L=22, w=43, s=507, P=15), dict(L=22, w=43, s=508, P=15),
          dict(L=21, w=53, s=624, P=15), dict(L=20, w=69, s=834, P=15)]
BASE_SUMS = [507, 507, 624, 834]                      # 483's (data field 10 of each row)
CTR_CAPS = [22 << 18, 22 << 18, 17 << 18, 13 << 18]  # 483's (data field 13), kept
SIG_BYTES = 2851
N_CHAIN, N_MERKLE = 135, 42
CARRIED_P = {5: 15, 15: 15, 25: 15, 34: 15}           # carried slots' P; slot 41 (gate carry) keeps 16
GC_SLOT, GC_BITS = 41, 16
CHAIN_BYTES, MERKLE_BYTES = 2025, 578                 # 0..2024, 2025..2602
MID_AT, MID_BYTES = 2603, 59                          # 472 of the 475 middle bits
ALL_MID_BITS = 135 + 8 * 37 + sum(24 - p for p in CARRIED_P.values()) + (24 - GC_BITS)   # 475
REM_MID_BITS = ALL_MID_BITS - 8 * MID_BYTES          # 3, at the top of topBits
TAIL_AT, TAIL_BYTES = 2662, 189
N_SYMS, SYM_RADIX, CTR_HI_RADIX = 177, 155, 106964
TOP_BITS = 129 + 4 * 18 + REM_MID_BITS               # 204: salt 0..128, counter lows at 129/147/165/183, leftover mid 201..203
TAIL_LIMIT = SYM_RADIX ** N_SYMS * CTR_HI_RADIX * 2 ** TOP_BITS
SIG_ADDR = 80
LEGACY_BASE, LEGACY_BYTES, STACK_ROOM = 0xFFFCB0, 848, 4096
DENSE_WORD = {"sign": 1895, "verify": 1465}           # dense_eval: after 483's sym_horner / unpack_sig2
BASE_WORDS = {"keygen": 208, "sign": 1895, "verify": 1465}
BASE_A, BASE_S = 15968, 2852
CLAIM_C = 200 * SIG_BYTES                             # 570,200
VERIFY_BLOCK_CAP = 4121 * SIG_BYTES // 5024           # 2,338


def check():
    assert ALL_MID_BITS == 475 and REM_MID_BITS == 3 and TOP_BITS == 204, (ALL_MID_BITS, REM_MID_BITS, TOP_BITS)
    assert CHAIN_BYTES + MERKLE_BYTES == MID_AT and MID_AT + MID_BYTES == TAIL_AT and TAIL_AT + TAIL_BYTES == SIG_BYTES
    assert N_CHAIN * 120 == 8 * CHAIN_BYTES and 37 * 112 + 5 * 96 == 8 * MERKLE_BYTES
    assert TAIL_LIMIT < 2 ** (8 * TAIL_BYTES) and TOP_BITS == 6 * 32 + 12      # canonical: limb 6 >> 12 == 0
    assert VERIFY_BLOCK_CAP == 2338 and CLAIM_C == 570200
    bits = 8 * (CHAIN_BYTES + MERKLE_BYTES) + ALL_MID_BITS + 129 + 72 + N_SYMS * math.log2(SYM_RADIX) + math.log2(CTR_HI_RADIX)
    assert bits <= 8 * SIG_BYTES, bits
    return bits


if __name__ == "__main__":
    b = check()
    print(f"params: S {SIG_BYTES}, middle bits {ALL_MID_BITS} ({8 * MID_BYTES} in {MID_BYTES} bytes, {REM_MID_BITS} in the top), "
          f"TOP_BITS {TOP_BITS}, tail at {TAIL_AT} ({TAIL_BYTES} B), {b:.2f} of {8 * SIG_BYTES} bits, "
          f"layers {[(x['L'], x['w'], x['s'], x['P']) for x in LAYERS]}, caps {[c >> 18 for c in CTR_CAPS]} x 2^18, "
          f"dense_eval at sign {DENSE_WORD['sign']} / verify {DENSE_WORD['verify']}, C {CLAIM_C}, verify cap {VERIFY_BLOCK_CAP}")
