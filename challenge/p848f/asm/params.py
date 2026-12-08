"""The one parameter record of the 2,848-byte dense images on pull request 496's tree K (submission ecf9306b).

Every script of this directory reads its numbers here. Authority: CH/p848/PORT.md (design freeze; the label widths
are frozen by the lead) and CH/p848/PORTMAP-496.md. TEXT ONLY for K's code until 496 is merged: our own tables and
our own routine may be run, nothing of K's images.

    python3 -B params.py        prints the record and checks its arithmetic
"""
import math

# K's layers (L, w, target sum), unchanged; P = the dense label width per layer: FROZEN by the lead at 14:40Z as
# 14, 15, 15, 14 (sum 58: the 24 leftover middle bits and K's whole top field stay as they are). Only the legacy rows
# (T*C, P) and the wire depend on P; the tables do not.
LAYERS = [dict(L=23, w=36, s=446, P=14), dict(L=22, w=42, s=494, P=15),
          dict(L=21, w=51, s=588, P=15), dict(L=20, w=69, s=847, P=14)]
BASE_P = [13, 13, 13, 11]                           # K's htP
import os
if os.environ.get("P848_WIDTHS"):                    # test override, e.g. P848_WIDTHS=14,15,15,14
    for _l, _p in enumerate(os.environ["P848_WIDTHS"].split(",")):
        LAYERS[_l]["P"] = int(_p)
# the digest parse (K's packNodeM (loNodeM x)): X = w0 + 2^64 (w1 mod 2^58 + d 2^58),
# d = ((w2 mod 35) + 16 (w3 mod 35)) mod 35
DIGEST_RADIX, DIGEST_HI_BITS = 35, 58
DOMAIN = DIGEST_RADIX << (64 + DIGEST_HI_BITS)      # 35 * 2^122
HEAVY = 11 << 122                                   # 2^128 = 35 * QUINT_PAIR_NZ + 11: the heavy values X < 11 * 2^122
SIG_BYTES = 2848
N_CHAIN, N_MERKLE = 136, 41
GC_BITS = 16
CHAIN_BYTES, MERKLE_BYTES = 2040, 564               # 0..2039, 2040..2603
MID_AT, MID_BYTES = 2604, 100
ALL_MID_BITS = N_CHAIN * 3 + 36 * 10 + sum(26 - p["P"] for p in LAYERS) + (26 - GC_BITS)
REM_MID_BITS = ALL_MID_BITS - 8 * MID_BYTES
TAIL_AT, TAIL_BYTES, N_DIGITS = 2704, 144, 177
TOP_BITS = REM_MID_BITS + 129 + 23 + 23 + 23 + 22
TAIL_LIMIT = DIGEST_RADIX ** N_DIGITS << TOP_BITS
SIG_ADDR = 80
LEGACY_BASE, LEGACY_BYTES, STACK_ROOM = 0xFFFB50, 1200, 256
FOLD_STRIDE = 32                                     # four 64-bit words per count descriptor
BASE_WORDS = {"keygen": 211, "sign": 1665, "verify": 1211}
BASE_A, BASE_S, BASE_C = 14748, 2849, 569800
CLAIM_C = 200 * SIG_BYTES                           # 569,600
VERIFY_BLOCK_CAP = 4121 * SIG_BYTES // 5024         # 2,336


def gate(l, C):
    """The freeze's gate: T C < 35 * 2^122 on every layer (the lower bound 11 * 2^122 is no longer required; it fails
    on layer 0 at width 14)."""
    T = 1 << LAYERS[l]["P"]
    return T * C < DOMAIN


def check():
    assert all(14 <= p["P"] <= 16 for p in LAYERS) and REM_MID_BITS == 24 and TOP_BITS == 244
    assert CHAIN_BYTES + MERKLE_BYTES == MID_AT and MID_AT + MID_BYTES == TAIL_AT and TAIL_AT + TAIL_BYTES == SIG_BYTES
    assert N_CHAIN * 120 == 8 * CHAIN_BYTES and 36 * 112 + 5 * 96 == 8 * MERKLE_BYTES
    assert 0 <= REM_MID_BITS and TAIL_LIMIT <= 2 ** (8 * TAIL_BYTES), (REM_MID_BITS, math.log2(TAIL_LIMIT))
    assert VERIFY_BLOCK_CAP == 2336 and CLAIM_C == 569600
    assert DOMAIN == 35 << 122 and (1 << 128) % 35 == 11


if __name__ == "__main__":
    check()
    print(f"params: S {SIG_BYTES}, P {[p['P'] for p in LAYERS]}, middle bits {ALL_MID_BITS} (REM {REM_MID_BITS}), "
          f"TOP_BITS {TOP_BITS}, tail {TAIL_AT}..{TAIL_AT + TAIL_BYTES - 1} (limit 2^{math.log2(TAIL_LIMIT):.2f}), "
          f"legacy {LEGACY_BYTES} B at {LEGACY_BASE:#x}, C {CLAIM_C}, verify cap {VERIFY_BLOCK_CAP}")
