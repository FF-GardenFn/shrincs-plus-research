"""The one parameter record of the 2,852-byte port (CH/p852/PORT.md section 2). Everything generated in this
directory (tables, the patched sources, the images, LAYOUT.md, the Lean files) reads its numbers from here: a change
of a number is a regeneration (tables.py, mk_src.py, build_f5d.py, emit_lean.py), never a rewrite.

Base: N, the accepted 2,854 leader (organizer master 895cd3c650af), images read by extract.py.
"""

# Hypertree layers: (L, w) are N's; target sums 508, 508, 622, 834 (N: 507, 507, 622, 834), PROVISIONAL until lane
# f-compl confirms; dense label width P (T = 2^P).
LAYERS = [
    dict(L=22, w=43, s=508, P=15),
    dict(L=22, w=43, s=508, P=15),
    dict(L=21, w=53, s=622, P=15),
    dict(L=20, w=69, s=834, P=15),
]

# Wire, 2,852 bytes (PORT.md section 2).
SIG_BYTES = 2852
N_CHAIN = 135                       # chain lows, bytes 0..2024 (15 bytes each)
N_MERKLE = 42
CARRIED_P = {5: 15, 15: 15, 25: 15, 34: 15}   # auth[l][0] slots: low P bits omitted, 96 transmitted, 29 - P middle
GC_SLOT, GC_BITS = 41, 16                      # N's gate-carried slot (auth[3][7]); unchanged
CHAIN_BYTES = 2025
MERKLE_BYTES = 578                  # bytes 2025..2602
MID_BYTES = 169                     # bytes 2603..2771: the low 1,352 of the 1,360 middle bits
REM_MID_BITS = 8
TAIL_AT = 2772                      # bytes 2772..2851, 640 bits
N_QUINTS = 178
TOP_FIELDS = [("remMid", REM_MID_BITS), ("salt", 129), ("ctr0", 23), ("ctr1", 23), ("ctr2Lo", 20), ("ctr3", 22)]
TOP_BITS = sum(b for _, b in TOP_FIELDS)        # 225
TAIL_LIMIT = 5 ** N_QUINTS << TOP_BITS          # reject tail >= this

# Machine (as last night: tables, pad, stack room, then N's 848 data bytes at their present address).
LEGACY_BASE = 0xFFFCB0
LEGACY_BYTES = 848
STACK_ROOM = 4096
SIG_ADDR = 80                        # claim.json layout: the signature at 80

# Claim.
CLAIM_C = 200 * SIG_BYTES            # 570,400
VERIFY_BLOCK_CAP = 4121 * SIG_BYTES // 5024     # 2,339


def top_offsets():
    """Field -> (offset, width) inside the top integer, low first."""
    out, at = {}, 0
    for name, width in TOP_FIELDS:
        out[name] = (at, width)
        at += width
    return out


def check():
    assert CHAIN_BYTES == 15 * N_CHAIN
    lows = sum(96 if (j in CARRIED_P or j == GC_SLOT) else 112 for j in range(N_MERKLE))
    assert lows == 8 * MERKLE_BYTES, lows
    mids = 6 * N_CHAIN + sum((29 - CARRIED_P[j]) if j in CARRIED_P else (29 - GC_BITS) if j == GC_SLOT else 13
                             for j in range(N_MERKLE))
    assert mids == 8 * MID_BYTES + REM_MID_BITS, mids
    assert CHAIN_BYTES + MERKLE_BYTES + MID_BYTES == TAIL_AT and TAIL_AT + 80 == SIG_BYTES
    assert TOP_BITS == 225 and TAIL_LIMIT < 1 << 640
    assert VERIFY_BLOCK_CAP == 2339 and CLAIM_C == 570400
    return mids


if __name__ == "__main__":
    print(f"params: S {SIG_BYTES}, middle bits {check()}, top {TOP_BITS} bits, tail at {TAIL_AT}, layers "
          + ", ".join(f"({p['L']},{p['w']},{p['s']},P{p['P']})" for p in LAYERS))
