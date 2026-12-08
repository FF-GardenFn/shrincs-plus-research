# Locations here and in the other .S files are byte PCs, including the 0x1000 origin.
.org 0x1004
    jal zero, build_search

.org image_end
build_search:
    addi a0, zero, 0            # always take the ordinary build's NO-root return
    jal ra, build_l3_heap
#include "search.S"
exhausted:
    addi a0, zero, 1            # t0 = 32768 >> 15 = HALT
    jal zero, kg_halt
#include "commit.S"
selected:
    lui a0, 0x40002             # zero-extended 0x80003200, not sign-extended LUI
    addi a0, a0, -1792
    slli a0, a0, 1
    addi a1, zero, 0
    ld a2, 64(t3)
    ld a3, 72(t3)
    ld a5, 96(t3)
    ld a6, 104(t3)
    jal ra, hash_merge_m        # retain RAW HOUT, no hout_nodem
    jal zero, after_build       # accepted PK copy and success HALT
