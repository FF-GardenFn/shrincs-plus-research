.org 0x1004
    jal zero, build_search
.org 0x12c8
    jal zero, pack_compact

.org image_end
build_search:
    jal ra, build_l3_heap       # sg_start already set a0 = 0
#include "search.S"
exhausted:
    jal zero, sg_fail           # terminal failure, outside the salt/attempt loop
#include "commit.S"
selected:
    jal zero, after_build       # accepted divmods of heap[2], heap[3]

pack_compact:
    jal ra, pack_sig
compact:
    lui t0, 1
    addi t0, t0, -1451          # 80 + 2565
    addi t1, t0, 266
compact_byte:
    lbu t2, 1(t0)
    sb t2, 0(t0)
    addi t0, t0, 1
    bne t0, t1, compact_byte
    jal zero, sg_ok             # readOutput reads exactly 2831 bytes
