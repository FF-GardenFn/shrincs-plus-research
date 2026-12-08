.org 0x1004
    jal zero, build_search
.org 0x12c8
    jal zero, finish_attempt
.org 0x2b58
    jal zero, retain_right
.org 0x2f50
    jal zero, lower_search
#include "rank_sign.S"

.org image_end
build_search:
    jal ra, build_l3_heap
top_search:
    lui t3, 0x50
    addi a4, zero, 0
    addi a7, zero, 0
    ld a0, 64(t3)
    ld a1, 72(t3)
    jal ra, mod161
    addi t6, t0, 0
    ld a0, 96(t3)
    ld a1, 104(t3)
    jal ra, mod161
    beq t0, t6, selected
    ld t5, 480(t3)
    addi t4, zero, 1
top_trial:
    lui a0, 0x60033
    addi a0, a0, 512
    addi a1, zero, 0
    ld a2, 448(t3)
    ld a3, 456(t3)
    xor a5, t5, t4
    ld a6, 488(t3)
    jal ra, hash_merge_m
    jal ra, hout_nodem
    addi a5, a0, 0
    addi a6, a1, 0
    lui a0, 0x70013
    addi a0, a0, 512
    addi a1, zero, 0
    ld a2, 192(t3)
    ld a3, 200(t3)
    jal ra, hash_merge_m
    jal ra, hout_nodem
    jal ra, mod161
    beq t0, t6, top_commit
    addi t4, t4, 1
    srli t0, t4, 15
    beq t0, zero, top_trial
    jal zero, sg_fail
top_commit:
    xor t5, t5, t4
    sd t5, 480(t3)
    sd a5, 224(t3)
    sd a6, 232(t3)
    sd a0, 96(t3)
    sd a1, 104(t3)
selected:
    jal zero, after_build
mod161:
    addi t2, zero, 161
    remu t0, a0, t2
    remu t1, a1, t2
    addi a3, zero, 121
    mul t1, t1, a3
    add t0, t0, t1
    remu t0, t0, t2
    jalr zero, 0(ra)

# Runs after HOUT projection. The incoming right operand survives in a5:a6.
# The high-bit copy of the left child at +48 is dead; never touch saved registers.
retain_right:
    sd a5, 48(sp)
    sd a6, 56(sp)
    ld ra, 0(sp)
    jal zero, subtree_ep
lower_search:
    addi t0, zero, NSEARCH
    bgeu s4, t0, lower_return
    lbu t6, 104(sp)
    andi t0, a0, 255
    beq t0, t6, lower_return
    addi t4, zero, 1
    addi a4, zero, 0
    addi a7, zero, 0
lower_trial:
    addi t3, sp, -256
    addi t5, zero, 5
    ld a5, 48(t3)
    xor a5, a5, t4
    ld a6, 56(t3)
lower_join:
    sd a5, 0(t3)                # candidate at height t5, retry scratch only
    sd a6, 8(t3)
    ld a2, 32(t3)
    ld a3, 40(t3)
    addi a0, zero, 512
    srl a0, a0, t5
    addi a0, a0, -1
    slli a0, a0, 16
    slli t0, t5, 28
    or a0, a0, t0
    slli t0, s4, 12
    or a0, a0, t0
    ori a0, a0, 512
    addi a1, s5, 0
    jal ra, hash_merge_m
    jal ra, hout_nodem
    addi a5, a0, 0
    addi a6, a1, 0
    addi t3, t3, 64
    addi t5, t5, 1
    bne t3, sp, lower_join
    andi t0, a0, 255
    beq t0, t6, lower_hit
    addi t4, t4, 1
    srli t0, t4, 15
    beq t0, zero, lower_trial
lower_exhausted:
    addi a0, zero, -2           # unwind ht_sign normally; bypass retry and pack
    jal zero, hs_ret
lower_hit:
    bltu s6, s2, lower_return   # old caller puts Y in auth[9] for a left opening
    addi t0, zero, 8
    addi t1, zero, 768
    addi t2, sp, -64
lower_height:
    bltu s6, t1, lower_patch
    addi t0, t0, -1
    addi t2, t2, -64
    addi t1, t1, 1024
    srli t1, t1, 1
    jal zero, lower_height
lower_patch:
    lui t1, 0x5c
    addi t1, t1, 1536
    slli t0, t0, 5
    add t1, t1, t0
    ld t0, 0(t2)
    sd t0, 0(t1)
    ld t0, 8(t2)
    sd t0, 8(t1)               # the slot already holds a Merkle node (bit 128 zero)
lower_return:
    sd a0, 128(sp)
    jal zero, right_hi

finish_attempt:
    addi t0, a0, 1
    beq t0, zero, pack_compact
    jal zero, sg_fail
pack_compact:
    lui t5, 1
    ld a0, 144(t5)
    ld a1, 152(t5)
    addi a2, zero, 161
    jal ra, divmod_128_64
    srli t0, a0, 56
    slli a1, a1, 8
    or a1, a1, t0
    slli a0, a0, 8
    sd a0, 144(t5)
    sd a1, 152(t5)
    jal ra, pack_sig
compact:
    lui t0, 1
    addi t0, t0, -1826          # destination 80+2190
.if full
    addi t1, t0, 134
compact1:
    lbu t2, 1(t0)
    sb t2, 0(t0)
    addi t0, t0, 1
    bne t0, t1, compact1
    addi t1, t0, 239
compact2:
    lbu t2, 2(t0)
    sb t2, 0(t0)
    addi t0, t0, 1
    bne t0, t1, compact2
.else
    addi t1, t0, 374
compact1:
    lbu t2, 1(t0)
    sb t2, 0(t0)
    addi t0, t0, 1
    bne t0, t1, compact1
.endif
    addi t1, t0, 259
compact3:
    lbu t2, NHOLES(t0)
    sb t2, 0(t0)
    addi t0, t0, 1
    bne t0, t1, compact3
    jal zero, sg_ok
#include "mixed_tail.S"
