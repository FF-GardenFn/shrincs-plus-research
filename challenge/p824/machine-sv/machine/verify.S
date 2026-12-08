.org 0x1000
    jal ra, expand
.org 0x1078
    jal zero, vf_bgs_call
restore_add:
    add t1, t1, t4
    sltu t5, t1, t4
    add t2, t2, t5
.org 0x10a4
    add t4, t4, a1
    sltu t6, t4, a1
.org 0x10b8
    bltu t6, t1, vf_store_top
    jal zero, hv_fail
vf_store_top:
    sd zero, 16(t0)
.org 0x10cc
    jal zero, hv_sib_ready
.org 0x2768
    jal zero, restore_top
.org 0x2818
    jal zero, restore_lower
#include "rank_verify.S"
.org image_end
expand:
    lui t0, 1
    addi t0, t0, -1192         # last wide byte: 80+2824
    addi t1, t0, -259
expand3:
    lbu t2, -NHOLES(t0)
    sb t2, 0(t0)
    addi t0, t0, -1
    bne t0, t1, expand3
    sb zero, 0(t0)
    addi t0, t0, -1
.if full
    addi t1, t0, -239
expand2:
    lbu t2, -2(t0)
    sb t2, 0(t0)
    addi t0, t0, -1
    bne t0, t1, expand2
    sb zero, 0(t0)
    addi t0, t0, -1
    addi t1, t0, -134
.else
    addi t1, t0, -374
.endif
expand1:
    lbu t2, -1(t0)
    sb t2, 0(t0)
    addi t0, t0, -1
    bne t0, t1, expand1
    sb zero, 0(t0)
    jal zero, unpack_sig
restore_lower:
    ld t1, 0(t0)
    addi t2, zero, NSEARCH
    bgeu s0, t2, lower_ready
    andi t2, s4, 255
    or t1, t1, t2              # decode of expand guarantees the byte is zero
lower_ready:
    jal zero, travel_hi
restore_top:
    ld a1, -568(t0)            # decode_hmsg_fields saved the message residue at 1108
    addi a2, zero, 161
    remu t4, s4, a2
    remu t5, s5, a2
    addi t6, zero, 121
    mul t5, t5, t6
    add t4, t4, t5
    remu t5, a1, a2
    addi t4, t4, 161
    sub t4, t4, t5
    addi t5, zero, 22
    mul t4, t4, t5
    remu t4, t4, a2
    ld t1, -688(t0)            # Wide representation z = 256*q'
    ld t2, -680(t0)
    srli t1, t1, 8
    slli t6, t2, 56
    or t1, t1, t6
    srli t2, t2, 8
    mulhu t5, t1, a2
    mul t1, t1, a2
    mul t2, t2, a2
    add t2, t2, t5
    jal zero, restore_add
#include "mixed_tail.S"
