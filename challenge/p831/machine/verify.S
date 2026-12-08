.org 0x1000
    jal ra, expand              # preserve return PC 0x1004 for unpack_sig
.org 0x1078
    jal zero, vf_bgs_call       # carry already at POS+40; no early range rejection

# Re-enter this old vf_start block ONLY from the layer-3, k=8 helper.
restore_product:
    ld t1, -688(t0)             # CARRY_REM.lo relative to AUTH_TOP (t0)
    or t1, t1, t4               # q0 low byte is zero; q0 | d = q0 + d
    ld t2, -680(t0)
# 0x1088..0x10a0: accepted T load and full two-limb multiply, unchanged
.org 0x10a4
    add t4, t4, a1              # add r and propagate unsigned carry
    sltu t6, t4, a1
# 0x10ac..0x10b4: accepted high-word add, shift by 56 and constant 167
.org 0x10b8
    bltu t6, t1, vf_store_top
    jal zero, hv_fail           # ordinary ht_verify failure/restore, then vf_fail
vf_store_top:
    sd zero, 16(t0)
# 0x10c4, 0x10c8: accepted stores of t4,t5 at AUTH_TOP, AUTH_TOP+8
.org 0x10cc
    jal zero, hv_sib_ready      # original order selection and final hash
.org 0x2768
    jal zero, restore_byte      # t0 = 0x1340, s4:s5:s6 = current half

.org image_end
expand:
    lui t0, 1
    addi t0, t0, -1185          # 80 + 2831, last WIDE destination
    addi t1, t0, -266           # hole = 80 + 2565
expand_byte:
    lbu t2, -1(t0)
    sb t2, 0(t0)
    addi t0, t0, -1
    bne t0, t1, expand_byte
    sb zero, 0(t0)
    jal zero, unpack_sig

restore_byte:
    ld a1, -568(t0)             # r = *(0x1108) from DigestInMem.carry
    sub t4, s4, a1
    addi t5, zero, 99
    mul t4, t4, t5
    andi t4, t4, 255
    jal zero, restore_product
