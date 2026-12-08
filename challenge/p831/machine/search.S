# Shared by keygen and sign. Both accepted leaf helpers preserve a4..a7 and t3..t6.
# All Merkle labels fit in 128 bits. Their third NodeAt word already equals zero.
search:
    lui t3, 0x50
    addi a4, zero, 0
    addi a7, zero, 0
    lbu t6, 64(t3)              # L mod 256
    lbu t0, 96(t3)              # Y_0, two joins already in the ordinary heap
    beq t0, t6, selected
    ld t5, 480(t3)              # D.lo, immutable until commit
    addi t4, zero, 1
trial:
    lui a0, 0x60033
    addi a0, a0, 512            # packHdr0 0 2 3 3 6 0 0
    addi a1, zero, 0
    ld a2, 448(t3)              # slot 14, left
    ld a3, 456(t3)
    xor a5, t5, t4              # slot 15 XOR t, right
    ld a6, 488(t3)
    jal ra, hash_merge_m
    jal ra, hout_nodem
    addi a5, a0, 0              # keep P_t in a5/a6 across both following calls
    addi a6, a1, 0
    lui a0, 0x70013
    addi a0, a0, 512            # packHdr0 0 2 3 1 7 0 0
    addi a1, zero, 0
    ld a2, 192(t3)              # slot 6, left
    ld a3, 200(t3)
    jal ra, hash_merge_m
    jal ra, hout_nodem
    andi t0, a0, 255
    beq t0, t6, commit
    addi t4, t4, 1
    srli t0, t4, 15
    beq t0, zero, trial
