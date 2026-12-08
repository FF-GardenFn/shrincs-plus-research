# dense_eval: the folded count decoder, appended after the existing code of the 2,848-byte
# sign and verify images (the same words in both: position independent, absolute addresses by lui/addi).
# Entered by `jal zero, dense_eval` from the old wots_eval_digest entry word, so ra is the caller's.
#
# In:  a0 = layer l (0..3), a1 = signer flag (nonzero: the label must equal a2), a2 = target.
#      Reads HOUT [0x1040, 0x1060), the layer row R = 0xfffb50 + 128 l (+16 L, +32/+40 T*C low/high,
#      +48 count base, +56 split base, +64 descriptor stride, +72 u0 | m << 32, +80 s, +88 P) and the tables.
# Out: valid: a0 = 1, a1 = label = (X - 1) mod 2^P, digit d[c] at 0x1500 + 8 c for c < L.
#      invalid (or label != a2 when a1 != 0): a0 = 0, a1 = 0, nothing written.
# Clobbers t0..t6, a0, a1, a3..a7 (as the leader's routine); keeps a2, ra, sp, gp, tp, s0..s11; no stack.
# Writes only [0x1500, 0x1500 + 8 L). X = w0 + 2^64 (w1 mod 2^58 + d 2^58), d = ((w2 mod 35) + 16 (w3 mod 35)) mod 35 (K).
dense_eval:
    lui t0, 0x1                     # t0 = 0x1000
    ld t3, 64(t0)                   # w0 of HOUT
    ld t4, 72(t0)                   # w1
    slli t4, t4, 6
    srli t4, t4, 6                  # w1 mod 2^58
    ld t1, 80(t0)                   # w2
    ld t2, 88(t0)                   # w3
    addi t5, zero, 35
    remu t1, t1, t5
    remu t2, t2, t5
    slli t2, t2, 4
    add t1, t1, t2
    remu t1, t1, t5                 # d = ((w2 mod 35) + 16 (w3 mod 35)) mod 35
    slli t1, t1, 58
    or t4, t4, t1                   # X = t3 + 2^64 t4 (K's digest parse, X < 35 * 2^122)
    sltiu t1, t3, 1                 # borrow
    addi t3, t3, -1
    sub t4, t4, t1                  # (t3, t4) = X - 1; X = 0 gives 2^128 - 1
    lui t0, 0x1000
    addi t0, t0, -1200              # 0xfffb50: K's layer rows
    slli t1, a0, 7
    add t0, t0, t1                  # t0 = layer row
    ld t1, 40(t0)                   # T*C high
    bltu t4, t1, dn_inrange
    bne t4, t1, dn_fail
    ld t2, 32(t0)                   # T*C low
    bgeu t3, t2, dn_fail            # invalid: X - 1 >= T*C
dn_inrange:
    ld t5, 88(t0)                   # P
    addi t6, zero, 1
    sll t6, t6, t5
    addi t6, t6, -1                 # T - 1
    and t6, t3, t6                  # label
    beq a1, zero, dn_rank
    bne t6, a2, dn_fail             # signer: not the target
dn_rank:
    addi a1, t6, 0                  # a1 = label
    srl t3, t3, t5
    addi t1, zero, 64
    sub t1, t1, t5
    sll t2, t4, t1
    or t3, t3, t2
    srl t4, t4, t5                  # (t3, t4) = rank r = (X - 1) div T
    ld a3, 56(t0)                   # split base
    lwu a5, 76(t0)                  # m
    addi a4, zero, 0                # lo
    addi a5, a5, -1                 # hi = m - 1; the first k with r < H[k] lies in [lo, hi]
dn_bs:
    bgeu a4, a5, dn_bs_done
    add t1, a4, a5
    srli t1, t1, 1                  # mid
    slli t2, t1, 4
    add t2, a3, t2
    ld t5, 8(t2)                    # H[mid] high
    bltu t4, t5, dn_bs_lt
    bne t4, t5, dn_bs_ge
    ld t5, 0(t2)                    # H[mid] low
    bltu t3, t5, dn_bs_lt
dn_bs_ge:
    addi a4, t1, 1
    jal zero, dn_bs
dn_bs_lt:
    addi a5, t1, 0
    jal zero, dn_bs
dn_bs_done:
    beq a4, zero, dn_split
    slli t2, a4, 4
    add t2, a3, t2
    ld t5, -16(t2)                  # H[k - 1] low
    ld t6, -8(t2)                   # H[k - 1] high
    sltu t1, t3, t5
    sub t3, t3, t5
    sub t4, t4, t6
    sub t4, t4, t1                  # (t3, t4) = r - H[k - 1]
dn_split:
    lwu t1, 72(t0)                  # u0
    add a4, a4, t1                  # a4 = u, the left-half sum
    ld a6, 80(t0)                   # s
    sub a6, a6, a4                  # a6 = s - u
    ld a7, 16(t0)                   # L
    srli a5, a7, 1                  # a = L / 2
    sub a7, a7, a5                  # b = L - a
    ld t2, 64(t0)                   # descriptor stride
    ld t0, 48(t0)                   # count base (t0 from here on)
    mul t1, a7, t2
    add t1, t0, t1
    slli t5, a6, 3
    add t1, t1, t5
    jal zero, dn_bcount             # folded divisor row
dn_counted:
    addi t1, zero, 64               # restoring division of (t3, t4) by t5 (t4 < t5 < 2^63)
dn_div:
    srli t6, t3, 63
    slli t3, t3, 1
    slli t4, t4, 1
    or t4, t4, t6
    bltu t4, t5, dn_div_next
    sub t4, t4, t5
    ori t3, t3, 1
dn_div_next:
    addi t1, t1, -1
    bne t1, zero, dn_div            # t3 = left rank, t4 = right rank
    slli a0, a7, 32
    or a0, a0, a6                   # a0 = b << 32 | (s - u): the right half, kept
    addi a6, t4, 0                  # a6 = right rank
    addi a3, t3, 0                  # left: rank a3, sum a4 = u, length a5 = a
    lui a7, 0x1
    addi a7, a7, 1280               # digit pointer 0x1500
    jal t3, dn_half
    addi a3, a6, 0                  # right: rank, sum s - u, length b
    slli a4, a0, 32
    srli a4, a4, 32
    srli a5, a0, 32
    jal t3, dn_half
    addi a0, zero, 1
    jalr zero, 0(ra)
dn_fail:
    addi a0, zero, 0
    addi a1, zero, 0
    jalr zero, 0(ra)
# One half (lexicographic, first digit most significant): rank a3, sum a4, length a5 >= 1, digit pointer a7;
# t0 count base, t2 descriptor stride; returns through t3. Digit by digit: try d = 0, 1, .. and subtract
# n(length - 1, sum - d) until the rank is below it; the last digit is the remaining sum.
dn_half:
    addi a5, a5, -1
    mul t1, a5, t2
    add t1, t0, t1                  # row a5 = length - 1
dn_pos:
    beq a5, zero, dn_last
    slli t4, a4, 3
    add t4, t1, t4                  # virtual pointer at column sum
    addi t5, zero, 0                # d = 0
dn_probe:
    jal zero, dn_pcount             # folded digit row
dn_test:
    bltu a3, t6, dn_take
    sub a3, a3, t6
    addi t5, t5, 1
    addi t4, t4, -8
    jal zero, dn_probe
dn_take:
    sd t5, 0(a7)
    addi a7, a7, 8
    sub a4, a4, t5
    sub t1, t1, t2
    addi a5, a5, -1
    jal zero, dn_pos
dn_last:
    sd a4, 0(a7)
    addi a7, a7, 8
    jalr zero, 0(t3)

# The divisor is positive, so its column is supported.
dn_bcount:
    slli  t6, a6, 3
    sub   t6, t1, t6
    ld    t5, -24(t6)
    bltu  t5, t1, dn_bmirror
    ld    t5, -16(t6)
    add   t5, t5, t1
    ld    t5, 0(t5)
    jal   zero, dn_counted
dn_bmirror:
    ld    t5, -8(t6)
    sub   t5, t5, t1
    ld    t5, 0(t5)
    jal   zero, dn_counted

# Digit probe: preserve t1, t4, t5 and the half return address t3.
dn_pcount:
    ld    t6, -32(t1)
    bltu  t6, t4, dn_pzero
    ld    t6, -24(t1)
    bltu  t6, t4, dn_pmirror
    ld    t6, -16(t1)
    add   t6, t6, t4
    ld    t6, 0(t6)
    jal   zero, dn_test
dn_pmirror:
    ld    t6, -8(t1)
    sub   t6, t6, t4
    ld    t6, 0(t6)
    jal   zero, dn_test
dn_pzero:
    addi  t6, zero, 0
    jal   zero, dn_test
