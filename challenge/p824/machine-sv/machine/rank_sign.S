.if full
.org 0x1064
    addi a3, zero, 418
.org 0x1e18
    addi a5, a5, -240
.org 0x1e20
    addi a6, a6, -568
.org 0x1e24
    addi a7, zero, 419
.org 0x1f18
    addi t1, zero, 838
.else
.org 0x1f18
    jal zero, rank_table
.endif
