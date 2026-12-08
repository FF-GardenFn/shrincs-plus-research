.if full
.org 0x10f8
    addi a3, zero, 418
.org 0x175c
    addi a5, a5, -240
.org 0x1764
    addi a6, a6, -568
.org 0x1768
    addi a7, zero, 419
.org 0x185c
    addi t1, zero, 838
.else
.org 0x185c
    jal zero, rank_table
.endif
