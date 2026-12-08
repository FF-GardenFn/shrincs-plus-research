.if mixed
# Runtime CUM_A is the original V=419 table; DP_A was built through sum 419.
# The embedded table for sum 418 ends immediately before the live metadata.
rank_table:
    addi t1, zero, 840
    lui t2, 0x40
    addi t3, zero, 3
    beq a0, t3, rank_ready
    addi t1, zero, 838
    lui t2, TABLE_HI
    addi t2, t2, TABLE_LO
rank_ready:
    jal zero, uwm_bsearch
.endif
