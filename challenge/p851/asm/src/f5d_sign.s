# sign: the 2851-byte dense image's signCode: 483's src/f5_sign.s with the dense patch (mk_src.py, from params.py);
# lines marked PATCH changed; build_f5d.py appends src/f5d_dense.s.
# images/f5_sign.code; labels from AutoLayout.lean where they exist, else <label>__<words after it>.
# Assemble with build.py (rv.py syntax: one word per line, loads/stores `op r, imm(base)`).
start:
    jal ra, sg_entry_shim               #    0 0x01000  PATCH: entry: through the sp shim, which tail-jumps to gc_tb (ra = 0x1004 as in the base) (was `jal ra, gc_tb`)
start__1:
    addi t1, zero, 2                    #    1 0x01004
    sd t1, 0(t0)                        #    2 0x01008
    sd zero, 8(t0)                      #    3 0x0100c
    ld t1, 16(zero)                     #    4 0x01010
    ld t2, 24(zero)                     #    5 0x01014
    sd t1, 16(t0)                       #    6 0x01018
    sd t2, 24(t0)                       #    7 0x0101c
    ld t1, 48(zero)                     #    8 0x01020
    sd t1, 32(t0)                       #    9 0x01024
    ld t1, 56(zero)                     #   10 0x01028
    sd t1, 40(t0)                       #   11 0x0102c
    ld t1, 64(zero)                     #   12 0x01030
    sd t1, 48(t0)                       #   13 0x01034
    ld t1, 72(zero)                     #   14 0x01038
    sd t1, 56(t0)                       #   15 0x0103c
    addi t0, zero, 0                    #   16 0x01040
    lui a0, 0x1                         #   17 0x01044
    addi a1, zero, 64                   #   18 0x01048
    lui a2, 0x1                         #   19 0x0104c
    addi a2, a2, 64                     #   20 0x01050
    ecall                               #   21 0x01054
    lui t0, 0x1                         #   22 0x01058
    addi t0, t0, 64                     #   23 0x0105c
    ld s0, 0(t0)                        #   24 0x01060
    ld s1, 8(t0)                        #   25 0x01064
    ld s2, 16(t0)                       #   26 0x01068
    andi s2, s2, 1                      #   27 0x0106c
    lui t0, 0x1                         #   28 0x01070
    slli t1, s2, 8                      #   29 0x01074
    ori t1, t1, 3                       #   30 0x01078
    sd t1, 0(t0)                        #   31 0x0107c
    sd zero, 8(t0)                      #   32 0x01080
    sd s1, 24(t0)                       #   33 0x01084
    addi s3, zero, 0                    #   34 0x01088
    lui s4, 0x2000                      #   35 0x0108c
sg_fts_loop:
    xor t1, s0, s3                      #   36 0x01090
    lui t0, 0x1                         #   37 0x01094
    sd t1, 16(t0)                       #   38 0x01098
    addi t0, zero, 0                    #   39 0x0109c
    lui a0, 0x1                         #   40 0x010a0
    addi a1, zero, 64                   #   41 0x010a4
    lui a2, 0x1                         #   42 0x010a8
    addi a2, a2, 96                     #   43 0x010ac
    ecall                               #   44 0x010b0
    jal ra, gc_gx                       #   45 0x010b4
    bne a0, zero, sg_fts_ok             #   46 0x010b8
    addi s3, s3, 1                      #   47 0x010bc
    bltu s3, s4, sg_fts_loop            #   48 0x010c0
    jal zero, sg_fail                   #   49 0x010c4
sg_fts_ok:
    xor t1, s0, s3                      #   50 0x010c8
    lui t0, 0x1                         #   51 0x010cc
    addi t0, t0, 160                    #   52 0x010d0
    sd t1, 0(t0)                        #   53 0x010d4
    sd s1, 8(t0)                        #   54 0x010d8
    sd s2, 16(t0)                       #   55 0x010dc
    jal ra, decode_hmsg                 #   56 0x010e0
    jal ra, bgs_sign                    #   57 0x010e4
    jal ra, ht_sign                     #   58 0x010e8
    bne a0, zero, sg_fail               #   59 0x010ec
    jal ra, pack_sig2                   #   60 0x010f0
    addi t0, zero, 1                    #   61 0x010f4
    addi a0, zero, 0                    #   62 0x010f8
    ecall                               #   63 0x010fc
sg_fail:
    addi t0, zero, 1                    #   64 0x01100
    addi a0, zero, 1                    #   65 0x01104
    ecall                               #   66 0x01108
hout_nodec:
    lui t0, 0x1                         #   67 0x0110c
    ld a0, 64(t0)                       #   68 0x01110
    ld a1, 72(t0)                       #   69 0x01114
    slli a1, a1, 7                      #   70 0x01118
    srli a1, a1, 7                      #   71 0x0111c
    ld t1, 80(t0)                       #   72 0x01120
    addi a2, zero, 155                  #   73 0x01124
    remu t1, t1, a2                     #   74 0x01128
    addi a2, zero, 5                    #   75 0x0112c
    divu t2, t1, a2                     #   76 0x01130
    remu a2, t1, a2                     #   77 0x01134
    slli t2, t2, 57                     #   78 0x01138
    or a1, a1, t2                       #   79 0x0113c
    jalr zero, 0(ra)                    #   80 0x01140
hout_nodem:
    lui t0, 0x1                         #   81 0x01144
    ld a0, 64(t0)                       #   82 0x01148
    ld a1, 72(t0)                       #   83 0x0114c
    slli a1, a1, 8                      #   84 0x01150
    srli a1, a1, 8                      #   85 0x01154
    ld t1, 80(t0)                       #   86 0x01158
    addi a2, zero, 155                  #   87 0x0115c
    remu t1, t1, a2                     #   88 0x01160
    addi a2, zero, 5                    #   89 0x01164
    divu t2, t1, a2                     #   90 0x01168
    remu a2, t1, a2                     #   91 0x0116c
    slli t2, t2, 56                     #   92 0x01170
    or a1, a1, t2                       #   93 0x01174
    jalr zero, 0(ra)                    #   94 0x01178
hash_merge_c:
    lui t1, 0x1                         #   95 0x0117c
    sd a0, 0(t1)                        #   96 0x01180
    sd a1, 8(t1)                        #   97 0x01184
    sd a2, 16(t1)                       #   98 0x01188
    sd a3, 24(t1)                       #   99 0x0118c
    sd a5, 32(t1)                       #  100 0x01190
    sd a6, 40(t1)                       #  101 0x01194
    sd a4, 48(t1)                       #  102 0x01198
    sd a7, 56(t1)                       #  103 0x0119c
    addi t0, zero, 0                    #  104 0x011a0
    addi a0, t1, 0                      #  105 0x011a4
    addi a1, zero, 64                   #  106 0x011a8
    lui a2, 0x1                         #  107 0x011ac
    addi a2, a2, 64                     #  108 0x011b0
    ecall                               #  109 0x011b4
    jalr zero, 0(ra)                    #  110 0x011b8
hash_merge_m:
    lui t1, 0x1                         #  111 0x011bc
    slli t2, a4, 61                     #  112 0x011c0
    or t2, a3, t2                       #  113 0x011c4
    slli t3, a7, 61                     #  114 0x011c8
    or t3, a6, t3                       #  115 0x011cc
    sd a0, 0(t1)                        #  116 0x011d0
    sd a1, 8(t1)                        #  117 0x011d4
    sd a2, 16(t1)                       #  118 0x011d8
    sd t2, 24(t1)                       #  119 0x011dc
    sd a5, 32(t1)                       #  120 0x011e0
    sd t3, 40(t1)                       #  121 0x011e4
    sd zero, 48(t1)                     #  122 0x011e8
    sd zero, 56(t1)                     #  123 0x011ec
    addi t0, zero, 0                    #  124 0x011f0
    addi a0, t1, 0                      #  125 0x011f4
    addi a1, zero, 64                   #  126 0x011f8
    lui a2, 0x1                         #  127 0x011fc
    addi a2, a2, 64                     #  128 0x01200
    ecall                               #  129 0x01204
    jalr zero, 0(ra)                    #  130 0x01208
run_chain_c:
    beq a7, zero, run_chain_c_done      #  131 0x0120c
    addi t3, a0, 0                      #  132 0x01210
    addi t4, a1, 0                      #  133 0x01214
    addi t5, a2, 0                      #  134 0x01218
    lui t6, 0x1                         #  135 0x0121c
    sd a4, 8(t6)                        #  136 0x01220
    sd zero, 32(t6)                     #  137 0x01224
    sd zero, 40(t6)                     #  138 0x01228
    sd zero, 56(t6)                     #  139 0x0122c
run_chain_c_loop:
    sll t1, a6, a5                      #  140 0x01230
    or t1, t1, a3                       #  141 0x01234
    sd t1, 0(t6)                        #  142 0x01238
    sd t3, 16(t6)                       #  143 0x0123c
    sd t4, 24(t6)                       #  144 0x01240
    sd t5, 48(t6)                       #  145 0x01244
    addi t0, zero, 0                    #  146 0x01248
    addi a0, t6, 0                      #  147 0x0124c
    addi a1, zero, 64                   #  148 0x01250
    addi a2, t6, 64                     #  149 0x01254
    ecall                               #  150 0x01258
    ld t3, 0(a2)                        #  151 0x0125c
    ld t4, 8(a2)                        #  152 0x01260
    slli t4, t4, 7                      #  153 0x01264
    srli t4, t4, 7                      #  154 0x01268
    ld t1, 16(a2)                       #  155 0x0126c
    addi t5, zero, 155                  #  156 0x01270
    remu t1, t1, t5                     #  157 0x01274
    addi t5, zero, 5                    #  158 0x01278
    divu t2, t1, t5                     #  159 0x0127c
    remu t5, t1, t5                     #  160 0x01280
    slli t2, t2, 57                     #  161 0x01284
    or t4, t4, t2                       #  162 0x01288
    addi a6, a6, 1                      #  163 0x0128c
    addi a7, a7, -1                     #  164 0x01290
    bne a7, zero, run_chain_c_loop      #  165 0x01294
    addi a0, t3, 0                      #  166 0x01298
    addi a1, t4, 0                      #  167 0x0129c
    addi a2, t5, 0                      #  168 0x012a0
run_chain_c_done:
    jalr zero, 0(ra)                    #  169 0x012a4
unrank_shape:
    lui t0, 0x1000                      #  170 0x012a8
    addi t0, t0, -304                   #  171 0x012ac
    slli t1, a0, 3                      #  172 0x012b0
    add t0, t0, t1                      #  173 0x012b4
    lbu a3, 5(t0)                       #  174 0x012b8
    lbu a4, 6(t0)                       #  175 0x012bc
    lbu t1, 7(t0)                       #  176 0x012c0
    slli t1, t1, 4                      #  177 0x012c4
    lui a5, 0x1000                      #  178 0x012c8
    addi a5, a5, -272                   #  179 0x012cc
    add a5, a5, t1                      #  180 0x012d0
    addi a6, zero, 0                    #  181 0x012d4
unrank_k_loop:
    add t1, t0, a6                      #  182 0x012d8
    lbu t2, 0(t1)                       #  183 0x012dc
    bltu t2, a4, unrank_hi_ok           #  184 0x012e0
    addi t2, a4, 0                      #  185 0x012e4
unrank_hi_ok:
    addi t3, zero, 0                    #  186 0x012e8
    beq t2, zero, unrank_pick_done      #  187 0x012ec
unrank_d_loop:
    sub t4, a4, t3                      #  188 0x012f0
    add t4, a5, t4                      #  189 0x012f4
    lbu t5, 0(t4)                       #  190 0x012f8
    bltu a1, t5, unrank_pick_done       #  191 0x012fc
    sub a1, a1, t5                      #  192 0x01300
    addi t3, t3, 1                      #  193 0x01304
    bltu t3, t2, unrank_d_loop          #  194 0x01308
unrank_pick_done:
    slli t4, a6, 3                      #  195 0x0130c
    add t4, a2, t4                      #  196 0x01310
    sd t3, 0(t4)                        #  197 0x01314
    sub a4, a4, t3                      #  198 0x01318
    addi a5, a5, 16                     #  199 0x0131c
    addi a6, a6, 1                      #  200 0x01320
    bltu a6, a3, unrank_k_loop          #  201 0x01324
    jalr zero, 0(ra)                    #  202 0x01328
check_hmsg:
    lui t0, 0x1                         #  203 0x0132c
    addi t0, t0, 96                     #  204 0x01330
    lui t1, 0x1000                      #  205 0x01334
    addi t1, t1, -336                   #  206 0x01338
    ld t2, 0(t0)                        #  207 0x0133c
    srli t2, t2, 37                     #  208 0x01340
    addi t3, zero, 1671                 #  209 0x01344
    bgeu t2, t3, check_hmsg_fail        #  210 0x01348
    ld t2, 16(t0)                       #  211 0x0134c
    ld t3, 0(t1)                        #  212 0x01350
    bgeu t2, t3, check_hmsg_fail        #  213 0x01354
    ld t2, 24(t0)                       #  214 0x01358
    ld t3, 16(t1)                       #  215 0x0135c
    bgeu t2, t3, check_hmsg_fail        #  216 0x01360
    addi a0, zero, 1                    #  217 0x01364
    jalr zero, 0(ra)                    #  218 0x01368
check_hmsg_fail:
    addi a0, zero, 0                    #  219 0x0136c
    jalr zero, 0(ra)                    #  220 0x01370
decode_hmsg:
    addi sp, sp, -64                    #  221 0x01374
    sd ra, 0(sp)                        #  222 0x01378
    sd s0, 8(sp)                        #  223 0x0137c
    sd s1, 16(sp)                       #  224 0x01380
    sd s2, 24(sp)                       #  225 0x01384
    sd s3, 32(sp)                       #  226 0x01388
    sd s4, 40(sp)                       #  227 0x0138c
    lui t0, 0x1                         #  228 0x01390
    addi t0, t0, 96                     #  229 0x01394
    ld t1, 0(t0)                        #  230 0x01398
    slli t1, t1, 27                     #  231 0x0139c
    srli t1, t1, 27                     #  232 0x013a0
    lui t2, 0x1                         #  233 0x013a4
    addi t2, t2, 256                    #  234 0x013a8
    sd t1, 0(t2)                        #  235 0x013ac
    ld t1, 8(t0)                        #  236 0x013b0
    srli t3, t1, 47                     #  237 0x013b4
    andi t3, t3, 63                     #  238 0x013b8
    sd t3, 8(t2)                        #  239 0x013bc
    lui t4, 0x1                         #  240 0x013c0
    addi t4, t4, 272                    #  241 0x013c4
    lui t5, 0x1                         #  242 0x013c8
    addi t5, t5, 368                    #  243 0x013cc
    sd t3, 0(t5)                        #  244 0x013d0
    addi t6, zero, 0                    #  245 0x013d4
    addi a0, zero, 11                   #  246 0x013d8
dec_edges_loop:
    andi a1, t1, 15                     #  247 0x013dc
    slli a2, t6, 3                      #  248 0x013e0
    add a3, t4, a2                      #  249 0x013e4
    sd a1, 0(a3)                        #  250 0x013e8
    andi t3, t3, 15                     #  251 0x013ec
    slli t3, t3, 4                      #  252 0x013f0
    or t3, t3, a1                       #  253 0x013f4
    add a3, t5, a2                      #  254 0x013f8
    sd t3, 8(a3)                        #  255 0x013fc
    srli t1, t1, 4                      #  256 0x01400
    addi t6, t6, 1                      #  257 0x01404
    bltu t6, a0, dec_edges_loop         #  258 0x01408
    andi a1, t1, 7                      #  259 0x0140c
    sd a1, 88(t4)                       #  260 0x01410
    lui t1, 0x1000                      #  261 0x01414
    addi t1, t1, -336                   #  262 0x01418
    ld s0, 16(t0)                       #  263 0x0141c
    ld t2, 8(t1)                        #  264 0x01420
    remu s0, s0, t2                     #  265 0x01424
    addi t2, zero, 262                  #  266 0x01428
    remu a1, s0, t2                     #  267 0x0142c
    divu s0, s0, t2                     #  268 0x01430
    addi a0, zero, 0                    #  269 0x01434
    lui a2, 0x1                         #  270 0x01438
    addi a2, a2, 512                    #  271 0x0143c
    jal ra, unrank_shape                #  272 0x01440
    addi s1, zero, 1                    #  273 0x01444
    addi s2, zero, 5                    #  274 0x01448
dec_gl_hi_loop:
    addi t2, zero, 145                  #  275 0x0144c
    remu a1, s0, t2                     #  276 0x01450
    divu s0, s0, t2                     #  277 0x01454
    addi a0, zero, 1                    #  278 0x01458
    slli a2, s1, 6                      #  279 0x0145c
    lui t3, 0x1                         #  280 0x01460
    addi t3, t3, 512                    #  281 0x01464
    add a2, a2, t3                      #  282 0x01468
    jal ra, unrank_shape                #  283 0x0146c
    addi s1, s1, 1                      #  284 0x01470
    bltu s1, s2, dec_gl_hi_loop         #  285 0x01474
    addi s1, zero, 6                    #  286 0x01478
    addi s2, zero, 8                    #  287 0x0147c
dec_gl_mid_loop:
    addi t2, zero, 145                  #  288 0x01480
    remu a1, s0, t2                     #  289 0x01484
    divu s0, s0, t2                     #  290 0x01488
    addi a0, zero, 1                    #  291 0x0148c
    slli a2, s1, 6                      #  292 0x01490
    lui t3, 0x1                         #  293 0x01494
    addi t3, t3, 512                    #  294 0x01498
    add a2, a2, t3                      #  295 0x0149c
    jal ra, unrank_shape                #  296 0x014a0
    addi s1, s1, 1                      #  297 0x014a4
    bltu s1, s2, dec_gl_mid_loop        #  298 0x014a8
    lui t0, 0x1                         #  299 0x014ac
    addi t0, t0, 96                     #  300 0x014b0
    lui t1, 0x1000                      #  301 0x014b4
    addi t1, t1, -336                   #  302 0x014b8
    ld s0, 24(t0)                       #  303 0x014bc
    ld t2, 24(t1)                       #  304 0x014c0
    remu s0, s0, t2                     #  305 0x014c4
    addi s1, zero, 8                    #  306 0x014c8
    addi s2, zero, 11                   #  307 0x014cc
dec_gl_lo_loop:
    addi t2, zero, 145                  #  308 0x014d0
    remu a1, s0, t2                     #  309 0x014d4
    divu s0, s0, t2                     #  310 0x014d8
    addi a0, zero, 1                    #  311 0x014dc
    slli a2, s1, 6                      #  312 0x014e0
    lui t3, 0x1                         #  313 0x014e4
    addi t3, t3, 512                    #  314 0x014e8
    add a2, a2, t3                      #  315 0x014ec
    jal ra, unrank_shape                #  316 0x014f0
    addi s1, s1, 1                      #  317 0x014f4
    bltu s1, s2, dec_gl_lo_loop         #  318 0x014f8
    addi t2, zero, 1003                 #  319 0x014fc
    remu a1, s0, t2                     #  320 0x01500
    divu s0, s0, t2                     #  321 0x01504
    addi a0, zero, 2                    #  322 0x01508
    lui a2, 0x1                         #  323 0x0150c
    addi a2, a2, 832                    #  324 0x01510
    jal ra, unrank_shape                #  325 0x01514
    addi t2, zero, 431                  #  326 0x01518
    remu a1, s0, t2                     #  327 0x0151c
    addi a0, zero, 3                    #  328 0x01520
    lui a2, 0x1                         #  329 0x01524
    addi a2, a2, 1216                   #  330 0x01528
    jal ra, unrank_shape                #  331 0x0152c
    ld ra, 0(sp)                        #  332 0x01530
    ld s0, 8(sp)                        #  333 0x01534
    ld s1, 16(sp)                       #  334 0x01538
    ld s2, 24(sp)                       #  335 0x0153c
    ld s3, 32(sp)                       #  336 0x01540
    ld s4, 40(sp)                       #  337 0x01544
    addi sp, sp, 64                     #  338 0x01548
    jalr zero, 0(ra)                    #  339 0x0154c
wots_eval_digest:
    jal zero, dense_eval                #  340 0x01550  PATCH: wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`)
sg_entry_shim:
    lui sp, 0x1000                      #  341 0x01554  PATCH: entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (the base's initial sp) first (was `addi t0, t0, 64`)
    addi sp, sp, -848                   #  342 0x01558  PATCH: entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (the base's initial sp) first (was `ld t3, 0(t0)`)
    jal zero, gc_tb                     #  343 0x0155c  PATCH: entry shim: the base's word 0 called gc_tb; gc_tb returns to word 1 (was `ld t4, 8(t0)`)
    slli t4, t4, 3                      #  344 0x01560
    srli t4, t4, 3                      #  345 0x01564
    ld t1, 16(t0)                       #  346 0x01568
    ld t2, 24(t0)                       #  347 0x0156c
    addi t5, zero, 5                    #  348 0x01570
    remu t1, t1, t5                     #  349 0x01574
    remu t2, t2, t5                     #  350 0x01578
    add t1, t1, t2                      #  351 0x0157c
    remu t1, t1, t5                     #  352 0x01580
    slli t1, t1, 61                     #  353 0x01584
    or t4, t4, t1                       #  354 0x01588
    lui t0, 0x1000                      #  355 0x0158c
    addi t0, t0, -848                   #  356 0x01590
    slli t1, a0, 7                      #  357 0x01594
    add t0, t0, t1                      #  358 0x01598
    ld t1, 48(t0)                       #  359 0x0159c
    divu t5, t3, t1                     #  360 0x015a0
    remu t3, t3, t1                     #  361 0x015a4
    ld t2, 64(t0)                       #  362 0x015a8
    bgeu t5, t2, wed_fail               #  363 0x015ac
    ld t1, 56(t0)                       #  364 0x015b0
    divu t6, t4, t1                     #  365 0x015b4
    remu t4, t4, t1                     #  366 0x015b8
    ld a3, 72(t0)                       #  367 0x015bc
    bgeu t6, a3, wed_fail               #  368 0x015c0
    mul a4, t2, t6                      #  369 0x015c4
    add a4, a4, t5                      #  370 0x015c8
    beq a1, zero, wed_extract           #  371 0x015cc
    bne a4, a2, wed_fail                #  372 0x015d0
wed_extract:
    ld a5, 24(t0)                       #  373 0x015d4
    ld a6, 32(t0)                       #  374 0x015d8
    ld a7, 40(t0)                       #  375 0x015dc
    lui t5, 0x1                         #  376 0x015e0
    addi t5, t5, 1280                   #  377 0x015e4
    addi t6, zero, 0                    #  378 0x015e8
    addi a3, zero, 0                    #  379 0x015ec
wed_lo_loop:
    remu t1, t3, a5                     #  380 0x015f0
    divu t3, t3, a5                     #  381 0x015f4
    sd t1, 0(t5)                        #  382 0x015f8
    add t6, t6, t1                      #  383 0x015fc
    addi t5, t5, 8                      #  384 0x01600
    addi a3, a3, 1                      #  385 0x01604
    bltu a3, a6, wed_lo_loop            #  386 0x01608
    addi a3, zero, 0                    #  387 0x0160c
wed_hi_loop:
    remu t1, t4, a5                     #  388 0x01610
    divu t4, t4, a5                     #  389 0x01614
    sd t1, 0(t5)                        #  390 0x01618
    add t6, t6, t1                      #  391 0x0161c
    addi t5, t5, 8                      #  392 0x01620
    addi a3, a3, 1                      #  393 0x01624
    bltu a3, a7, wed_hi_loop            #  394 0x01628
    ld t1, 80(t0)                       #  395 0x0162c
    bltu t1, t6, wed_fail               #  396 0x01630
    sub t2, t1, t6                      #  397 0x01634
    bgeu t2, a5, wed_fail               #  398 0x01638
    sd t2, 0(t5)                        #  399 0x0163c
    addi a0, zero, 1                    #  400 0x01640
    addi a1, a4, 0                      #  401 0x01644
    jalr zero, 0(ra)                    #  402 0x01648
wed_fail:
    addi a0, zero, 0                    #  403 0x0164c
    addi a1, zero, 0                    #  404 0x01650
    jalr zero, 0(ra)                    #  405 0x01654
muladd_u32:
    lui t0, 0x4                         #  406 0x01658
    addi t0, t0, -2048                  #  407 0x0165c
    lui t1, 0x4                         #  408 0x01660
    addi t1, t1, -1664                  #  409 0x01664
    addi t2, a1, 0                      #  410 0x01668
muladd_loop:
    ld t3, 0(t0)                        #  411 0x0166c
    mul t4, t3, a0                      #  412 0x01670
    add t4, t4, t2                      #  413 0x01674
    slli t5, t4, 32                     #  414 0x01678
    srli t5, t5, 32                     #  415 0x0167c
    srli t2, t4, 32                     #  416 0x01680
    sd t5, 0(t0)                        #  417 0x01684
    addi t0, t0, 8                      #  418 0x01688
    bltu t0, t1, muladd_loop            #  419 0x0168c
    jalr zero, 0(ra)                    #  420 0x01690
bit_put:
    srli t0, a0, 3                      #  421 0x01694
    andi t1, a0, 7                      #  422 0x01698
    lui t2, 0x2                         #  423 0x0169c
    addi t2, t2, -2048                  #  424 0x016a0
    add t2, t2, t0                      #  425 0x016a4
    sll t3, a1, t1                      #  426 0x016a8
    lbu t4, 0(t2)                       #  427 0x016ac
    or t4, t4, t3                       #  428 0x016b0
    sb t4, 0(t2)                        #  429 0x016b4
    srli t3, t3, 8                      #  430 0x016b8
    lbu t4, 1(t2)                       #  431 0x016bc
    or t4, t4, t3                       #  432 0x016c0
    sb t4, 1(t2)                        #  433 0x016c4
    srli t3, t3, 8                      #  434 0x016c8
    lbu t4, 2(t2)                       #  435 0x016cc
    or t4, t4, t3                       #  436 0x016d0
    sb t4, 2(t2)                        #  437 0x016d4
    srli t3, t3, 8                      #  438 0x016d8
    lbu t4, 3(t2)                       #  439 0x016dc
    or t4, t4, t3                       #  440 0x016e0
    sb t4, 3(t2)                        #  441 0x016e4
    jalr zero, 0(ra)                    #  442 0x016e8
store_le_bytes:
    addi t0, zero, 0                    #  443 0x016ec
store_le_loop:
    add t1, a0, t0                      #  444 0x016f0
    sb a1, 0(t1)                        #  445 0x016f4
    srli a1, a1, 8                      #  446 0x016f8
    addi t0, t0, 1                      #  447 0x016fc
    bltu t0, a2, store_le_loop          #  448 0x01700
    jalr zero, 0(ra)                    #  449 0x01704
pack_sig:
    addi sp, sp, -64                    #  450 0x01708
    sd ra, 0(sp)                        #  451 0x0170c
    sd s0, 8(sp)                        #  452 0x01710
    sd s1, 16(sp)                       #  453 0x01714
    sd s2, 24(sp)                       #  454 0x01718
    sd s3, 32(sp)                       #  455 0x0171c
    sd s4, 40(sp)                       #  456 0x01720
    sd s5, 48(sp)                       #  457 0x01724
    lui t0, 0x2                         #  458 0x01728
    addi t0, t0, -2048                  #  459 0x0172c
    lui t1, 0x2                         #  460 0x01730
    addi t1, t1, -1856                  #  461 0x01734
ps_mid_zero:
    sd zero, 0(t0)                      #  462 0x01738
    addi t0, t0, 8                      #  463 0x0173c
    bltu t0, t1, ps_mid_zero            #  464 0x01740
    addi s0, zero, 80                   #  465 0x01744
    lui s1, 0x2                         #  466 0x01748
    addi s2, zero, 0                    #  467 0x0174c
    addi s3, zero, 135                  #  468 0x01750
    addi s4, zero, 0                    #  469 0x01754
ps_chain_loop:
    addi a0, s0, 0                      #  470 0x01758
    ld a1, 0(s1)                        #  471 0x0175c
    addi a2, zero, 8                    #  472 0x01760
    jal ra, store_le_bytes              #  473 0x01764
    addi a0, s0, 8                      #  474 0x01768
    ld s5, 8(s1)                        #  475 0x0176c
    addi a1, s5, 0                      #  476 0x01770
    addi a2, zero, 7                    #  477 0x01774
    jal ra, store_le_bytes              #  478 0x01778
    addi a0, s4, 0                      #  479 0x0177c
    srli a1, s5, 56                     #  480 0x01780
    jal ra, bit_put                     #  481 0x01784
    addi s0, s0, 15                     #  482 0x01788
    addi s1, s1, 32                     #  483 0x0178c
    addi s4, s4, 6                      #  484 0x01790
    addi s2, s2, 1                      #  485 0x01794
    bltu s2, s3, ps_chain_loop          #  486 0x01798
    addi s2, zero, 0                    #  487 0x0179c
    addi s3, zero, 42                   #  488 0x017a0
ps_merkle_loop:
    addi t0, zero, 5                    #  489 0x017a4
    addi s5, zero, 13                   #  490 0x017a8
    beq s2, t0, ps_m_carried            #  491 0x017ac
    addi t0, zero, 15                   #  492 0x017b0
    addi s5, zero, 13                   #  493 0x017b4
ps_chk15:
    beq s2, t0, ps_m_carried            #  494 0x017b8
    addi t0, zero, 25                   #  495 0x017bc
    addi s5, zero, 12                   #  496 0x017c0
    beq s2, t0, ps_m_carried            #  497 0x017c4
ps_chk25:
    addi t0, zero, 34                   #  498 0x017c8
    addi s5, zero, 11                   #  499 0x017cc
    beq s2, t0, ps_m_carried            #  500 0x017d0
    addi t0, zero, 41                   #  501 0x017d4
ps_chk34:
    addi s5, zero, 16                   #  502 0x017d8
    beq s2, t0, ps_m_carried            #  503 0x017dc
    addi s5, zero, 0                    #  504 0x017e0
    addi zero, zero, 0                  #  505 0x017e4
ps_m_uncarried:
    addi a0, s0, 0                      #  506 0x017e8
    ld a1, 0(s1)                        #  507 0x017ec
    addi a2, zero, 8                    #  508 0x017f0
    jal ra, store_le_bytes              #  509 0x017f4
    addi a0, s0, 8                      #  510 0x017f8
    ld s5, 8(s1)                        #  511 0x017fc
    addi a1, s5, 0                      #  512 0x01800
    addi a2, zero, 6                    #  513 0x01804
    jal ra, store_le_bytes              #  514 0x01808
    addi a0, s4, 0                      #  515 0x0180c
    srli a1, s5, 48                     #  516 0x01810
    jal ra, bit_put                     #  517 0x01814
    addi s0, s0, 14                     #  518 0x01818
    addi s4, s4, 13                     #  519 0x0181c
    jal zero, ps_m_next                 #  520 0x01820
ps_m_carried:
    ld t1, 0(s1)                        #  521 0x01824
    ld t2, 8(s1)                        #  522 0x01828
    addi t3, zero, 64                   #  523 0x0182c
    sub t3, t3, s5                      #  524 0x01830
    srl t4, t1, s5                      #  525 0x01834
    sll t5, t2, t3                      #  526 0x01838
    or t4, t4, t5                       #  527 0x0183c
    srl t6, t2, s5                      #  528 0x01840
    sd t6, 56(sp)                       #  529 0x01844
    addi a0, s0, 0                      #  530 0x01848
    addi a1, t4, 0                      #  531 0x0184c
    addi a2, zero, 8                    #  532 0x01850
    jal ra, store_le_bytes              #  533 0x01854
    addi a0, s0, 8                      #  534 0x01858
    ld a1, 56(sp)                       #  535 0x0185c
    addi a2, zero, 4                    #  536 0x01860
    jal ra, store_le_bytes              #  537 0x01864
    addi a0, s4, 0                      #  538 0x01868
    ld a1, 56(sp)                       #  539 0x0186c
    srli a1, a1, 32                     #  540 0x01870
    jal ra, bit_put                     #  541 0x01874
    addi s0, s0, 12                     #  542 0x01878
    addi t0, zero, 29                   #  543 0x0187c
    sub t0, t0, s5                      #  544 0x01880
    add s4, s4, t0                      #  545 0x01884
ps_m_next:
    addi s1, s1, 32                     #  546 0x01888
    addi s2, s2, 1                      #  547 0x0188c
    bltu s2, s3, ps_merkle_loop         #  548 0x01890
    lui t0, 0x2                         #  549 0x01894
    addi t0, t0, -2048                  #  550 0x01898
    lui t1, 0x1                         #  551 0x0189c
    addi t1, t1, -1413                  #  552 0x018a0
    addi t2, zero, 0                    #  553 0x018a4
    addi t3, zero, 171                  #  554 0x018a8
ps_mid_copy:
    add t4, t0, t2                      #  555 0x018ac
    lbu t5, 0(t4)                       #  556 0x018b0
    add t4, t1, t2                      #  557 0x018b4
    sb t5, 0(t4)                        #  558 0x018b8
    addi t2, t2, 1                      #  559 0x018bc
    bltu t2, t3, ps_mid_copy            #  560 0x018c0
    lbu t0, 171(t0)                     #  561 0x018c4
    lui t1, 0x1                         #  562 0x018c8
    addi t1, t1, 160                    #  563 0x018cc
    ld t2, 0(t1)                        #  564 0x018d0
    ld t3, 8(t1)                        #  565 0x018d4
    ld t4, 16(t1)                       #  566 0x018d8
    lui t1, 0x1                         #  567 0x018dc
    addi t1, t1, 192                    #  568 0x018e0
    ld a0, 0(t1)                        #  569 0x018e4
    ld a1, 8(t1)                        #  570 0x018e8
    ld a2, 16(t1)                       #  571 0x018ec
    ld a3, 24(t1)                       #  572 0x018f0
    srli s4, a2, 20                     #  573 0x018f4
    slli a2, a2, 44                     #  574 0x018f8
    srli a2, a2, 44                     #  575 0x018fc
    slli t5, t2, 3                      #  576 0x01900
    or t5, t5, t0                       #  577 0x01904
    srli t6, t2, 61                     #  578 0x01908
    slli a4, t3, 3                      #  579 0x0190c
    or t6, t6, a4                       #  580 0x01910
    srli a4, t3, 61                     #  581 0x01914
    slli a5, t4, 3                      #  582 0x01918
    or a4, a4, a5                       #  583 0x0191c
    slli a5, a0, 4                      #  584 0x01920
    or a4, a4, a5                       #  585 0x01924
    slli a5, a1, 27                     #  586 0x01928
    or a4, a4, a5                       #  587 0x0192c
    slli a5, a2, 50                     #  588 0x01930
    or a4, a4, a5                       #  589 0x01934
    srli a5, a2, 14                     #  590 0x01938
    slli a6, a3, 6                      #  591 0x0193c
    or a5, a5, a6                       #  592 0x01940
    lui t0, 0x2                         #  593 0x01944
    addi t0, t0, -1792                  #  594 0x01948
    slli t1, t5, 32                     #  595 0x0194c
    srli t1, t1, 32                     #  596 0x01950
    sd t1, 0(t0)                        #  597 0x01954
    srli t1, t5, 32                     #  598 0x01958
    sd t1, 8(t0)                        #  599 0x0195c
    slli t1, t6, 32                     #  600 0x01960
    srli t1, t1, 32                     #  601 0x01964
    sd t1, 16(t0)                       #  602 0x01968
    srli t1, t6, 32                     #  603 0x0196c
    sd t1, 24(t0)                       #  604 0x01970
    slli t1, a4, 32                     #  605 0x01974
    srli t1, t1, 32                     #  606 0x01978
    sd t1, 32(t0)                       #  607 0x0197c
    srli t1, a4, 32                     #  608 0x01980
    sd t1, 40(t0)                       #  609 0x01984
    sd a5, 48(t0)                       #  610 0x01988
    lui t1, 0x2                         #  611 0x0198c
    addi t1, t1, -1736                  #  612 0x01990
    lui t2, 0x2                         #  613 0x01994
    addi t2, t2, -1632                  #  614 0x01998
ps_tail_zero:
    sd zero, 0(t1)                      #  615 0x0199c
    addi t1, t1, 8                      #  616 0x019a0
    bltu t1, t2, ps_tail_zero           #  617 0x019a4
    addi a1, s4, 0                      #  618 0x019a8
    lui t0, 0x3                         #  619 0x019ac
    addi t0, t0, 1536                   #  620 0x019b0
    lui t1, 0x3                         #  621 0x019b4
    addi t1, t1, 1312                   #  622 0x019b8
    addi t2, zero, 5                    #  623 0x019bc
ps_q10_pack:
    mul a1, a1, t2                      #  624 0x019c0
    ld t3, 16(t0)                       #  625 0x019c4
    add a1, a1, t3                      #  626 0x019c8
    addi t0, t0, -32                    #  627 0x019cc
    bgeu t0, t1, ps_q10_pack            #  628 0x019d0
    lui a0, 0x1dd                       #  629 0x019d4
    addi a0, a0, -667                   #  630 0x019d8
    jal ra, muladd_u32                  #  631 0x019dc
    addi s0, zero, 12                   #  632 0x019e0
ps_q13_grp:
    addi t0, zero, 13                   #  633 0x019e4
    mul t1, s0, t0                      #  634 0x019e8
    slli t2, t1, 5                      #  635 0x019ec
    lui t3, 0x2                         #  636 0x019f0
    add t1, t3, t2                      #  637 0x019f4
    addi t0, t1, 384                    #  638 0x019f8
    addi a1, zero, 0                    #  639 0x019fc
    addi t2, zero, 5                    #  640 0x01a00
ps_q13_pack:
    mul a1, a1, t2                      #  641 0x01a04
    ld t3, 16(t0)                       #  642 0x01a08
    add a1, a1, t3                      #  643 0x01a0c
    addi t0, t0, -32                    #  644 0x01a10
    bgeu t0, t1, ps_q13_pack            #  645 0x01a14
    lui a0, 0x48c27                     #  646 0x01a18
    addi a0, a0, 917                    #  647 0x01a1c
    jal ra, muladd_u32                  #  648 0x01a20
    addi s0, s0, -1                     #  649 0x01a24
    bge s0, zero, ps_q13_grp            #  650 0x01a28
    lui s0, 0x1                         #  651 0x01a2c
    addi s0, s0, -1242                  #  652 0x01a30
    lui s1, 0x2                         #  653 0x01a34
    addi s1, s1, -1792                  #  654 0x01a38
    addi s2, zero, 0                    #  655 0x01a3c
    addi s3, zero, 20                   #  656 0x01a40
ps_tail_store:
    addi a0, s0, 0                      #  657 0x01a44
    ld a1, 0(s1)                        #  658 0x01a48
    addi a2, zero, 4                    #  659 0x01a4c
    jal ra, store_le_bytes              #  660 0x01a50
    addi s0, s0, 4                      #  661 0x01a54
    addi s1, s1, 8                      #  662 0x01a58
    addi s2, s2, 1                      #  663 0x01a5c
    bltu s2, s3, ps_tail_store          #  664 0x01a60
    ld ra, 0(sp)                        #  665 0x01a64
    ld s0, 8(sp)                        #  666 0x01a68
    ld s1, 16(sp)                       #  667 0x01a6c
    ld s2, 24(sp)                       #  668 0x01a70
    ld s3, 32(sp)                       #  669 0x01a74
    ld s4, 40(sp)                       #  670 0x01a78
    ld s5, 48(sp)                       #  671 0x01a7c
    addi sp, sp, 64                     #  672 0x01a80
    jalr zero, 0(ra)                    #  673 0x01a84
bgs_build_owner:
    addi sp, sp, -144                   #  674 0x01a88
    sd ra, 0(sp)                        #  675 0x01a8c
    sd s0, 8(sp)                        #  676 0x01a90
    sd s1, 16(sp)                       #  677 0x01a94
    sd s2, 24(sp)                       #  678 0x01a98
    sd s3, 32(sp)                       #  679 0x01a9c
    sd s4, 40(sp)                       #  680 0x01aa0
    sd s5, 48(sp)                       #  681 0x01aa4
    sd s6, 56(sp)                       #  682 0x01aa8
    sd s7, 64(sp)                       #  683 0x01aac
    sd s8, 72(sp)                       #  684 0x01ab0
    sd s9, 80(sp)                       #  685 0x01ab4
    sd s10, 88(sp)                      #  686 0x01ab8
    sd s11, 96(sp)                      #  687 0x01abc
    addi s0, a0, 0                      #  688 0x01ac0
    addi s1, a1, 0                      #  689 0x01ac4
    addi s2, a2, 0                      #  690 0x01ac8
    addi s3, a3, 0                      #  691 0x01acc
    lui t0, 0x1                         #  692 0x01ad0
    addi t0, t0, 256                    #  693 0x01ad4
    ld s4, 0(t0)                        #  694 0x01ad8
    addi s5, zero, 4                    #  695 0x01adc
    addi s6, zero, 1                    #  696 0x01ae0
    addi t0, zero, 0                    #  697 0x01ae4
    bne s0, zero, bo_chk5               #  698 0x01ae8
    addi s6, zero, 0                    #  699 0x01aec
    addi t1, zero, 0                    #  700 0x01af0
    jal zero, bo_meta_done              #  701 0x01af4
bo_chk5:
    addi t2, zero, 5                    #  702 0x01af8
    bne s0, t2, bo_chk11                #  703 0x01afc
    addi s6, zero, 2                    #  704 0x01b00
    addi t0, zero, 1                    #  705 0x01b04
    addi t1, zero, 21                   #  706 0x01b08
    jal zero, bo_meta_done              #  707 0x01b0c
bo_chk11:
    addi t2, zero, 11                   #  708 0x01b10
    bne s0, t2, bo_gl                   #  709 0x01b14
    addi s5, zero, 3                    #  710 0x01b18
    addi s6, zero, 3                    #  711 0x01b1c
    addi t0, zero, 1                    #  712 0x01b20
    addi t1, zero, 46                   #  713 0x01b24
    jal zero, bo_meta_done              #  714 0x01b28
bo_gl:
    slli t1, s0, 2                      #  715 0x01b2c
    addi t2, zero, 5                    #  716 0x01b30
    bltu s0, t2, bo_meta_done           #  717 0x01b34
    addi t1, t1, 1                      #  718 0x01b38
bo_meta_done:
    sd t0, 104(sp)                      #  719 0x01b3c
    sd t1, 112(sp)                      #  720 0x01b40
    slli t2, s0, 3                      #  721 0x01b44
    lui t3, 0x1                         #  722 0x01b48
    addi t3, t3, 272                    #  723 0x01b4c
    add t3, t3, t2                      #  724 0x01b50
    ld t3, 0(t3)                        #  725 0x01b54
    sd t3, 120(sp)                      #  726 0x01b58
    addi t2, zero, 1                    #  727 0x01b5c
    sll t2, t2, s5                      #  728 0x01b60
    sd t2, 128(sp)                      #  729 0x01b64
    addi s7, zero, 0                    #  730 0x01b68
bo_lf_loop:
    ld t0, 104(sp)                      #  731 0x01b6c
    beq t0, zero, bo_no_guard           #  732 0x01b70
    lui t0, 0x1                         #  733 0x01b74
    slli t1, s0, 8                      #  734 0x01b78
    ori t1, t1, 1                       #  735 0x01b7c
    slli t2, s1, 12                     #  736 0x01b80
    or t1, t1, t2                       #  737 0x01b84
    slli t2, s7, 20                     #  738 0x01b88
    or t1, t1, t2                       #  739 0x01b8c
    sd t1, 0(t0)                        #  740 0x01b90
    sd s4, 8(t0)                        #  741 0x01b94
    ld t1, 0(zero)                      #  742 0x01b98
    ld t2, 8(zero)                      #  743 0x01b9c
    sd t1, 16(t0)                       #  744 0x01ba0
    sd t2, 24(t0)                       #  745 0x01ba4
    sd zero, 32(t0)                     #  746 0x01ba8
    sd zero, 40(t0)                     #  747 0x01bac
    sd zero, 48(t0)                     #  748 0x01bb0
    sd zero, 56(t0)                     #  749 0x01bb4
    addi t0, zero, 0                    #  750 0x01bb8
    lui a0, 0x1                         #  751 0x01bbc
    addi a1, zero, 64                   #  752 0x01bc0
    lui a2, 0x1                         #  753 0x01bc4
    addi a2, a2, 64                     #  754 0x01bc8
    ecall                               #  755 0x01bcc
    jal ra, hout_nodec                  #  756 0x01bd0
    lui t0, 0x1000                      #  757 0x01bd4
    addi t0, t0, -304                   #  758 0x01bd8
    slli t1, s6, 3                      #  759 0x01bdc
    add t0, t0, t1                      #  760 0x01be0
    add t0, t0, s5                      #  761 0x01be4
    lbu t2, 0(t0)                       #  762 0x01be8
    slli a3, s0, 8                      #  763 0x01bec
    ori a3, a3, 4                       #  764 0x01bf0
    slli t0, s1, 12                     #  765 0x01bf4
    or a3, a3, t0                       #  766 0x01bf8
    slli t0, s7, 20                     #  767 0x01bfc
    or a3, a3, t0                       #  768 0x01c00
    addi a4, s4, 0                      #  769 0x01c04
    addi a5, zero, 24                   #  770 0x01c08
    addi a6, zero, 0                    #  771 0x01c0c
    beq s3, zero, bo_guard_full         #  772 0x01c10
    ld t0, 120(sp)                      #  773 0x01c14
    bne s7, t0, bo_guard_full           #  774 0x01c18
    slli t0, s0, 6                      #  775 0x01c1c
    slli t1, s5, 3                      #  776 0x01c20
    add t0, t0, t1                      #  777 0x01c24
    lui t1, 0x1                         #  778 0x01c28
    addi t1, t1, 512                    #  779 0x01c2c
    add t0, t0, t1                      #  780 0x01c30
    ld t3, 0(t0)                        #  781 0x01c34
    sub a7, t2, t3                      #  782 0x01c38
    sd a3, 136(sp)                      #  783 0x01c3c
    jal ra, run_chain_c                 #  784 0x01c40
    ld t0, 112(sp)                      #  785 0x01c44
    addi t0, t0, -1                     #  786 0x01c48
    slli t0, t0, 5                      #  787 0x01c4c
    lui t1, 0x2                         #  788 0x01c50
    add t1, t1, t0                      #  789 0x01c54
    sd a0, 0(t1)                        #  790 0x01c58
    sd a1, 8(t1)                        #  791 0x01c5c
    sd a2, 16(t1)                       #  792 0x01c60
    lui t0, 0x1000                      #  793 0x01c64
    addi t0, t0, -304                   #  794 0x01c68
    slli t1, s6, 3                      #  795 0x01c6c
    add t0, t0, t1                      #  796 0x01c70
    add t0, t0, s5                      #  797 0x01c74
    lbu t2, 0(t0)                       #  798 0x01c78
    slli t0, s0, 6                      #  799 0x01c7c
    slli t1, s5, 3                      #  800 0x01c80
    add t0, t0, t1                      #  801 0x01c84
    lui t1, 0x1                         #  802 0x01c88
    addi t1, t1, 512                    #  803 0x01c8c
    add t0, t0, t1                      #  804 0x01c90
    ld a7, 0(t0)                        #  805 0x01c94
    sub a6, t2, a7                      #  806 0x01c98
    ld a3, 136(sp)                      #  807 0x01c9c
    addi a4, s4, 0                      #  808 0x01ca0
    addi a5, zero, 24                   #  809 0x01ca4
    jal ra, run_chain_c                 #  810 0x01ca8
    jal zero, bo_guard_done             #  811 0x01cac
bo_guard_full:
    addi a7, t2, 0                      #  812 0x01cb0
    jal ra, run_chain_c                 #  813 0x01cb4
    jal zero, bo_guard_done             #  814 0x01cb8
bo_no_guard:
    addi a0, zero, 0                    #  815 0x01cbc
    addi a1, zero, 0                    #  816 0x01cc0
    addi a2, zero, 0                    #  817 0x01cc4
bo_guard_done:
    addi a4, a2, 0                      #  818 0x01cc8
    addi a3, a1, 0                      #  819 0x01ccc
    addi a2, a0, 0                      #  820 0x01cd0
    addi t0, zero, 11                   #  821 0x01cd4
    beq s0, t0, bo_child_zero           #  822 0x01cd8
    andi t0, s1, 15                     #  823 0x01cdc
    slli t0, t0, 4                      #  824 0x01ce0
    add t0, t0, s7                      #  825 0x01ce4
    slli t0, t0, 5                      #  826 0x01ce8
    add t0, s2, t0                      #  827 0x01cec
    ld a5, 0(t0)                        #  828 0x01cf0
    ld a6, 8(t0)                        #  829 0x01cf4
    ld a7, 16(t0)                       #  830 0x01cf8
    jal zero, bo_leaf_hash              #  831 0x01cfc
bo_child_zero:
    addi a5, zero, 0                    #  832 0x01d00
    addi a6, zero, 0                    #  833 0x01d04
    addi a7, zero, 0                    #  834 0x01d08
bo_leaf_hash:
    slli a0, s0, 8                      #  835 0x01d0c
    ori a0, a0, 8                       #  836 0x01d10
    slli t0, s1, 12                     #  837 0x01d14
    or a0, a0, t0                       #  838 0x01d18
    slli t0, s7, 20                     #  839 0x01d1c
    or a0, a0, t0                       #  840 0x01d20
    addi a1, s4, 0                      #  841 0x01d24
    jal ra, hash_merge_c                #  842 0x01d28
    jal ra, hout_nodec                  #  843 0x01d2c
    addi s8, a0, 0                      #  844 0x01d30
    addi s9, a1, 0                      #  845 0x01d34
    addi s10, a2, 0                     #  846 0x01d38
    addi s11, zero, 0                   #  847 0x01d3c
bo_stack_loop:
    addi t5, s5, -1                     #  848 0x01d40
    sub t5, t5, s11                     #  849 0x01d44
    srl t6, s7, s11                     #  850 0x01d48
    lui t0, 0x1000                      #  851 0x01d4c
    addi t0, t0, -304                   #  852 0x01d50
    slli t1, s6, 3                      #  853 0x01d54
    add t0, t0, t1                      #  854 0x01d58
    add t0, t0, t5                      #  855 0x01d5c
    lbu t2, 0(t0)                       #  856 0x01d60
    slli a3, s0, 8                      #  857 0x01d64
    ori a3, a3, 12                      #  858 0x01d68
    slli t0, s1, 12                     #  859 0x01d6c
    or a3, a3, t0                       #  860 0x01d70
    slli t0, t5, 20                     #  861 0x01d74
    or a3, a3, t0                       #  862 0x01d78
    slli t0, t6, 23                     #  863 0x01d7c
    or a3, a3, t0                       #  864 0x01d80
    addi a0, s8, 0                      #  865 0x01d84
    addi a1, s9, 0                      #  866 0x01d88
    addi a2, s10, 0                     #  867 0x01d8c
    addi a4, s4, 0                      #  868 0x01d90
    addi a5, zero, 28                   #  869 0x01d94
    addi a6, zero, 0                    #  870 0x01d98
    beq s3, zero, bo_edge_full          #  871 0x01d9c
    ld t0, 120(sp)                      #  872 0x01da0
    srl t0, t0, s11                     #  873 0x01da4
    xori t0, t0, 1                      #  874 0x01da8
    bne t6, t0, bo_edge_full            #  875 0x01dac
    slli t0, s0, 6                      #  876 0x01db0
    slli t1, t5, 3                      #  877 0x01db4
    add t0, t0, t1                      #  878 0x01db8
    lui t1, 0x1                         #  879 0x01dbc
    addi t1, t1, 512                    #  880 0x01dc0
    add t0, t0, t1                      #  881 0x01dc4
    ld t3, 0(t0)                        #  882 0x01dc8
    sub a7, t2, t3                      #  883 0x01dcc
    sd a3, 136(sp)                      #  884 0x01dd0
    jal ra, run_chain_c                 #  885 0x01dd4
    addi t5, s5, -1                     #  886 0x01dd8
    sub t5, t5, s11                     #  887 0x01ddc
    ld t0, 112(sp)                      #  888 0x01de0
    add t0, t0, t5                      #  889 0x01de4
    slli t0, t0, 5                      #  890 0x01de8
    lui t1, 0x2                         #  891 0x01dec
    add t1, t1, t0                      #  892 0x01df0
    sd a0, 0(t1)                        #  893 0x01df4
    sd a1, 8(t1)                        #  894 0x01df8
    sd a2, 16(t1)                       #  895 0x01dfc
    lui t0, 0x1000                      #  896 0x01e00
    addi t0, t0, -304                   #  897 0x01e04
    slli t1, s6, 3                      #  898 0x01e08
    add t0, t0, t1                      #  899 0x01e0c
    add t0, t0, t5                      #  900 0x01e10
    lbu t2, 0(t0)                       #  901 0x01e14
    slli t0, s0, 6                      #  902 0x01e18
    slli t1, t5, 3                      #  903 0x01e1c
    add t0, t0, t1                      #  904 0x01e20
    lui t1, 0x1                         #  905 0x01e24
    addi t1, t1, 512                    #  906 0x01e28
    add t0, t0, t1                      #  907 0x01e2c
    ld a7, 0(t0)                        #  908 0x01e30
    sub a6, t2, a7                      #  909 0x01e34
    ld a3, 136(sp)                      #  910 0x01e38
    addi a4, s4, 0                      #  911 0x01e3c
    addi a5, zero, 28                   #  912 0x01e40
    jal ra, run_chain_c                 #  913 0x01e44
    jal zero, bo_edge_done              #  914 0x01e48
bo_edge_full:
    addi a7, t2, 0                      #  915 0x01e4c
    jal ra, run_chain_c                 #  916 0x01e50
bo_edge_done:
    addi s8, a0, 0                      #  917 0x01e54
    addi s9, a1, 0                      #  918 0x01e58
    addi s10, a2, 0                     #  919 0x01e5c
    srl t6, s7, s11                     #  920 0x01e60
    andi t0, t6, 1                      #  921 0x01e64
    bne t0, zero, bo_stack_merge        #  922 0x01e68
    slli t0, s11, 5                     #  923 0x01e6c
    lui t1, 0x2                         #  924 0x01e70
    addi t1, t1, -768                   #  925 0x01e74
    add t1, t1, t0                      #  926 0x01e78
    sd s8, 0(t1)                        #  927 0x01e7c
    sd s9, 8(t1)                        #  928 0x01e80
    sd s10, 16(t1)                      #  929 0x01e84
    jal zero, bo_lf_next                #  930 0x01e88
bo_stack_merge:
    slli t0, s11, 5                     #  931 0x01e8c
    lui t1, 0x2                         #  932 0x01e90
    addi t1, t1, -768                   #  933 0x01e94
    add t1, t1, t0                      #  934 0x01e98
    ld a2, 0(t1)                        #  935 0x01e9c
    ld a3, 8(t1)                        #  936 0x01ea0
    ld a4, 16(t1)                       #  937 0x01ea4
    addi a5, s8, 0                      #  938 0x01ea8
    addi a6, s9, 0                      #  939 0x01eac
    addi a7, s10, 0                     #  940 0x01eb0
    addi t5, s5, -1                     #  941 0x01eb4
    sub t5, t5, s11                     #  942 0x01eb8
    srli t6, t6, 1                      #  943 0x01ebc
    slli a0, s0, 8                      #  944 0x01ec0
    ori a0, a0, 16                      #  945 0x01ec4
    slli t0, s1, 12                     #  946 0x01ec8
    or a0, a0, t0                       #  947 0x01ecc
    slli t0, t5, 20                     #  948 0x01ed0
    or a0, a0, t0                       #  949 0x01ed4
    slli t0, t6, 23                     #  950 0x01ed8
    or a0, a0, t0                       #  951 0x01edc
    addi a1, s4, 0                      #  952 0x01ee0
    jal ra, hash_merge_c                #  953 0x01ee4
    jal ra, hout_nodec                  #  954 0x01ee8
    addi s8, a0, 0                      #  955 0x01eec
    addi s9, a1, 0                      #  956 0x01ef0
    addi s10, a2, 0                     #  957 0x01ef4
    addi s11, s11, 1                    #  958 0x01ef8
    bltu s11, s5, bo_stack_loop         #  959 0x01efc
bo_lf_next:
    addi s7, s7, 1                      #  960 0x01f00
    ld t0, 128(sp)                      #  961 0x01f04
    bltu s7, t0, bo_lf_loop             #  962 0x01f08
    addi a0, s8, 0                      #  963 0x01f0c
    addi a1, s9, 0                      #  964 0x01f10
    addi a2, s10, 0                     #  965 0x01f14
    ld ra, 0(sp)                        #  966 0x01f18
    ld s0, 8(sp)                        #  967 0x01f1c
    ld s1, 16(sp)                       #  968 0x01f20
    ld s2, 24(sp)                       #  969 0x01f24
    ld s3, 32(sp)                       #  970 0x01f28
    ld s4, 40(sp)                       #  971 0x01f2c
    ld s5, 48(sp)                       #  972 0x01f30
    ld s6, 56(sp)                       #  973 0x01f34
    ld s7, 64(sp)                       #  974 0x01f38
    ld s8, 72(sp)                       #  975 0x01f3c
    ld s9, 80(sp)                       #  976 0x01f40
    ld s10, 88(sp)                      #  977 0x01f44
    ld s11, 96(sp)                      #  978 0x01f48
    addi sp, sp, 144                    #  979 0x01f4c
    jalr zero, 0(ra)                    #  980 0x01f50
bgs_sign:
    addi sp, sp, -80                    #  981 0x01f54
    sd ra, 0(sp)                        #  982 0x01f58
    sd s0, 8(sp)                        #  983 0x01f5c
    sd s1, 16(sp)                       #  984 0x01f60
    sd s2, 24(sp)                       #  985 0x01f64
    sd s3, 32(sp)                       #  986 0x01f68
    sd s4, 40(sp)                       #  987 0x01f6c
    sd s5, 48(sp)                       #  988 0x01f70
    sd s6, 56(sp)                       #  989 0x01f74
    addi s0, zero, 11                   #  990 0x01f78
    lui s1, 0x4                         #  991 0x01f7c
    lui s2, 0x6                         #  992 0x01f80
bs_round_loop:
    addi s4, zero, 256                  #  993 0x01f84
    bne s0, zero, bs_not_r0             #  994 0x01f88
    addi s4, zero, 64                   #  995 0x01f8c
bs_not_r0:
    slli t0, s0, 3                      #  996 0x01f90
    lui t1, 0x1                         #  997 0x01f94
    addi t1, t1, 368                    #  998 0x01f98
    add t1, t1, t0                      #  999 0x01f9c
    ld s5, 0(t1)                        # 1000 0x01fa0
    addi s3, zero, 0                    # 1001 0x01fa4
bs_ow_loop:
    addi a0, s0, 0                      # 1002 0x01fa8
    addi a1, s3, 0                      # 1003 0x01fac
    addi a2, s2, 0                      # 1004 0x01fb0
    sub a3, s3, s5                      # 1005 0x01fb4
    sltiu a3, a3, 1                     # 1006 0x01fb8
    jal ra, bgs_build_owner             # 1007 0x01fbc
    slli t0, s3, 5                      # 1008 0x01fc0
    add t0, s1, t0                      # 1009 0x01fc4
    sd a0, 0(t0)                        # 1010 0x01fc8
    sd a1, 8(t0)                        # 1011 0x01fcc
    sd a2, 16(t0)                       # 1012 0x01fd0
    addi s3, s3, 1                      # 1013 0x01fd4
    bltu s3, s4, bs_ow_loop             # 1014 0x01fd8
    addi t0, s1, 0                      # 1015 0x01fdc
    addi s1, s2, 0                      # 1016 0x01fe0
    addi s2, t0, 0                      # 1017 0x01fe4
    addi s0, s0, -1                     # 1018 0x01fe8
    bge s0, zero, bs_round_loop         # 1019 0x01fec
    lui t0, 0x1                         # 1020 0x01ff0
    addi t0, t0, 256                    # 1021 0x01ff4
    ld s6, 0(t0)                        # 1022 0x01ff8
    lui t0, 0x1                         # 1023 0x01ffc
    addi t0, t0, 264                    # 1024 0x02000
    ld s5, 0(t0)                        # 1025 0x02004
    xori t0, s5, 1                      # 1026 0x02008
    slli t0, t0, 5                      # 1027 0x0200c
    add t0, s2, t0                      # 1028 0x02010
    lui t1, 0x3                         # 1029 0x02014
    addi t1, t1, 192                    # 1030 0x02018
    ld t2, 0(t0)                        # 1031 0x0201c
    sd t2, 0(t1)                        # 1032 0x02020
    ld t2, 8(t0)                        # 1033 0x02024
    sd t2, 8(t1)                        # 1034 0x02028
    ld t2, 16(t0)                       # 1035 0x0202c
    sd t2, 16(t1)                       # 1036 0x02030
    addi s3, zero, 0                    # 1037 0x02034
    addi s4, zero, 32                   # 1038 0x02038
bs_top5_loop:
    slli t0, s3, 6                      # 1039 0x0203c
    add t0, s2, t0                      # 1040 0x02040
    ld a2, 0(t0)                        # 1041 0x02044
    ld a3, 8(t0)                        # 1042 0x02048
    ld a4, 16(t0)                       # 1043 0x0204c
    ld a5, 32(t0)                       # 1044 0x02050
    ld a6, 40(t0)                       # 1045 0x02054
    ld a7, 48(t0)                       # 1046 0x02058
    slli a0, s3, 12                     # 1047 0x0205c
    ori a0, a0, 1300                    # 1048 0x02060
    addi a1, s6, 0                      # 1049 0x02064
    jal ra, hash_merge_c                # 1050 0x02068
    jal ra, hout_nodem                  # 1051 0x0206c
    slli t0, s3, 5                      # 1052 0x02070
    lui t1, 0x8                         # 1053 0x02074
    add t1, t1, t0                      # 1054 0x02078
    sd a0, 0(t1)                        # 1055 0x0207c
    sd a1, 8(t1)                        # 1056 0x02080
    sd a2, 16(t1)                       # 1057 0x02084
    addi s3, s3, 1                      # 1058 0x02088
    bltu s3, s4, bs_top5_loop           # 1059 0x0208c
    addi s0, zero, 0                    # 1060 0x02090
    addi s4, zero, 32                   # 1061 0x02094
bs_top_lvl:
    addi t0, s0, 1                      # 1062 0x02098
    srl t1, s5, t0                      # 1063 0x0209c
    xori t1, t1, 1                      # 1064 0x020a0
    slli t1, t1, 5                      # 1065 0x020a4
    lui t2, 0x8                         # 1066 0x020a8
    add t1, t2, t1                      # 1067 0x020ac
    addi t2, s0, 135                    # 1068 0x020b0
    slli t2, t2, 5                      # 1069 0x020b4
    lui t3, 0x2                         # 1070 0x020b8
    add t2, t3, t2                      # 1071 0x020bc
    ld t3, 0(t1)                        # 1072 0x020c0
    sd t3, 0(t2)                        # 1073 0x020c4
    ld t3, 8(t1)                        # 1074 0x020c8
    sd t3, 8(t2)                        # 1075 0x020cc
    ld t3, 16(t1)                       # 1076 0x020d0
    sd t3, 16(t2)                       # 1077 0x020d4
    srli s4, s4, 1                      # 1078 0x020d8
    addi s3, zero, 0                    # 1079 0x020dc
bs_top_pair:
    slli t0, s3, 6                      # 1080 0x020e0
    lui t1, 0x8                         # 1081 0x020e4
    add t0, t1, t0                      # 1082 0x020e8
    ld a2, 0(t0)                        # 1083 0x020ec
    ld a3, 8(t0)                        # 1084 0x020f0
    ld a4, 16(t0)                       # 1085 0x020f4
    ld a5, 32(t0)                       # 1086 0x020f8
    ld a6, 40(t0)                       # 1087 0x020fc
    ld a7, 48(t0)                       # 1088 0x02100
    addi t0, zero, 4                    # 1089 0x02104
    sub t0, t0, s0                      # 1090 0x02108
    slli a0, t0, 8                      # 1091 0x0210c
    ori a0, a0, 20                      # 1092 0x02110
    slli t1, s3, 12                     # 1093 0x02114
    or a0, a0, t1                       # 1094 0x02118
    addi a1, s6, 0                      # 1095 0x0211c
    jal ra, hash_merge_m                # 1096 0x02120
    addi t0, zero, 4                    # 1097 0x02124
    beq s0, t0, bs_top_done             # 1098 0x02128
    jal ra, hout_nodem                  # 1099 0x0212c
    slli t0, s3, 5                      # 1100 0x02130
    lui t1, 0x8                         # 1101 0x02134
    add t1, t1, t0                      # 1102 0x02138
    sd a0, 0(t1)                        # 1103 0x0213c
    sd a1, 8(t1)                        # 1104 0x02140
    sd a2, 16(t1)                       # 1105 0x02144
    addi s3, s3, 1                      # 1106 0x02148
    bltu s3, s4, bs_top_pair            # 1107 0x0214c
    addi s0, s0, 1                      # 1108 0x02150
    jal zero, bs_top_lvl                # 1109 0x02154
bs_top_done:
    lui t0, 0x1                         # 1110 0x02158
    addi t0, t0, 64                     # 1111 0x0215c
    lui t1, 0x1                         # 1112 0x02160
    addi t1, t1, 128                    # 1113 0x02164
    ld t2, 0(t0)                        # 1114 0x02168
    sd t2, 0(t1)                        # 1115 0x0216c
    ld t2, 8(t0)                        # 1116 0x02170
    sd t2, 8(t1)                        # 1117 0x02174
    ld t2, 16(t0)                       # 1118 0x02178
    sd t2, 16(t1)                       # 1119 0x0217c
    ld t2, 24(t0)                       # 1120 0x02180
    sd t2, 24(t1)                       # 1121 0x02184
    ld ra, 0(sp)                        # 1122 0x02188
    ld s0, 8(sp)                        # 1123 0x0218c
    ld s1, 16(sp)                       # 1124 0x02190
    ld s2, 24(sp)                       # 1125 0x02194
    ld s3, 32(sp)                       # 1126 0x02198
    ld s4, 40(sp)                       # 1127 0x0219c
    ld s5, 48(sp)                       # 1128 0x021a0
    ld s6, 56(sp)                       # 1129 0x021a4
    addi sp, sp, 80                     # 1130 0x021a8
    jalr zero, 0(ra)                    # 1131 0x021ac
wots_leaf_sign:
    addi sp, sp, -112                   # 1132 0x021b0
    sd ra, 0(sp)                        # 1133 0x021b4
    sd s0, 8(sp)                        # 1134 0x021b8
    sd s1, 16(sp)                       # 1135 0x021bc
    sd s2, 24(sp)                       # 1136 0x021c0
    sd s3, 32(sp)                       # 1137 0x021c4
    sd s4, 40(sp)                       # 1138 0x021c8
    sd s5, 48(sp)                       # 1139 0x021cc
    sd s6, 56(sp)                       # 1140 0x021d0
    sd s7, 64(sp)                       # 1141 0x021d4
    sd s8, 72(sp)                       # 1142 0x021d8
    sd s9, 80(sp)                       # 1143 0x021dc
    addi s0, a0, 0                      # 1144 0x021e0
    addi s1, a1, 0                      # 1145 0x021e4
    addi s2, a2, 0                      # 1146 0x021e8
    addi s3, a3, 0                      # 1147 0x021ec
    lui t0, 0x1000                      # 1148 0x021f0
    addi t0, t0, -848                   # 1149 0x021f4
    slli t1, s0, 7                      # 1150 0x021f8
    add t0, t0, t1                      # 1151 0x021fc
    ld s4, 16(t0)                       # 1152 0x02200
    ld s5, 24(t0)                       # 1153 0x02204
    addi s5, s5, -1                     # 1154 0x02208
    ld s6, 112(t0)                      # 1155 0x0220c
    lui t0, 0x1                         # 1156 0x02210
    addi t0, t0, 1536                   # 1157 0x02214
    lui t1, 0x1                         # 1158 0x02218
    addi t1, t1, 1920                   # 1159 0x0221c
wl_wbuf_zero:
    sd zero, 0(t0)                      # 1160 0x02220
    addi t0, t0, 8                      # 1161 0x02224
    bltu t0, t1, wl_wbuf_zero           # 1162 0x02228
    slli t0, s0, 8                      # 1163 0x0222c
    ori t0, t0, 28                      # 1164 0x02230
    slli t1, s1, 12                     # 1165 0x02234
    or t0, t0, t1                       # 1166 0x02238
    slli t1, s2, 24                     # 1167 0x0223c
    or t0, t0, t1                       # 1168 0x02240
    lui t1, 0x1                         # 1169 0x02244
    addi t1, t1, 1536                   # 1170 0x02248
    sd t0, 0(t1)                        # 1171 0x0224c
    addi s8, zero, 0                    # 1172 0x02250
    addi s7, zero, 0                    # 1173 0x02254
wl_loop:
    lui t0, 0x1                         # 1174 0x02258
    slli t1, s0, 8                      # 1175 0x0225c
    ori t1, t1, 5                       # 1176 0x02260
    slli t2, s1, 12                     # 1177 0x02264
    or t1, t1, t2                       # 1178 0x02268
    slli t2, s7, 24                     # 1179 0x0226c
    or t1, t1, t2                       # 1180 0x02270
    sd t1, 0(t0)                        # 1181 0x02274
    sd s2, 8(t0)                        # 1182 0x02278
    ld t1, 0(zero)                      # 1183 0x0227c
    ld t2, 8(zero)                      # 1184 0x02280
    sd t1, 16(t0)                       # 1185 0x02284
    sd t2, 24(t0)                       # 1186 0x02288
    sd zero, 32(t0)                     # 1187 0x0228c
    sd zero, 40(t0)                     # 1188 0x02290
    sd zero, 48(t0)                     # 1189 0x02294
    sd zero, 56(t0)                     # 1190 0x02298
    addi t0, zero, 0                    # 1191 0x0229c
    lui a0, 0x1                         # 1192 0x022a0
    addi a1, zero, 64                   # 1193 0x022a4
    lui a2, 0x1                         # 1194 0x022a8
    addi a2, a2, 64                     # 1195 0x022ac
    ecall                               # 1196 0x022b0
    jal ra, hout_nodec                  # 1197 0x022b4
    slli s9, s0, 8                      # 1198 0x022b8
    ori s9, s9, 24                      # 1199 0x022bc
    slli t0, s1, 12                     # 1200 0x022c0
    or s9, s9, t0                       # 1201 0x022c4
    slli t0, s7, 24                     # 1202 0x022c8
    or s9, s9, t0                       # 1203 0x022cc
    beq s3, zero, wl_no_tap             # 1204 0x022d0
    slli t0, s7, 3                      # 1205 0x022d4
    lui t1, 0x1                         # 1206 0x022d8
    addi t1, t1, 1280                   # 1207 0x022dc
    add t1, t1, t0                      # 1208 0x022e0
    ld a7, 0(t1)                        # 1209 0x022e4
    addi a3, s9, 0                      # 1210 0x022e8
    addi a4, s2, 0                      # 1211 0x022ec
    addi a5, zero, 32                   # 1212 0x022f0
    addi a6, zero, 0                    # 1213 0x022f4
    jal ra, run_chain_c                 # 1214 0x022f8
    add t0, s6, s7                      # 1215 0x022fc
    slli t0, t0, 5                      # 1216 0x02300
    lui t1, 0x2                         # 1217 0x02304
    add t1, t1, t0                      # 1218 0x02308
    sd a0, 0(t1)                        # 1219 0x0230c
    sd a1, 8(t1)                        # 1220 0x02310
    sd a2, 16(t1)                       # 1221 0x02314
    slli t0, s7, 3                      # 1222 0x02318
    lui t1, 0x1                         # 1223 0x0231c
    addi t1, t1, 1280                   # 1224 0x02320
    add t1, t1, t0                      # 1225 0x02324
    ld a6, 0(t1)                        # 1226 0x02328
    sub a7, s5, a6                      # 1227 0x0232c
    addi a3, s9, 0                      # 1228 0x02330
    addi a4, s2, 0                      # 1229 0x02334
    addi a5, zero, 32                   # 1230 0x02338
    jal ra, run_chain_c                 # 1231 0x0233c
    jal zero, wl_store_end              # 1232 0x02340
wl_no_tap:
    addi a3, s9, 0                      # 1233 0x02344
    addi a4, s2, 0                      # 1234 0x02348
    addi a5, zero, 32                   # 1235 0x0234c
    addi a6, zero, 0                    # 1236 0x02350
    addi a7, s5, 0                      # 1237 0x02354
    jal ra, run_chain_c                 # 1238 0x02358
wl_store_end:
    slli t0, s7, 4                      # 1239 0x0235c
    lui t1, 0x1                         # 1240 0x02360
    addi t1, t1, 1544                   # 1241 0x02364
    add t1, t1, t0                      # 1242 0x02368
    sd a0, 0(t1)                        # 1243 0x0236c
    andi t2, a2, 3                      # 1244 0x02370
    slli t2, t2, 62                     # 1245 0x02374
    or t2, a1, t2                       # 1246 0x02378
    sd t2, 8(t1)                        # 1247 0x0237c
    srli t2, a2, 2                      # 1248 0x02380
    sll t2, t2, s7                      # 1249 0x02384
    or s8, s8, t2                       # 1250 0x02388
    addi s7, s7, 1                      # 1251 0x0238c
    bltu s7, s4, wl_loop                # 1252 0x02390
    lui t0, 0x1                         # 1253 0x02394
    addi t0, t0, 1536                   # 1254 0x02398
    sd s8, 376(t0)                      # 1255 0x0239c
    addi t0, zero, 0                    # 1256 0x023a0
    lui a0, 0x1                         # 1257 0x023a4
    addi a0, a0, 1536                   # 1258 0x023a8
    addi a1, zero, 384                  # 1259 0x023ac
    lui a2, 0x1                         # 1260 0x023b0
    addi a2, a2, 64                     # 1261 0x023b4
    ecall                               # 1262 0x023b8
    jal ra, hout_nodem                  # 1263 0x023bc
    ld ra, 0(sp)                        # 1264 0x023c0
    ld s0, 8(sp)                        # 1265 0x023c4
    ld s1, 16(sp)                       # 1266 0x023c8
    ld s2, 24(sp)                       # 1267 0x023cc
    ld s3, 32(sp)                       # 1268 0x023d0
    ld s4, 40(sp)                       # 1269 0x023d4
    ld s5, 48(sp)                       # 1270 0x023d8
    ld s6, 56(sp)                       # 1271 0x023dc
    ld s7, 64(sp)                       # 1272 0x023e0
    ld s8, 72(sp)                       # 1273 0x023e4
    ld s9, 80(sp)                       # 1274 0x023e8
    addi sp, sp, 112                    # 1275 0x023ec
    jalr zero, 0(ra)                    # 1276 0x023f0
ht_sign:
    addi sp, sp, -128                   # 1277 0x023f4
    sd ra, 0(sp)                        # 1278 0x023f8
    sd s0, 8(sp)                        # 1279 0x023fc
    sd s1, 16(sp)                       # 1280 0x02400
    sd s2, 24(sp)                       # 1281 0x02404
    sd s3, 32(sp)                       # 1282 0x02408
    sd s4, 40(sp)                       # 1283 0x0240c
    sd s5, 48(sp)                       # 1284 0x02410
    sd s6, 56(sp)                       # 1285 0x02414
    sd s7, 64(sp)                       # 1286 0x02418
    sd s8, 72(sp)                       # 1287 0x0241c
    sd s9, 80(sp)                       # 1288 0x02420
    sd s10, 88(sp)                      # 1289 0x02424
    sd s11, 96(sp)                      # 1290 0x02428
    addi s0, zero, 0                    # 1291 0x0242c
hs_layer_loop:
    lui s1, 0x1000                      # 1292 0x02430
    addi s1, s1, -848                   # 1293 0x02434
    slli t0, s0, 7                      # 1294 0x02438
    add s1, s1, t0                      # 1295 0x0243c
    ld s11, 0(s1)                       # 1296 0x02440
    ld t0, 96(s1)                       # 1297 0x02444
    lui t1, 0x1                         # 1298 0x02448
    addi t1, t1, 256                    # 1299 0x0244c
    ld t2, 0(t1)                        # 1300 0x02450
    srl t3, t2, t0                      # 1301 0x02454
    addi t4, zero, 1                    # 1302 0x02458
    sll t4, t4, s11                     # 1303 0x0245c
    addi t4, t4, -1                     # 1304 0x02460
    and s2, t3, t4                      # 1305 0x02464
    add t0, t0, s11                     # 1306 0x02468
    srl s3, t2, t0                      # 1307 0x0246c
    addi a0, s0, 0                      # 1308 0x02470
    xori a1, s2, 1                      # 1309 0x02474
    addi a2, s3, 0                      # 1310 0x02478
    addi a3, zero, 0                    # 1311 0x0247c
    jal ra, wots_leaf_sign              # 1312 0x02480
    lui t0, 0x2                         # 1313 0x02484
    addi t0, t0, -1536                  # 1314 0x02488
    sd a0, 0(t0)                        # 1315 0x0248c
    sd a1, 8(t0)                        # 1316 0x02490
    sd a2, 16(t0)                       # 1317 0x02494
    ld t1, 88(s1)                       # 1318 0x02498
    addi t2, zero, 1                    # 1319 0x0249c
    sll t2, t2, t1                      # 1320 0x024a0
    addi t2, t2, -1                     # 1321 0x024a4
    and s6, a0, t2                      # 1322 0x024a8
    lui t0, 0x1                         # 1323 0x024ac
    sd s3, 8(t0)                        # 1324 0x024b0
    lui t1, 0x1                         # 1325 0x024b4
    addi t1, t1, 128                    # 1326 0x024b8
    ld t2, 0(t1)                        # 1327 0x024bc
    sd t2, 16(t0)                       # 1328 0x024c0
    ld t2, 8(t1)                        # 1329 0x024c4
    sd t2, 24(t0)                       # 1330 0x024c8
    ld t2, 16(t1)                       # 1331 0x024cc
    sd t2, 32(t0)                       # 1332 0x024d0
    ld t2, 24(t1)                       # 1333 0x024d4
    sd t2, 40(t0)                       # 1334 0x024d8
    sd zero, 48(t0)                     # 1335 0x024dc
    sd zero, 56(t0)                     # 1336 0x024e0
    slli s7, s0, 8                      # 1337 0x024e4
    ori s7, s7, 36                      # 1338 0x024e8
    slli t0, s2, 12                     # 1339 0x024ec
    or s7, s7, t0                       # 1340 0x024f0
    addi s4, zero, 0                    # 1341 0x024f4
    ld s5, 104(s1)                      # 1342 0x024f8
hs_grind_loop:
    lui t0, 0x1                         # 1343 0x024fc
    slli t1, s4, 24                     # 1344 0x02500
    or t1, s7, t1                       # 1345 0x02504
    sd t1, 0(t0)                        # 1346 0x02508
    addi t0, zero, 0                    # 1347 0x0250c
    lui a0, 0x1                         # 1348 0x02510
    addi a1, zero, 64                   # 1349 0x02514
    lui a2, 0x1                         # 1350 0x02518
    addi a2, a2, 64                     # 1351 0x0251c
    ecall                               # 1352 0x02520
    addi a0, s0, 0                      # 1353 0x02524
    addi a1, zero, 1                    # 1354 0x02528
    addi a2, s6, 0                      # 1355 0x0252c
    jal ra, wots_eval_digest            # 1356 0x02530
    bne a0, zero, hs_grind_ok           # 1357 0x02534
    addi s4, s4, 1                      # 1358 0x02538
    bltu s4, s5, hs_grind_loop          # 1359 0x0253c
    addi a0, zero, 1                    # 1360 0x02540
    jal zero, hs_exit                   # 1361 0x02544
hs_grind_ok:
    slli t0, s0, 3                      # 1362 0x02548
    lui t1, 0x1                         # 1363 0x0254c
    addi t1, t1, 192                    # 1364 0x02550
    add t1, t1, t0                      # 1365 0x02554
    sd s4, 0(t1)                        # 1366 0x02558
    addi s4, zero, 0                    # 1367 0x0255c
    ld s5, 8(s1)                        # 1368 0x02560
hs_tree_loop:
    xori t0, s2, 1                      # 1369 0x02564
    bne s4, t0, hs_compute_leaf         # 1370 0x02568
    lui t0, 0x2                         # 1371 0x0256c
    addi t0, t0, -1536                  # 1372 0x02570
    ld s6, 0(t0)                        # 1373 0x02574
    ld s7, 8(t0)                        # 1374 0x02578
    ld s8, 16(t0)                       # 1375 0x0257c
    jal zero, hs_have_leaf              # 1376 0x02580
hs_compute_leaf:
    addi a0, s0, 0                      # 1377 0x02584
    addi a1, s4, 0                      # 1378 0x02588
    addi a2, s3, 0                      # 1379 0x0258c
    sub a3, s4, s2                      # 1380 0x02590
    sltiu a3, a3, 1                     # 1381 0x02594
    jal ra, wots_leaf_sign              # 1382 0x02598
    addi s6, a0, 0                      # 1383 0x0259c
    addi s7, a1, 0                      # 1384 0x025a0
    addi s8, a2, 0                      # 1385 0x025a4
hs_have_leaf:
    addi s9, zero, 0                    # 1386 0x025a8
    addi s10, s4, 0                     # 1387 0x025ac
hs_stack_loop:
    srl t0, s2, s9                      # 1388 0x025b0
    xori t0, t0, 1                      # 1389 0x025b4
    bne s10, t0, hs_no_auth_tap         # 1390 0x025b8
    ld t1, 120(s1)                      # 1391 0x025bc
    add t1, t1, s9                      # 1392 0x025c0
    slli t1, t1, 5                      # 1393 0x025c4
    lui t2, 0x2                         # 1394 0x025c8
    add t1, t1, t2                      # 1395 0x025cc
    addi t3, s6, 0                      # 1396 0x025d0
    bne s9, zero, hs_auth_store         # 1397 0x025d4
    ld t4, 88(s1)                       # 1398 0x025d8
    srl t3, t3, t4                      # 1399 0x025dc
    sll t3, t3, t4                      # 1400 0x025e0
hs_auth_store:
    sd t3, 0(t1)                        # 1401 0x025e4
    sd s7, 8(t1)                        # 1402 0x025e8
    sd s8, 16(t1)                       # 1403 0x025ec
hs_no_auth_tap:
    andi t0, s10, 1                     # 1404 0x025f0
    bne t0, zero, hs_stack_merge        # 1405 0x025f4
    slli t0, s9, 5                      # 1406 0x025f8
    lui t1, 0x2                         # 1407 0x025fc
    addi t1, t1, -1280                  # 1408 0x02600
    add t1, t1, t0                      # 1409 0x02604
    sd s6, 0(t1)                        # 1410 0x02608
    sd s7, 8(t1)                        # 1411 0x0260c
    sd s8, 16(t1)                       # 1412 0x02610
    jal zero, hs_tree_next              # 1413 0x02614
hs_stack_merge:
    slli t0, s9, 5                      # 1414 0x02618
    lui t1, 0x2                         # 1415 0x0261c
    addi t1, t1, -1280                  # 1416 0x02620
    add t1, t1, t0                      # 1417 0x02624
    ld a2, 0(t1)                        # 1418 0x02628
    ld a3, 8(t1)                        # 1419 0x0262c
    ld a4, 16(t1)                       # 1420 0x02630
    addi a5, s6, 0                      # 1421 0x02634
    addi a6, s7, 0                      # 1422 0x02638
    addi a7, s8, 0                      # 1423 0x0263c
    srli s10, s10, 1                    # 1424 0x02640
    addi s9, s9, 1                      # 1425 0x02644
    slli a0, s0, 8                      # 1426 0x02648
    ori a0, a0, 32                      # 1427 0x0264c
    slli t0, s9, 12                     # 1428 0x02650
    or a0, a0, t0                       # 1429 0x02654
    slli t0, s10, 16                    # 1430 0x02658
    or a0, a0, t0                       # 1431 0x0265c
    addi a1, s3, 0                      # 1432 0x02660
    jal ra, hash_merge_m                # 1433 0x02664
    beq s9, s11, hs_root_ready          # 1434 0x02668
    jal ra, hout_nodem                  # 1435 0x0266c
    addi s6, a0, 0                      # 1436 0x02670
    addi s7, a1, 0                      # 1437 0x02674
    addi s8, a2, 0                      # 1438 0x02678
    jal zero, hs_stack_loop             # 1439 0x0267c
hs_root_ready:
    lui t0, 0x1                         # 1440 0x02680
    addi t0, t0, 64                     # 1441 0x02684
    lui t1, 0x1                         # 1442 0x02688
    addi t1, t1, 128                    # 1443 0x0268c
    ld t2, 0(t0)                        # 1444 0x02690
    sd t2, 0(t1)                        # 1445 0x02694
    ld t2, 8(t0)                        # 1446 0x02698
    sd t2, 8(t1)                        # 1447 0x0269c
    ld t2, 16(t0)                       # 1448 0x026a0
    sd t2, 16(t1)                       # 1449 0x026a4
    ld t2, 24(t0)                       # 1450 0x026a8
    sd t2, 24(t1)                       # 1451 0x026ac
hs_tree_next:
    addi s4, s4, 1                      # 1452 0x026b0
    bltu s4, s5, hs_tree_loop           # 1453 0x026b4
    addi s0, s0, 1                      # 1454 0x026b8
    addi t0, zero, 3                    # 1455 0x026bc
    bltu s0, t0, hs_layer_loop          # 1456 0x026c0
    jal ra, gc_l3                       # 1457 0x026c4
hs_exit:
    ld ra, 0(sp)                        # 1458 0x026c8
    ld s0, 8(sp)                        # 1459 0x026cc
    ld s1, 16(sp)                       # 1460 0x026d0
    ld s2, 24(sp)                       # 1461 0x026d4
    ld s3, 32(sp)                       # 1462 0x026d8
    ld s4, 40(sp)                       # 1463 0x026dc
    ld s5, 48(sp)                       # 1464 0x026e0
    ld s6, 56(sp)                       # 1465 0x026e4
    ld s7, 64(sp)                       # 1466 0x026e8
    ld s8, 72(sp)                       # 1467 0x026ec
    ld s9, 80(sp)                       # 1468 0x026f0
    ld s10, 88(sp)                      # 1469 0x026f4
    ld s11, 96(sp)                      # 1470 0x026f8
    addi sp, sp, 128                    # 1471 0x026fc
    jalr zero, 0(ra)                    # 1472 0x02700
gc_tb:
    addi sp, sp, -128                   # 1473 0x02704
    addi s0, zero, 0                    # 1474 0x02708
    lui s1, 0x20                        # 1475 0x0270c
    lui s2, 0x22                        # 1476 0x02710
gc_tb__4:
    addi a0, zero, 3                    # 1477 0x02714
    addi a1, s0, 0                      # 1478 0x02718
    addi a2, zero, 0                    # 1479 0x0271c
    addi a3, zero, 0                    # 1480 0x02720
    jal ra, wots_leaf_sign              # 1481 0x02724
    slli t0, s0, 5                      # 1482 0x02728
    add t0, t0, s2                      # 1483 0x0272c
    sd a0, 0(t0)                        # 1484 0x02730
    sd a1, 8(t0)                        # 1485 0x02734
    sd a2, 16(t0)                       # 1486 0x02738
    addi s0, s0, 1                      # 1487 0x0273c
    addi t0, zero, 256                  # 1488 0x02740
    bltu s0, t0, gc_tb__4               # 1489 0x02744
    addi s3, zero, 128                  # 1490 0x02748
    addi s4, zero, 1                    # 1491 0x0274c
gc_tb__19:
    addi s5, zero, 0                    # 1492 0x02750
gc_tb__20:
    add s6, s3, s5                      # 1493 0x02754
    slli t0, s6, 6                      # 1494 0x02758
    add t0, t0, s1                      # 1495 0x0275c
    ld a2, 0(t0)                        # 1496 0x02760
    ld a3, 8(t0)                        # 1497 0x02764
    ld a4, 16(t0)                       # 1498 0x02768
    ld a5, 32(t0)                       # 1499 0x0276c
    ld a6, 40(t0)                       # 1500 0x02770
    ld a7, 48(t0)                       # 1501 0x02774
    slli a0, s4, 12                     # 1502 0x02778
    ori a0, a0, 800                     # 1503 0x0277c
    slli t1, s5, 16                     # 1504 0x02780
    or a0, a0, t1                       # 1505 0x02784
    addi a1, zero, 0                    # 1506 0x02788
    jal ra, hash_merge_m                # 1507 0x0278c
    jal ra, hout_nodem                  # 1508 0x02790
    slli t0, s6, 5                      # 1509 0x02794
    add t0, t0, s1                      # 1510 0x02798
    sd a0, 0(t0)                        # 1511 0x0279c
    sd a1, 8(t0)                        # 1512 0x027a0
    sd a2, 16(t0)                       # 1513 0x027a4
    addi s5, s5, 1                      # 1514 0x027a8
    bltu s5, s3, gc_tb__20              # 1515 0x027ac
    srli s3, s3, 1                      # 1516 0x027b0
    addi s4, s4, 1                      # 1517 0x027b4
    addi t0, zero, 2                    # 1518 0x027b8
    bgeu s3, t0, gc_tb__19              # 1519 0x027bc
    addi sp, sp, 128                    # 1520 0x027c0
    lui t0, 0x1                         # 1521 0x027c4
    jal zero, start__1                  # 1522 0x027c8
gc_gx:
    lui t0, 0x1                         # 1523 0x027cc
    ld t2, 96(t0)                       # 1524 0x027d0
    srli t3, t2, 36                     # 1525 0x027d4
    andi t3, t3, 1                      # 1526 0x027d8
    slli t3, t3, 5                      # 1527 0x027dc
    lui t4, 0x20                        # 1528 0x027e0
    addi t4, t4, 96                     # 1529 0x027e4
    sub t3, t4, t3                      # 1530 0x027e8
    ld t3, 0(t3)                        # 1531 0x027ec
    slli t3, t3, 48                     # 1532 0x027f0
    xor t2, t2, t3                      # 1533 0x027f4
    sd t2, 96(t0)                       # 1534 0x027f8
    jal zero, check_hmsg                # 1535 0x027fc
gc_l3:
    lui s1, 0x1000                      # 1536 0x02800
    addi s1, s1, -848                   # 1537 0x02804
    slli t0, s0, 7                      # 1538 0x02808
    add s1, s1, t0                      # 1539 0x0280c
    ld s11, 0(s1)                       # 1540 0x02810
    ld t0, 96(s1)                       # 1541 0x02814
    lui t1, 0x1                         # 1542 0x02818
    addi t1, t1, 256                    # 1543 0x0281c
    ld t2, 0(t1)                        # 1544 0x02820
    srl t3, t2, t0                      # 1545 0x02824
    addi t4, zero, 1                    # 1546 0x02828
    sll t4, t4, s11                     # 1547 0x0282c
    addi t4, t4, -1                     # 1548 0x02830
    and s2, t3, t4                      # 1549 0x02834
    add t0, t0, s11                     # 1550 0x02838
    srl s3, t2, t0                      # 1551 0x0283c
    addi a0, s0, 0                      # 1552 0x02840
    xori a1, s2, 1                      # 1553 0x02844
    addi a2, s3, 0                      # 1554 0x02848
    addi a3, zero, 0                    # 1555 0x0284c
    slli t0, a1, 5                      # 1556 0x02850
    lui t1, 0x22                        # 1557 0x02854
    add t0, t0, t1                      # 1558 0x02858
    ld a0, 0(t0)                        # 1559 0x0285c
    ld a1, 8(t0)                        # 1560 0x02860
    ld a2, 16(t0)                       # 1561 0x02864
    lui t0, 0x2                         # 1562 0x02868
    addi t0, t0, -1536                  # 1563 0x0286c
    sd a0, 0(t0)                        # 1564 0x02870
    sd a1, 8(t0)                        # 1565 0x02874
    sd a2, 16(t0)                       # 1566 0x02878
    ld t1, 88(s1)                       # 1567 0x0287c
    addi t2, zero, 1                    # 1568 0x02880
    sll t2, t2, t1                      # 1569 0x02884
    addi t2, t2, -1                     # 1570 0x02888
    and s6, a0, t2                      # 1571 0x0288c
    lui t0, 0x1                         # 1572 0x02890
    sd s3, 8(t0)                        # 1573 0x02894
    lui t1, 0x1                         # 1574 0x02898
    addi t1, t1, 128                    # 1575 0x0289c
    ld t2, 0(t1)                        # 1576 0x028a0
    sd t2, 16(t0)                       # 1577 0x028a4
    ld t2, 8(t1)                        # 1578 0x028a8
    sd t2, 24(t0)                       # 1579 0x028ac
    ld t2, 16(t1)                       # 1580 0x028b0
    sd t2, 32(t0)                       # 1581 0x028b4
    ld t2, 24(t1)                       # 1582 0x028b8
    sd t2, 40(t0)                       # 1583 0x028bc
    sd zero, 48(t0)                     # 1584 0x028c0
    sd zero, 56(t0)                     # 1585 0x028c4
    slli s7, s0, 8                      # 1586 0x028c8
    ori s7, s7, 36                      # 1587 0x028cc
    slli t0, s2, 12                     # 1588 0x028d0
    or s7, s7, t0                       # 1589 0x028d4
    addi s4, zero, 0                    # 1590 0x028d8
    ld s5, 104(s1)                      # 1591 0x028dc
gc_l3__56:
    lui t0, 0x1                         # 1592 0x028e0
    slli t1, s4, 24                     # 1593 0x028e4
    or t1, s7, t1                       # 1594 0x028e8
    sd t1, 0(t0)                        # 1595 0x028ec
    addi t0, zero, 0                    # 1596 0x028f0
    lui a0, 0x1                         # 1597 0x028f4
    addi a1, zero, 64                   # 1598 0x028f8
    lui a2, 0x1                         # 1599 0x028fc
    addi a2, a2, 64                     # 1600 0x02900
    ecall                               # 1601 0x02904
    addi a0, s0, 0                      # 1602 0x02908
    addi a1, zero, 1                    # 1603 0x0290c
    addi a2, s6, 0                      # 1604 0x02910
    jal ra, wots_eval_digest            # 1605 0x02914
    bne a0, zero, gc_l3__75             # 1606 0x02918
    addi s4, s4, 1                      # 1607 0x0291c
    bltu s4, s5, gc_l3__56              # 1608 0x02920
    addi a0, zero, 1                    # 1609 0x02924
    jal zero, hs_exit                   # 1610 0x02928
gc_l3__75:
    slli t0, s0, 3                      # 1611 0x0292c
    lui t1, 0x1                         # 1612 0x02930
    addi t1, t1, 192                    # 1613 0x02934
    add t1, t1, t0                      # 1614 0x02938
    sd s4, 0(t1)                        # 1615 0x0293c
    addi s4, zero, 0                    # 1616 0x02940
    addi a0, s0, 0                      # 1617 0x02944
    addi a1, s2, 0                      # 1618 0x02948
    addi a2, s3, 0                      # 1619 0x0294c
    addi a3, zero, 1                    # 1620 0x02950
    jal ra, wots_leaf_sign              # 1621 0x02954
    addi s9, zero, 0                    # 1622 0x02958
    addi s8, zero, 256                  # 1623 0x0295c
gc_l3__88:
    srl t0, s2, s9                      # 1624 0x02960
    xori t0, t0, 1                      # 1625 0x02964
    add t0, t0, s8                      # 1626 0x02968
    slli t0, t0, 5                      # 1627 0x0296c
    lui t1, 0x20                        # 1628 0x02970
    add t0, t0, t1                      # 1629 0x02974
    ld t3, 0(t0)                        # 1630 0x02978
    ld t4, 8(t0)                        # 1631 0x0297c
    ld t5, 16(t0)                       # 1632 0x02980
    bne s9, zero, gc_l3__101            # 1633 0x02984
    ld t6, 88(s1)                       # 1634 0x02988
    srl t3, t3, t6                      # 1635 0x0298c
    sll t3, t3, t6                      # 1636 0x02990
gc_l3__101:
    addi t6, zero, 7                    # 1637 0x02994
    bne s9, t6, gc_l3__105              # 1638 0x02998
    srli t3, t3, 16                     # 1639 0x0299c
    slli t3, t3, 16                     # 1640 0x029a0
gc_l3__105:
    ld t1, 120(s1)                      # 1641 0x029a4
    add t1, t1, s9                      # 1642 0x029a8
    slli t1, t1, 5                      # 1643 0x029ac
    lui t2, 0x2                         # 1644 0x029b0
    add t1, t1, t2                      # 1645 0x029b4
    sd t3, 0(t1)                        # 1646 0x029b8
    sd t4, 8(t1)                        # 1647 0x029bc
    sd t5, 16(t1)                       # 1648 0x029c0
    srli s8, s8, 1                      # 1649 0x029c4
    addi s9, s9, 1                      # 1650 0x029c8
    bltu s9, s11, gc_l3__88             # 1651 0x029cc
    addi a0, zero, 0                    # 1652 0x029d0
    jal zero, hs_exit                   # 1653 0x029d4
pack_sig2:
    addi sp, sp, -64                    # 1654 0x029d8
    sd ra, 0(sp)                        # 1655 0x029dc
    sd s0, 8(sp)                        # 1656 0x029e0
    sd s1, 16(sp)                       # 1657 0x029e4
    sd s2, 24(sp)                       # 1658 0x029e8
    sd s3, 32(sp)                       # 1659 0x029ec
    sd s4, 40(sp)                       # 1660 0x029f0
    sd s5, 48(sp)                       # 1661 0x029f4
    lui t0, 0x2                         # 1662 0x029f8
    addi t0, t0, -2048                  # 1663 0x029fc
    addi t1, t0, 112                    # 1664 0x02a00
p2_mid_zero:
    sd zero, 0(t0)                      # 1665 0x02a04
    addi t0, t0, 8                      # 1666 0x02a08
    bltu t0, t1, p2_mid_zero            # 1667 0x02a0c
    addi s0, zero, 80                   # 1668 0x02a10
    lui s1, 0x2                         # 1669 0x02a14
    addi s2, zero, 0                    # 1670 0x02a18
    addi s3, zero, 135                  # 1671 0x02a1c
    addi s4, zero, 0                    # 1672 0x02a20
p2_chain_loop:
    addi a0, s0, 0                      # 1673 0x02a24
    ld a1, 0(s1)                        # 1674 0x02a28
    addi a2, zero, 8                    # 1675 0x02a2c
    jal ra, store_le_bytes              # 1676 0x02a30
    addi a0, s0, 8                      # 1677 0x02a34
    ld s5, 8(s1)                        # 1678 0x02a38
    addi a1, s5, 0                      # 1679 0x02a3c
    addi a2, zero, 7                    # 1680 0x02a40
    jal ra, store_le_bytes              # 1681 0x02a44
    addi a0, s4, 0                      # 1682 0x02a48
    slli a1, s5, 7                      # 1683 0x02a4c
    srli a1, a1, 63                     # 1684 0x02a50
    jal ra, bit_put                     # 1685 0x02a54
    addi s0, s0, 15                     # 1686 0x02a58
    addi s1, s1, 32                     # 1687 0x02a5c
    addi s4, s4, 1                      # 1688 0x02a60
    addi s2, s2, 1                      # 1689 0x02a64
    bltu s2, s3, p2_chain_loop          # 1690 0x02a68
    addi s2, zero, 0                    # 1691 0x02a6c
    addi s3, zero, 42                   # 1692 0x02a70
p2_merkle_loop:
    addi s5, zero, 15                   # 1693 0x02a74  PATCH: pack_sig2: carried slot 5: P (was `addi s5, zero, 13`)
    addi t0, zero, 5                    # 1694 0x02a78
    beq s2, t0, p2_m_carried            # 1695 0x02a7c
    addi s5, zero, 15                   # 1696 0x02a80  PATCH: pack_sig2: carried slot 15: P (was `addi s5, zero, 13`)
    addi t0, zero, 15                   # 1697 0x02a84
    beq s2, t0, p2_m_carried            # 1698 0x02a88
    addi s5, zero, 15                   # 1699 0x02a8c  PATCH: pack_sig2: carried slot 25: P (was `addi s5, zero, 12`)
    addi t0, zero, 25                   # 1700 0x02a90
    beq s2, t0, p2_m_carried            # 1701 0x02a94
    addi s5, zero, 15                   # 1702 0x02a98  PATCH: pack_sig2: carried slot 34: P (was `addi s5, zero, 11`)
    addi t0, zero, 34                   # 1703 0x02a9c
    beq s2, t0, p2_m_carried            # 1704 0x02aa0
    addi s5, zero, 16                   # 1705 0x02aa4
    addi t0, zero, 41                   # 1706 0x02aa8
    beq s2, t0, p2_m_carried            # 1707 0x02aac
p2_m_uncarried:
    addi a0, s0, 0                      # 1708 0x02ab0
    ld a1, 0(s1)                        # 1709 0x02ab4
    addi a2, zero, 8                    # 1710 0x02ab8
    jal ra, store_le_bytes              # 1711 0x02abc
    addi a0, s0, 8                      # 1712 0x02ac0
    ld s5, 8(s1)                        # 1713 0x02ac4
    addi a1, s5, 0                      # 1714 0x02ac8
    addi a2, zero, 6                    # 1715 0x02acc
    jal ra, store_le_bytes              # 1716 0x02ad0
    addi a0, s4, 0                      # 1717 0x02ad4
    slli a1, s5, 8                      # 1718 0x02ad8
    srli a1, a1, 56                     # 1719 0x02adc
    jal ra, bit_put                     # 1720 0x02ae0
    addi s0, s0, 14                     # 1721 0x02ae4
    addi s4, s4, 8                      # 1722 0x02ae8
    jal zero, p2_m_next                 # 1723 0x02aec
p2_m_carried:
    ld t1, 0(s1)                        # 1724 0x02af0
    ld t2, 8(s1)                        # 1725 0x02af4
    addi t3, zero, 64                   # 1726 0x02af8
    sub t3, t3, s5                      # 1727 0x02afc
    srl t4, t1, s5                      # 1728 0x02b00
    sll t5, t2, t3                      # 1729 0x02b04
    or t4, t4, t5                       # 1730 0x02b08
    srl t6, t2, s5                      # 1731 0x02b0c
    sd t6, 56(sp)                       # 1732 0x02b10
    addi a0, s0, 0                      # 1733 0x02b14
    addi a1, t4, 0                      # 1734 0x02b18
    addi a2, zero, 8                    # 1735 0x02b1c
    jal ra, store_le_bytes              # 1736 0x02b20
    addi a0, s0, 8                      # 1737 0x02b24
    ld a1, 56(sp)                       # 1738 0x02b28
    addi a2, zero, 4                    # 1739 0x02b2c
    jal ra, store_le_bytes              # 1740 0x02b30
    ld t1, 8(s1)                        # 1741 0x02b34
    slli t1, t1, 8                      # 1742 0x02b38
    addi t2, s5, 40                     # 1743 0x02b3c
    addi a0, s4, 0                      # 1744 0x02b40
    srl a1, t1, t2                      # 1745 0x02b44
    jal ra, bit_put                     # 1746 0x02b48
    addi s0, s0, 12                     # 1747 0x02b4c
    addi t0, zero, 24                   # 1748 0x02b50
    sub t0, t0, s5                      # 1749 0x02b54
    add s4, s4, t0                      # 1750 0x02b58
p2_m_next:
    addi s1, s1, 32                     # 1751 0x02b5c
    addi s2, s2, 1                      # 1752 0x02b60
    bltu s2, s3, p2_merkle_loop         # 1753 0x02b64
    lui t0, 0x2                         # 1754 0x02b68
    addi t0, t0, -2048                  # 1755 0x02b6c
    lui t1, 0x1                         # 1756 0x02b70
    addi t1, t1, -1413                  # 1757 0x02b74
    addi t2, zero, 0                    # 1758 0x02b78
    addi t3, zero, 59                   # 1759 0x02b7c  PATCH: pack_sig2: 59 middle bytes (was `addi t3, zero, 60`)
p2_mid_copy:
    add t4, t0, t2                      # 1760 0x02b80
    lbu t5, 0(t4)                       # 1761 0x02b84
    add t4, t1, t2                      # 1762 0x02b88
    sb t5, 0(t4)                        # 1763 0x02b8c
    addi t2, t2, 1                      # 1764 0x02b90
    bltu t2, t3, p2_mid_copy            # 1765 0x02b94
    lbu s5, 59(t0)                      # 1766 0x02b98  PATCH: pack_sig2: leftover middle bits = MIDBUF byte 59 (was `lbu s5, 60(t0)`)
    lui t1, 0x1                         # 1767 0x02b9c
    ld t2, 160(t1)                      # 1768 0x02ba0
    ld t3, 168(t1)                      # 1769 0x02ba4
    ld t4, 176(t1)                      # 1770 0x02ba8
    ld a0, 192(t1)                      # 1771 0x02bac
    ld a1, 200(t1)                      # 1772 0x02bb0
    ld a2, 208(t1)                      # 1773 0x02bb4
    ld a3, 216(t1)                      # 1774 0x02bb8
    srli s4, a3, 18                     # 1775 0x02bbc
    addi t0, zero, 17                   # 1776 0x02bc0
    mul s4, s4, t0                      # 1777 0x02bc4
    srli t0, a2, 18                     # 1778 0x02bc8
    add s4, s4, t0                      # 1779 0x02bcc
    addi t0, zero, 22                   # 1780 0x02bd0
    mul s4, s4, t0                      # 1781 0x02bd4
    srli t0, a1, 18                     # 1782 0x02bd8
    add s4, s4, t0                      # 1783 0x02bdc
    addi t0, zero, 22                   # 1784 0x02be0
    mul s4, s4, t0                      # 1785 0x02be4
    srli t0, a0, 18                     # 1786 0x02be8
    add s4, s4, t0                      # 1787 0x02bec
    slli a0, a0, 46                     # 1788 0x02bf0
    srli a0, a0, 46                     # 1789 0x02bf4
    slli a1, a1, 46                     # 1790 0x02bf8
    srli a1, a1, 46                     # 1791 0x02bfc
    slli a2, a2, 46                     # 1792 0x02c00
    srli a2, a2, 46                     # 1793 0x02c04
    slli a3, a3, 46                     # 1794 0x02c08
    srli a3, a3, 46                     # 1795 0x02c0c
    addi a4, t4, 0                      # 1796 0x02c10
    slli a0, a0, 1                      # 1797 0x02c14
    or a4, a4, a0                       # 1798 0x02c18
    slli a1, a1, 19                     # 1799 0x02c1c
    or a4, a4, a1                       # 1800 0x02c20
    slli a2, a2, 37                     # 1801 0x02c24
    or a4, a4, a2                       # 1802 0x02c28
    slli t0, a3, 55                     # 1803 0x02c2c
    or a4, a4, t0                       # 1804 0x02c30
    srli a5, a3, 9                      # 1805 0x02c34
    slli t0, s5, 9                      # 1806 0x02c38
    or a5, a5, t0                       # 1807 0x02c3c
    lui t0, 0x4                         # 1808 0x02c40
    addi t0, t0, -2048                  # 1809 0x02c44
    slli t1, t2, 32                     # 1810 0x02c48
    srli t1, t1, 32                     # 1811 0x02c4c
    sd t1, 0(t0)                        # 1812 0x02c50
    srli t1, t2, 32                     # 1813 0x02c54
    sd t1, 8(t0)                        # 1814 0x02c58
    slli t1, t3, 32                     # 1815 0x02c5c
    srli t1, t1, 32                     # 1816 0x02c60
    sd t1, 16(t0)                       # 1817 0x02c64
    srli t1, t3, 32                     # 1818 0x02c68
    sd t1, 24(t0)                       # 1819 0x02c6c
    slli t1, a4, 32                     # 1820 0x02c70
    srli t1, t1, 32                     # 1821 0x02c74
    sd t1, 32(t0)                       # 1822 0x02c78
    srli t1, a4, 32                     # 1823 0x02c7c
    sd t1, 40(t0)                       # 1824 0x02c80
    sd a5, 48(t0)                       # 1825 0x02c84
    addi t1, t0, 56                     # 1826 0x02c88
    addi t2, t0, 384                    # 1827 0x02c8c
p2_tail_zero:
    sd zero, 0(t1)                      # 1828 0x02c90
    addi t1, t1, 8                      # 1829 0x02c94
    bltu t1, t2, p2_tail_zero           # 1830 0x02c98
    addi a1, s4, 0                      # 1831 0x02c9c
    addi a2, zero, 176                  # 1832 0x02ca0
    addi a3, zero, 176                  # 1833 0x02ca4
    jal ra, sym_horner                  # 1834 0x02ca8
    addi s2, a2, 0                      # 1835 0x02cac
    lui a0, 0xfd0                       # 1836 0x02cb0
    addi a0, a0, -1188                  # 1837 0x02cb4
    jal ra, muladd_u32                  # 1838 0x02cb8
    lui s3, 0x22676                     # 1839 0x02cbc
    addi s3, s3, 497                    # 1840 0x02cc0
    slli s3, s3, 32                     # 1841 0x02cc4
    srli s3, s3, 32                     # 1842 0x02cc8
p2_grp:
    addi a1, zero, 0                    # 1843 0x02ccc
    addi a2, s2, 0                      # 1844 0x02cd0
    addi a3, s2, -3                     # 1845 0x02cd4
    jal ra, sym_horner                  # 1846 0x02cd8
    addi s2, a2, 0                      # 1847 0x02cdc
    addi a0, s3, 0                      # 1848 0x02ce0
    jal ra, muladd_u32                  # 1849 0x02ce4
    bge s2, zero, p2_grp                # 1850 0x02ce8
    lui s0, 0x1                         # 1851 0x02cec
    addi s0, s0, -1354                  # 1852 0x02cf0  PATCH: pack_sig2: tail at wire byte 2662 (was `addi s0, s0, -1353`)
    lui s1, 0x4                         # 1853 0x02cf4
    addi s1, s1, -2048                  # 1854 0x02cf8
    addi s2, zero, 0                    # 1855 0x02cfc
    addi s3, zero, 47                   # 1856 0x02d00
p2_tail_store:
    addi a0, s0, 0                      # 1857 0x02d04
    ld a1, 0(s1)                        # 1858 0x02d08
    addi a2, zero, 4                    # 1859 0x02d0c
    jal ra, store_le_bytes              # 1860 0x02d10
    addi s0, s0, 4                      # 1861 0x02d14
    addi s1, s1, 8                      # 1862 0x02d18
    addi s2, s2, 1                      # 1863 0x02d1c
    bltu s2, s3, p2_tail_store          # 1864 0x02d20
    addi a0, s0, 0                      # 1865 0x02d24
    ld a1, 0(s1)                        # 1866 0x02d28
    addi a2, zero, 1                    # 1867 0x02d2c
    jal ra, store_le_bytes              # 1868 0x02d30
    ld ra, 0(sp)                        # 1869 0x02d34
    ld s0, 8(sp)                        # 1870 0x02d38
    ld s1, 16(sp)                       # 1871 0x02d3c
    ld s2, 24(sp)                       # 1872 0x02d40
    ld s3, 32(sp)                       # 1873 0x02d44
    ld s4, 40(sp)                       # 1874 0x02d48
    ld s5, 48(sp)                       # 1875 0x02d4c
    addi sp, sp, 64                     # 1876 0x02d50
    jalr zero, 0(ra)                    # 1877 0x02d54
sym_horner:
    addi t3, zero, 155                  # 1878 0x02d58
sh_loop:
    slli t0, a2, 5                      # 1879 0x02d5c
    lui t1, 0x2                         # 1880 0x02d60
    add t0, t0, t1                      # 1881 0x02d64
    sltiu t1, a2, 135                   # 1882 0x02d68
    addi t1, t1, 56                     # 1883 0x02d6c
    ld t2, 8(t0)                        # 1884 0x02d70
    srl t2, t2, t1                      # 1885 0x02d74
    slli t1, t2, 2                      # 1886 0x02d78
    add t2, t2, t1                      # 1887 0x02d7c
    ld t1, 16(t0)                       # 1888 0x02d80
    add t2, t2, t1                      # 1889 0x02d84
    mul a1, a1, t3                      # 1890 0x02d88
    add a1, a1, t2                      # 1891 0x02d8c
    addi a2, a2, -1                     # 1892 0x02d90
    bge a2, a3, sh_loop                 # 1893 0x02d94
    jalr zero, 0(ra)                    # 1894 0x02d98
