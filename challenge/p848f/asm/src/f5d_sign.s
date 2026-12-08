# sign: the 2,852-byte dense image's signCode: K's src/f5_sign.s with the dense patch (mk_src.py, from params.py);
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
    jal ra, pack_sig                    #   60 0x010f0
    addi t0, zero, 1                    #   61 0x010f4
    addi a0, zero, 0                    #   62 0x010f8
    ecall                               #   63 0x010fc
sg_fail:
    addi t0, zero, 1                    #   64 0x01100
    addi a0, zero, 1                    #   65 0x01104
    ecall                               #   66 0x01108
hout_nodec:
    lui t0, 0x1                         #   67 0x0110c
    addi t0, t0, 64                     #   68 0x01110
    ld a0, 0(t0)                        #   69 0x01114
    ld a1, 8(t0)                        #   70 0x01118
    slli a1, a1, 5                      #   71 0x0111c
    srli a1, a1, 5                      #   72 0x01120
    ld t1, 16(t0)                       #   73 0x01124
    ld t2, 24(t0)                       #   74 0x01128
    addi a2, zero, 35                   #   75 0x0112c
    remu t1, t1, a2                     #   76 0x01130
    remu t2, t2, a2                     #   77 0x01134
    slli t2, t2, 4                      #   78 0x01138
    add t1, t1, t2                      #   79 0x0113c
    remu a2, t1, a2                     #   80 0x01140
    jalr zero, 0(ra)                    #   81 0x01144
hout_nodem:
    lui t0, 0x1                         #   82 0x01148
    addi t0, t0, 64                     #   83 0x0114c
    ld a0, 0(t0)                        #   84 0x01150
    ld a1, 8(t0)                        #   85 0x01154
    slli a1, a1, 6                      #   86 0x01158
    srli a1, a1, 6                      #   87 0x0115c
    ld t1, 16(t0)                       #   88 0x01160
    ld t2, 24(t0)                       #   89 0x01164
    addi a2, zero, 35                   #   90 0x01168
    remu t1, t1, a2                     #   91 0x0116c
    remu t2, t2, a2                     #   92 0x01170
    slli t2, t2, 4                      #   93 0x01174
    add t1, t1, t2                      #   94 0x01178
    remu a2, t1, a2                     #   95 0x0117c
    jalr zero, 0(ra)                    #   96 0x01180
hash_merge_c:
    lui t1, 0x1                         #   97 0x01184
    sd a0, 0(t1)                        #   98 0x01188
    sd a1, 8(t1)                        #   99 0x0118c
    sd a2, 16(t1)                       #  100 0x01190
    sd a3, 24(t1)                       #  101 0x01194
    sd a5, 32(t1)                       #  102 0x01198
    sd a6, 40(t1)                       #  103 0x0119c
    sd a4, 48(t1)                       #  104 0x011a0
    sd a7, 56(t1)                       #  105 0x011a4
    addi t0, zero, 0                    #  106 0x011a8
    addi a0, t1, 0                      #  107 0x011ac
    addi a1, zero, 64                   #  108 0x011b0
    lui a2, 0x1                         #  109 0x011b4
    addi a2, a2, 64                     #  110 0x011b8
    ecall                               #  111 0x011bc
    jalr zero, 0(ra)                    #  112 0x011c0
hash_merge_m:
    lui t1, 0x1                         #  113 0x011c4
    slli t2, a4, 58                     #  114 0x011c8
    or t2, a3, t2                       #  115 0x011cc
    slli t3, a7, 58                     #  116 0x011d0
    or t3, a6, t3                       #  117 0x011d4
    sd a0, 0(t1)                        #  118 0x011d8
    sd a1, 8(t1)                        #  119 0x011dc
    sd a2, 16(t1)                       #  120 0x011e0
    sd t2, 24(t1)                       #  121 0x011e4
    sd a5, 32(t1)                       #  122 0x011e8
    sd t3, 40(t1)                       #  123 0x011ec
    sd zero, 48(t1)                     #  124 0x011f0
    sd zero, 56(t1)                     #  125 0x011f4
    addi t0, zero, 0                    #  126 0x011f8
    addi a0, t1, 0                      #  127 0x011fc
    addi a1, zero, 64                   #  128 0x01200
    lui a2, 0x1                         #  129 0x01204
    addi a2, a2, 64                     #  130 0x01208
    ecall                               #  131 0x0120c
    jalr zero, 0(ra)                    #  132 0x01210
run_chain_c:
    beq a7, zero, run_chain_c_done      #  133 0x01214
    addi t3, a0, 0                      #  134 0x01218
    addi t4, a1, 0                      #  135 0x0121c
    addi t5, a2, 0                      #  136 0x01220
    lui t6, 0x1                         #  137 0x01224
    sd a4, 8(t6)                        #  138 0x01228
    sd zero, 32(t6)                     #  139 0x0122c
    sd zero, 40(t6)                     #  140 0x01230
    sd zero, 56(t6)                     #  141 0x01234
run_chain_c_loop:
    sll t1, a6, a5                      #  142 0x01238
    or t1, t1, a3                       #  143 0x0123c
    sd t1, 0(t6)                        #  144 0x01240
    sd t3, 16(t6)                       #  145 0x01244
    sd t4, 24(t6)                       #  146 0x01248
    sd t5, 48(t6)                       #  147 0x0124c
    addi t0, zero, 0                    #  148 0x01250
    addi a0, t6, 0                      #  149 0x01254
    addi a1, zero, 64                   #  150 0x01258
    lui a2, 0x1                         #  151 0x0125c
    addi a2, a2, 64                     #  152 0x01260
    ecall                               #  153 0x01264
    ld t3, 0(a2)                        #  154 0x01268
    ld t4, 8(a2)                        #  155 0x0126c
    slli t4, t4, 5                      #  156 0x01270
    srli t4, t4, 5                      #  157 0x01274
    ld t1, 16(a2)                       #  158 0x01278
    ld t2, 24(a2)                       #  159 0x0127c
    addi t5, zero, 35                   #  160 0x01280
    remu t1, t1, t5                     #  161 0x01284
    remu t2, t2, t5                     #  162 0x01288
    slli t2, t2, 4                      #  163 0x0128c
    add t1, t1, t2                      #  164 0x01290
    remu t5, t1, t5                     #  165 0x01294
    addi a6, a6, 1                      #  166 0x01298
    addi a7, a7, -1                     #  167 0x0129c
    bne a7, zero, run_chain_c_loop      #  168 0x012a0
    addi a0, t3, 0                      #  169 0x012a4
    addi a1, t4, 0                      #  170 0x012a8
    addi a2, t5, 0                      #  171 0x012ac
run_chain_c_done:
    jalr zero, 0(ra)                    #  172 0x012b0
unrank_shape:
    lui t0, 0x1000                      #  173 0x012b4
    addi t0, t0, -656                   #  174 0x012b8
    slli t1, a0, 3                      #  175 0x012bc
    add t0, t0, t1                      #  176 0x012c0
    lbu a3, 5(t0)                       #  177 0x012c4
    lbu a4, 6(t0)                       #  178 0x012c8
    lbu t1, 7(t0)                       #  179 0x012cc
    slli t1, t1, 2                      #  180 0x012d0
    lui a5, 0x1000                      #  181 0x012d4
    addi a5, a5, -624                   #  182 0x012d8
    add a5, a5, t1                      #  183 0x012dc
    addi a6, zero, 0                    #  184 0x012e0
unrank_k_loop:
    add t1, t0, a6                      #  185 0x012e4
    lbu t2, 0(t1)                       #  186 0x012e8
    bltu t2, a4, unrank_hi_ok           #  187 0x012ec
    addi t2, a4, 0                      #  188 0x012f0
unrank_hi_ok:
    addi t3, zero, 0                    #  189 0x012f4
    beq t2, zero, unrank_pick_done      #  190 0x012f8
unrank_d_loop:
    sub t4, a4, t3                      #  191 0x012fc
    slli t4, t4, 1                      #  192 0x01300
    add t4, a5, t4                      #  193 0x01304
    lhu t5, 0(t4)                       #  194 0x01308
    bltu a1, t5, unrank_pick_done       #  195 0x0130c
    sub a1, a1, t5                      #  196 0x01310
    addi t3, t3, 1                      #  197 0x01314
    bltu t3, t2, unrank_d_loop          #  198 0x01318
unrank_pick_done:
    slli t4, a6, 3                      #  199 0x0131c
    add t4, a2, t4                      #  200 0x01320
    sd t3, 0(t4)                        #  201 0x01324
    sub a4, a4, t3                      #  202 0x01328
    addi a5, a5, 36                     #  203 0x0132c
    addi a6, a6, 1                      #  204 0x01330
    bltu a6, a3, unrank_k_loop          #  205 0x01334
    jalr zero, 0(ra)                    #  206 0x01338
check_hmsg:
    lui t0, 0x1                         #  207 0x0133c
    addi t0, t0, 96                     #  208 0x01340
    lui t1, 0x1000                      #  209 0x01344
    addi t1, t1, -688                   #  210 0x01348
    ld t2, 0(t0)                        #  211 0x0134c
    srli t2, t2, 37                     #  212 0x01350
    addi t3, zero, 1228                 #  213 0x01354
    bgeu t2, t3, check_hmsg_fail        #  214 0x01358
    ld t2, 16(t0)                       #  215 0x0135c
    ld t3, 0(t1)                        #  216 0x01360
    bgeu t2, t3, check_hmsg_fail        #  217 0x01364
    ld t2, 24(t0)                       #  218 0x01368
    ld t3, 16(t1)                       #  219 0x0136c
    bgeu t2, t3, check_hmsg_fail        #  220 0x01370
    addi a0, zero, 1                    #  221 0x01374
    jalr zero, 0(ra)                    #  222 0x01378
check_hmsg_fail:
    addi a0, zero, 0                    #  223 0x0137c
    jalr zero, 0(ra)                    #  224 0x01380
decode_hmsg:
    addi sp, sp, -64                    #  225 0x01384
    sd ra, 0(sp)                        #  226 0x01388
    sd s0, 8(sp)                        #  227 0x0138c
    sd s1, 16(sp)                       #  228 0x01390
    sd s2, 24(sp)                       #  229 0x01394
    sd s3, 32(sp)                       #  230 0x01398
    sd s4, 40(sp)                       #  231 0x0139c
    lui t0, 0x1                         #  232 0x013a0
    addi t0, t0, 96                     #  233 0x013a4
    ld t1, 0(t0)                        #  234 0x013a8
    slli t1, t1, 27                     #  235 0x013ac
    srli t1, t1, 27                     #  236 0x013b0
    lui t2, 0x1                         #  237 0x013b4
    addi t2, t2, 256                    #  238 0x013b8
    sd t1, 0(t2)                        #  239 0x013bc
    ld t1, 8(t0)                        #  240 0x013c0
    srli t3, t1, 47                     #  241 0x013c4
    andi t3, t3, 31                     #  242 0x013c8
    sd t3, 8(t2)                        #  243 0x013cc
    lui t4, 0x1                         #  244 0x013d0
    addi t4, t4, 272                    #  245 0x013d4
    lui t5, 0x1                         #  246 0x013d8
    addi t5, t5, 368                    #  247 0x013dc
    sd t3, 0(t5)                        #  248 0x013e0
    addi t6, zero, 0                    #  249 0x013e4
    addi a0, zero, 11                   #  250 0x013e8
dec_edges_loop:
    andi a1, t1, 15                     #  251 0x013ec
    slli a2, t6, 3                      #  252 0x013f0
    add a3, t4, a2                      #  253 0x013f4
    sd a1, 0(a3)                        #  254 0x013f8
    andi t3, t3, 15                     #  255 0x013fc
    slli t3, t3, 4                      #  256 0x01400
    or t3, t3, a1                       #  257 0x01404
    add a3, t5, a2                      #  258 0x01408
    sd t3, 8(a3)                        #  259 0x0140c
    srli t1, t1, 4                      #  260 0x01410
    addi t6, t6, 1                      #  261 0x01414
    bltu t6, a0, dec_edges_loop         #  262 0x01418
    andi a1, t1, 7                      #  263 0x0141c
    sd a1, 88(t4)                       #  264 0x01420
    lui t1, 0x1000                      #  265 0x01424
    addi t1, t1, -688                   #  266 0x01428
    ld s0, 16(t0)                       #  267 0x0142c
    ld t2, 8(t1)                        #  268 0x01430
    remu s0, s0, t2                     #  269 0x01434
    addi t2, zero, 375                  #  270 0x01438
    remu a1, s0, t2                     #  271 0x0143c
    divu s0, s0, t2                     #  272 0x01440
    addi a0, zero, 0                    #  273 0x01444
    lui a2, 0x1                         #  274 0x01448
    addi a2, a2, 512                    #  275 0x0144c
    jal ra, unrank_shape                #  276 0x01450
    addi s1, zero, 1                    #  277 0x01454
    addi s2, zero, 5                    #  278 0x01458
dec_gl_hi_loop:
    addi t2, zero, 240                  #  279 0x0145c
    remu a1, s0, t2                     #  280 0x01460
    divu s0, s0, t2                     #  281 0x01464
    addi a0, zero, 1                    #  282 0x01468
    slli a2, s1, 6                      #  283 0x0146c
    lui t3, 0x1                         #  284 0x01470
    addi t3, t3, 512                    #  285 0x01474
    add a2, a2, t3                      #  286 0x01478
    jal ra, unrank_shape                #  287 0x0147c
    addi s1, s1, 1                      #  288 0x01480
    bltu s1, s2, dec_gl_hi_loop         #  289 0x01484
    addi s1, zero, 6                    #  290 0x01488
    addi s2, zero, 7                    #  291 0x0148c
dec_gl_mid_loop:
    addi t2, zero, 240                  #  292 0x01490
    remu a1, s0, t2                     #  293 0x01494
    divu s0, s0, t2                     #  294 0x01498
    addi a0, zero, 1                    #  295 0x0149c
    slli a2, s1, 6                      #  296 0x014a0
    lui t3, 0x1                         #  297 0x014a4
    addi t3, t3, 512                    #  298 0x014a8
    add a2, a2, t3                      #  299 0x014ac
    jal ra, unrank_shape                #  300 0x014b0
    addi s1, s1, 1                      #  301 0x014b4
    bltu s1, s2, dec_gl_mid_loop        #  302 0x014b8
    lui t0, 0x1                         #  303 0x014bc
    addi t0, t0, 96                     #  304 0x014c0
    lui t1, 0x1000                      #  305 0x014c4
    addi t1, t1, -688                   #  306 0x014c8
    ld s0, 24(t0)                       #  307 0x014cc
    ld t2, 24(t1)                       #  308 0x014d0
    remu s0, s0, t2                     #  309 0x014d4
    addi s1, zero, 7                    #  310 0x014d8
    addi s2, zero, 11                   #  311 0x014dc
dec_gl_lo_loop:
    addi t2, zero, 240                  #  312 0x014e0
    remu a1, s0, t2                     #  313 0x014e4
    divu s0, s0, t2                     #  314 0x014e8
    addi a0, zero, 1                    #  315 0x014ec
    slli a2, s1, 6                      #  316 0x014f0
    lui t3, 0x1                         #  317 0x014f4
    addi t3, t3, 512                    #  318 0x014f8
    add a2, a2, t3                      #  319 0x014fc
    jal ra, unrank_shape                #  320 0x01500
    addi s1, s1, 1                      #  321 0x01504
    bltu s1, s2, dec_gl_lo_loop         #  322 0x01508
    addi t2, zero, 1218                 #  323 0x0150c
    remu a1, s0, t2                     #  324 0x01510
    divu s0, s0, t2                     #  325 0x01514
    addi a0, zero, 2                    #  326 0x01518
    lui a2, 0x1                         #  327 0x0151c
    addi a2, a2, 832                    #  328 0x01520
    jal ra, unrank_shape                #  329 0x01524
    addi t2, zero, 510                  #  330 0x01528
    remu a1, s0, t2                     #  331 0x0152c
    addi a0, zero, 3                    #  332 0x01530
    lui a2, 0x1                         #  333 0x01534
    addi a2, a2, 1216                   #  334 0x01538
    jal ra, unrank_shape                #  335 0x0153c
    ld ra, 0(sp)                        #  336 0x01540
    ld s0, 8(sp)                        #  337 0x01544
    ld s1, 16(sp)                       #  338 0x01548
    ld s2, 24(sp)                       #  339 0x0154c
    ld s3, 32(sp)                       #  340 0x01550
    ld s4, 40(sp)                       #  341 0x01554
    addi sp, sp, 64                     #  342 0x01558
    jalr zero, 0(ra)                    #  343 0x0155c
wots_eval_digest:
    jal zero, dense_eval                #  344 0x01560  PATCH: wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`)
sg_entry_shim:
    lui sp, 0x1000                      #  345 0x01564  PATCH: entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `addi t0, t0, 64`)
    addi sp, sp, -1200                  #  346 0x01568  PATCH: entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `ld t3, 0(t0)`)
    jal zero, gc_tb                     #  347 0x0156c  PATCH: entry shim: the base's word 0 called gc_tb; gc_tb returns to word 1 (was `ld t4, 8(t0)`)
    slli t4, t4, 6                      #  348 0x01570
    srli t4, t4, 6                      #  349 0x01574
    ld t1, 16(t0)                       #  350 0x01578
    ld t2, 24(t0)                       #  351 0x0157c
    addi t5, zero, 35                   #  352 0x01580
    remu t1, t1, t5                     #  353 0x01584
    remu t2, t2, t5                     #  354 0x01588
    slli t2, t2, 4                      #  355 0x0158c
    add t1, t1, t2                      #  356 0x01590
    remu t1, t1, t5                     #  357 0x01594
    slli t1, t1, 58                     #  358 0x01598
    or t4, t4, t1                       #  359 0x0159c
    lui t0, 0x1000                      #  360 0x015a0
    addi t0, t0, -1200                  #  361 0x015a4
    slli t1, a0, 7                      #  362 0x015a8
    add t0, t0, t1                      #  363 0x015ac
    ld t1, 48(t0)                       #  364 0x015b0
    divu t5, t3, t1                     #  365 0x015b4
    remu t3, t3, t1                     #  366 0x015b8
    ld t2, 64(t0)                       #  367 0x015bc
    bgeu t5, t2, wed_fail               #  368 0x015c0
    ld t1, 56(t0)                       #  369 0x015c4
    divu t6, t4, t1                     #  370 0x015c8
    remu t4, t4, t1                     #  371 0x015cc
    ld a3, 72(t0)                       #  372 0x015d0
    bgeu t6, a3, wed_fail               #  373 0x015d4
    mul a4, t2, t6                      #  374 0x015d8
    add a4, a4, t5                      #  375 0x015dc
    beq a1, zero, wed_extract           #  376 0x015e0
    bne a4, a2, wed_fail                #  377 0x015e4
wed_extract:
    ld a5, 24(t0)                       #  378 0x015e8
    ld a6, 32(t0)                       #  379 0x015ec
    ld a7, 40(t0)                       #  380 0x015f0
    lui t5, 0x1                         #  381 0x015f4
    addi t5, t5, 1280                   #  382 0x015f8
    addi t6, zero, 0                    #  383 0x015fc
    addi a3, zero, 0                    #  384 0x01600
wed_lo_loop:
    remu t1, t3, a5                     #  385 0x01604
    divu t3, t3, a5                     #  386 0x01608
    sd t1, 0(t5)                        #  387 0x0160c
    add t6, t6, t1                      #  388 0x01610
    addi t5, t5, 8                      #  389 0x01614
    addi a3, a3, 1                      #  390 0x01618
    bltu a3, a6, wed_lo_loop            #  391 0x0161c
    addi a3, zero, 0                    #  392 0x01620
wed_hi_loop:
    remu t1, t4, a5                     #  393 0x01624
    divu t4, t4, a5                     #  394 0x01628
    sd t1, 0(t5)                        #  395 0x0162c
    add t6, t6, t1                      #  396 0x01630
    addi t5, t5, 8                      #  397 0x01634
    addi a3, a3, 1                      #  398 0x01638
    bltu a3, a7, wed_hi_loop            #  399 0x0163c
    ld t1, 80(t0)                       #  400 0x01640
    bltu t1, t6, wed_fail               #  401 0x01644
    sub t2, t1, t6                      #  402 0x01648
    bgeu t2, a5, wed_fail               #  403 0x0164c
    sd t2, 0(t5)                        #  404 0x01650
    addi a0, zero, 1                    #  405 0x01654
    addi a1, a4, 0                      #  406 0x01658
    jalr zero, 0(ra)                    #  407 0x0165c
wed_fail:
    addi a0, zero, 0                    #  408 0x01660
    addi a1, zero, 0                    #  409 0x01664
    jalr zero, 0(ra)                    #  410 0x01668
muladd_u32:
    lui t0, 0x2                         #  411 0x0166c
    addi t0, t0, -1856                  #  412 0x01670
    lui t1, 0x2                         #  413 0x01674
    addi t1, t1, -1568                  #  414 0x01678
    addi t2, a1, 0                      #  415 0x0167c
muladd_loop:
    ld t3, 0(t0)                        #  416 0x01680
    mul t4, t3, a0                      #  417 0x01684
    add t4, t4, t2                      #  418 0x01688
    slli t5, t4, 32                     #  419 0x0168c
    srli t5, t5, 32                     #  420 0x01690
    srli t2, t4, 32                     #  421 0x01694
    sd t5, 0(t0)                        #  422 0x01698
    addi t0, t0, 8                      #  423 0x0169c
    bltu t0, t1, muladd_loop            #  424 0x016a0
    jalr zero, 0(ra)                    #  425 0x016a4
bit_put:
    srli t0, a0, 3                      #  426 0x016a8
    andi t1, a0, 7                      #  427 0x016ac
    lui t2, 0x2                         #  428 0x016b0
    addi t2, t2, -2048                  #  429 0x016b4
    add t2, t2, t0                      #  430 0x016b8
    sll t3, a1, t1                      #  431 0x016bc
    lbu t4, 0(t2)                       #  432 0x016c0
    or t4, t4, t3                       #  433 0x016c4
    sb t4, 0(t2)                        #  434 0x016c8
    srli t3, t3, 8                      #  435 0x016cc
    lbu t4, 1(t2)                       #  436 0x016d0
    or t4, t4, t3                       #  437 0x016d4
    sb t4, 1(t2)                        #  438 0x016d8
    srli t3, t3, 8                      #  439 0x016dc
    lbu t4, 2(t2)                       #  440 0x016e0
    or t4, t4, t3                       #  441 0x016e4
    sb t4, 2(t2)                        #  442 0x016e8
    srli t3, t3, 8                      #  443 0x016ec
    lbu t4, 3(t2)                       #  444 0x016f0
    or t4, t4, t3                       #  445 0x016f4
    sb t4, 3(t2)                        #  446 0x016f8
    jalr zero, 0(ra)                    #  447 0x016fc
store_le_bytes:
    addi t0, zero, 0                    #  448 0x01700
store_le_loop:
    add t1, a0, t0                      #  449 0x01704
    sb a1, 0(t1)                        #  450 0x01708
    srli a1, a1, 8                      #  451 0x0170c
    addi t0, t0, 1                      #  452 0x01710
    bltu t0, a2, store_le_loop          #  453 0x01714
    jalr zero, 0(ra)                    #  454 0x01718
pack_sig:
    addi sp, sp, -64                    #  455 0x0171c
    sd ra, 0(sp)                        #  456 0x01720
    sd s0, 8(sp)                        #  457 0x01724
    sd s1, 16(sp)                       #  458 0x01728
    sd s2, 24(sp)                       #  459 0x0172c
    sd s3, 32(sp)                       #  460 0x01730
    sd s4, 40(sp)                       #  461 0x01734
    sd s5, 48(sp)                       #  462 0x01738
    lui t0, 0x2                         #  463 0x0173c
    addi t0, t0, -2048                  #  464 0x01740
    lui t1, 0x2                         #  465 0x01744
    addi t1, t1, -1920                  #  466 0x01748
ps_mid_zero:
    sd zero, 0(t0)                      #  467 0x0174c
    addi t0, t0, 8                      #  468 0x01750
    bltu t0, t1, ps_mid_zero            #  469 0x01754
    addi s0, zero, 80                   #  470 0x01758
    lui s1, 0x2                         #  471 0x0175c
    addi s2, zero, 0                    #  472 0x01760
    addi s3, zero, 136                  #  473 0x01764
    addi s4, zero, 0                    #  474 0x01768
ps_chain_loop:
    addi a0, s0, 0                      #  475 0x0176c
    ld a1, 0(s1)                        #  476 0x01770
    addi a2, zero, 8                    #  477 0x01774
    jal ra, store_le_bytes              #  478 0x01778
    addi a0, s0, 8                      #  479 0x0177c
    ld s5, 8(s1)                        #  480 0x01780
    addi a1, s5, 0                      #  481 0x01784
    addi a2, zero, 7                    #  482 0x01788
    jal ra, store_le_bytes              #  483 0x0178c
    addi a0, s4, 0                      #  484 0x01790
    srli a1, s5, 56                     #  485 0x01794
    jal ra, bit_put                     #  486 0x01798
    addi s0, s0, 15                     #  487 0x0179c
    addi s1, s1, 32                     #  488 0x017a0
    addi s4, s4, 3                      #  489 0x017a4
    addi s2, s2, 1                      #  490 0x017a8
    bltu s2, s3, ps_chain_loop          #  491 0x017ac
    addi s2, zero, 0                    #  492 0x017b0
    addi s3, zero, 41                   #  493 0x017b4
ps_merkle_loop:
    addi t0, zero, 4                    #  494 0x017b8
    addi s5, zero, 14                   #  495 0x017bc  PATCH: carried layer-0 slot: P (was `addi s5, zero, 13`)
    beq s2, t0, ps_m_carried            #  496 0x017c0
ps_chk14:
    addi t0, zero, 14                   #  497 0x017c4
    addi s5, zero, 15                   #  498 0x017c8  PATCH: carried layer-1 slot: P (was `addi s5, zero, 13`)
    beq s2, t0, ps_m_carried            #  499 0x017cc
ps_chk24:
    addi t0, zero, 24                   #  500 0x017d0
    addi s5, zero, 15                   #  501 0x017d4  PATCH: carried layer-2 slot: P (was `addi s5, zero, 13`)
    beq s2, t0, ps_m_carried            #  502 0x017d8
ps_chk33:
    addi t0, zero, 33                   #  503 0x017dc
    addi s5, zero, 14                   #  504 0x017e0  PATCH: carried layer-3 slot: P (was `addi s5, zero, 11`)
    beq s2, t0, ps_m_carried            #  505 0x017e4
ps_chk40:
    addi t0, zero, 40                   #  506 0x017e8
    addi s5, zero, 16                   #  507 0x017ec
    beq s2, t0, ps_m_carried            #  508 0x017f0
    addi s5, zero, 0                    #  509 0x017f4
ps_m_uncarried:
    addi a0, s0, 0                      #  510 0x017f8
    ld a1, 0(s1)                        #  511 0x017fc
    addi a2, zero, 8                    #  512 0x01800
    jal ra, store_le_bytes              #  513 0x01804
    addi a0, s0, 8                      #  514 0x01808
    ld s5, 8(s1)                        #  515 0x0180c
    addi a1, s5, 0                      #  516 0x01810
    addi a2, zero, 6                    #  517 0x01814
    jal ra, store_le_bytes              #  518 0x01818
    addi a0, s4, 0                      #  519 0x0181c
    srli a1, s5, 48                     #  520 0x01820
    jal ra, bit_put                     #  521 0x01824
    addi s0, s0, 14                     #  522 0x01828
    addi s4, s4, 10                     #  523 0x0182c
    jal zero, ps_m_next                 #  524 0x01830
ps_m_carried:
    ld t1, 0(s1)                        #  525 0x01834
    ld t2, 8(s1)                        #  526 0x01838
    addi t3, zero, 64                   #  527 0x0183c
    sub t3, t3, s5                      #  528 0x01840
    srl t4, t1, s5                      #  529 0x01844
    sll t5, t2, t3                      #  530 0x01848
    or t4, t4, t5                       #  531 0x0184c
    srl t6, t2, s5                      #  532 0x01850
    sd t6, 56(sp)                       #  533 0x01854
    addi a0, s0, 0                      #  534 0x01858
    addi a1, t4, 0                      #  535 0x0185c
    addi a2, zero, 8                    #  536 0x01860
    jal ra, store_le_bytes              #  537 0x01864
    addi a0, s0, 8                      #  538 0x01868
    ld a1, 56(sp)                       #  539 0x0186c
    addi a2, zero, 4                    #  540 0x01870
    jal ra, store_le_bytes              #  541 0x01874
    addi a0, s4, 0                      #  542 0x01878
    ld a1, 56(sp)                       #  543 0x0187c
    srli a1, a1, 32                     #  544 0x01880
    jal ra, bit_put                     #  545 0x01884
    addi s0, s0, 12                     #  546 0x01888
    addi t0, zero, 26                   #  547 0x0188c
    sub t0, t0, s5                      #  548 0x01890
    add s4, s4, t0                      #  549 0x01894
ps_m_next:
    addi s1, s1, 32                     #  550 0x01898
    addi s2, s2, 1                      #  551 0x0189c
    bltu s2, s3, ps_merkle_loop         #  552 0x018a0
    lui t0, 0x2                         #  553 0x018a4
    addi t0, t0, -2048                  #  554 0x018a8
    lui t1, 0x1                         #  555 0x018ac
    addi t1, t1, -1412                  #  556 0x018b0
    addi t2, zero, 0                    #  557 0x018b4
    addi t3, zero, 100                  #  558 0x018b8  PATCH: 100 middle bytes (was `addi t3, zero, 101`)
ps_mid_copy:
    add t4, t0, t2                      #  559 0x018bc
    lbu t5, 0(t4)                       #  560 0x018c0
    add t4, t1, t2                      #  561 0x018c4
    sb t5, 0(t4)                        #  562 0x018c8
    addi t2, t2, 1                      #  563 0x018cc
    bltu t2, t3, ps_mid_copy            #  564 0x018d0
    lbu t1, 100(t0)                     #  565 0x018d4  PATCH: remMid (24 bits) from MIDBUF byte 100 (was `lbu t1, 101(t0)`)
    lbu t2, 101(t0)                     #  566 0x018d8  PATCH: remMid (was `lbu t2, 102(t0)`)
    slli t2, t2, 8                      #  567 0x018dc
    or t1, t1, t2                       #  568 0x018e0
    lbu t2, 102(t0)                     #  569 0x018e4  PATCH: remMid (was `lbu t2, 103(t0)`)
    slli t2, t2, 16                     #  570 0x018e8
    or t0, t1, t2                       #  571 0x018ec
    lui t1, 0x1                         #  572 0x018f0
    addi t1, t1, 160                    #  573 0x018f4
    ld t2, 0(t1)                        #  574 0x018f8
    ld t3, 8(t1)                        #  575 0x018fc
    ld t4, 16(t1)                       #  576 0x01900
    lui t1, 0x1                         #  577 0x01904
    addi t1, t1, 192                    #  578 0x01908
    ld a0, 0(t1)                        #  579 0x0190c
    ld a1, 8(t1)                        #  580 0x01910
    ld a2, 16(t1)                       #  581 0x01914
    ld a3, 24(t1)                       #  582 0x01918
    slli t5, t2, 24                     #  583 0x0191c
    or t5, t5, t0                       #  584 0x01920
    srli t6, t2, 40                     #  585 0x01924
    slli a4, t3, 24                     #  586 0x01928
    or t6, t6, a4                       #  587 0x0192c
    srli a4, t3, 40                     #  588 0x01930
    slli a5, t4, 24                     #  589 0x01934
    or a4, a4, a5                       #  590 0x01938
    slli a5, a0, 25                     #  591 0x0193c
    or a4, a4, a5                       #  592 0x01940
    slli a5, a1, 48                     #  593 0x01944
    or a4, a4, a5                       #  594 0x01948
    srli a5, a1, 16                     #  595 0x0194c
    slli a6, a2, 7                      #  596 0x01950
    or a5, a5, a6                       #  597 0x01954
    slli a6, a3, 30                     #  598 0x01958
    or a5, a5, a6                       #  599 0x0195c
    lui t0, 0x2                         #  600 0x01960
    addi t0, t0, -1856                  #  601 0x01964
    slli t1, t5, 32                     #  602 0x01968
    srli t1, t1, 32                     #  603 0x0196c
    sd t1, 0(t0)                        #  604 0x01970
    srli t1, t5, 32                     #  605 0x01974
    sd t1, 8(t0)                        #  606 0x01978
    slli t1, t6, 32                     #  607 0x0197c
    srli t1, t1, 32                     #  608 0x01980
    sd t1, 16(t0)                       #  609 0x01984
    srli t1, t6, 32                     #  610 0x01988
    sd t1, 24(t0)                       #  611 0x0198c
    slli t1, a4, 32                     #  612 0x01990
    srli t1, t1, 32                     #  613 0x01994
    sd t1, 32(t0)                       #  614 0x01998
    srli t1, a4, 32                     #  615 0x0199c
    sd t1, 40(t0)                       #  616 0x019a0
    slli t1, a5, 32                     #  617 0x019a4
    srli t1, t1, 32                     #  618 0x019a8
    sd t1, 48(t0)                       #  619 0x019ac
    srli t1, a5, 32                     #  620 0x019b0
    sd t1, 56(t0)                       #  621 0x019b4
    lui t1, 0x2                         #  622 0x019b8
    addi t1, t1, -1792                  #  623 0x019bc
    lui t2, 0x2                         #  624 0x019c0
    addi t2, t2, -1568                  #  625 0x019c4
ps_tail_zero:
    sd zero, 0(t1)                      #  626 0x019c8
    addi t1, t1, 8                      #  627 0x019cc
    bltu t1, t2, ps_tail_zero           #  628 0x019d0
    addi a1, zero, 0                    #  629 0x019d4
    lui t0, 0x3                         #  630 0x019d8
    addi t0, t0, 1536                   #  631 0x019dc
    lui t1, 0x3                         #  632 0x019e0
    addi t1, t1, 1472                   #  633 0x019e4
    addi t2, zero, 35                   #  634 0x019e8
ps_q3_pack:
    mul a1, a1, t2                      #  635 0x019ec
    ld t3, 16(t0)                       #  636 0x019f0
    add a1, a1, t3                      #  637 0x019f4
    addi t0, t0, -32                    #  638 0x019f8
    bgeu t0, t1, ps_q3_pack             #  639 0x019fc
    lui a0, 0xa                         #  640 0x01a00
    addi a0, a0, 1915                   #  641 0x01a04
    jal ra, muladd_u32                  #  642 0x01a08
    addi s0, zero, 28                   #  643 0x01a0c
ps_q6_grp:
    addi t0, zero, 6                    #  644 0x01a10
    mul t1, s0, t0                      #  645 0x01a14
    slli t2, t1, 5                      #  646 0x01a18
    lui t3, 0x2                         #  647 0x01a1c
    add t1, t3, t2                      #  648 0x01a20
    addi t0, t1, 160                    #  649 0x01a24
    addi a1, zero, 0                    #  650 0x01a28
    addi t2, zero, 35                   #  651 0x01a2c
ps_q6_pack:
    mul a1, a1, t2                      #  652 0x01a30
    ld t3, 16(t0)                       #  653 0x01a34
    add a1, a1, t3                      #  654 0x01a38
    addi t0, t0, -32                    #  655 0x01a3c
    bgeu t0, t1, ps_q6_pack             #  656 0x01a40
    lui a0, 0x6d91b                     #  657 0x01a44
    addi a0, a0, 1305                   #  658 0x01a48
    jal ra, muladd_u32                  #  659 0x01a4c
    addi s0, s0, -1                     #  660 0x01a50
    bge s0, zero, ps_q6_grp             #  661 0x01a54
    lui s0, 0x1                         #  662 0x01a58
    addi s0, s0, -1312                  #  663 0x01a5c  PATCH: tail at wire byte 2704 (was `addi s0, s0, -1311`)
    lui s1, 0x2                         #  664 0x01a60
    addi s1, s1, -1856                  #  665 0x01a64
    addi s2, zero, 0                    #  666 0x01a68
    addi s3, zero, 36                   #  667 0x01a6c
ps_tail_store:
    addi a0, s0, 0                      #  668 0x01a70
    ld a1, 0(s1)                        #  669 0x01a74
    addi a2, zero, 4                    #  670 0x01a78
    jal ra, store_le_bytes              #  671 0x01a7c
    addi s0, s0, 4                      #  672 0x01a80
    addi s1, s1, 8                      #  673 0x01a84
    addi s2, s2, 1                      #  674 0x01a88
    bltu s2, s3, ps_tail_store          #  675 0x01a8c
    ld ra, 0(sp)                        #  676 0x01a90
    ld s0, 8(sp)                        #  677 0x01a94
    ld s1, 16(sp)                       #  678 0x01a98
    ld s2, 24(sp)                       #  679 0x01a9c
    ld s3, 32(sp)                       #  680 0x01aa0
    ld s4, 40(sp)                       #  681 0x01aa4
    ld s5, 48(sp)                       #  682 0x01aa8
    addi sp, sp, 64                     #  683 0x01aac
    jalr zero, 0(ra)                    #  684 0x01ab0
bgs_build_owner:
    addi sp, sp, -144                   #  685 0x01ab4
    sd ra, 0(sp)                        #  686 0x01ab8
    sd s0, 8(sp)                        #  687 0x01abc
    sd s1, 16(sp)                       #  688 0x01ac0
    sd s2, 24(sp)                       #  689 0x01ac4
    sd s3, 32(sp)                       #  690 0x01ac8
    sd s4, 40(sp)                       #  691 0x01acc
    sd s5, 48(sp)                       #  692 0x01ad0
    sd s6, 56(sp)                       #  693 0x01ad4
    sd s7, 64(sp)                       #  694 0x01ad8
    sd s8, 72(sp)                       #  695 0x01adc
    sd s9, 80(sp)                       #  696 0x01ae0
    sd s10, 88(sp)                      #  697 0x01ae4
    sd s11, 96(sp)                      #  698 0x01ae8
    addi s0, a0, 0                      #  699 0x01aec
    addi s1, a1, 0                      #  700 0x01af0
    addi s2, a2, 0                      #  701 0x01af4
    addi s3, a3, 0                      #  702 0x01af8
    lui t0, 0x1                         #  703 0x01afc
    addi t0, t0, 256                    #  704 0x01b00
    ld s4, 0(t0)                        #  705 0x01b04
    addi s5, zero, 4                    #  706 0x01b08
    addi s6, zero, 1                    #  707 0x01b0c
    addi t0, zero, 0                    #  708 0x01b10
    bne s0, zero, bo_chk5               #  709 0x01b14
    addi s6, zero, 0                    #  710 0x01b18
    addi t1, zero, 0                    #  711 0x01b1c
    jal zero, bo_meta_done              #  712 0x01b20
bo_chk5:
    addi t2, zero, 5                    #  713 0x01b24
    bne s0, t2, bo_chk11                #  714 0x01b28
    addi s6, zero, 2                    #  715 0x01b2c
    addi t0, zero, 1                    #  716 0x01b30
    addi t1, zero, 21                   #  717 0x01b34
    jal zero, bo_meta_done              #  718 0x01b38
bo_chk11:
    addi t2, zero, 11                   #  719 0x01b3c
    bne s0, t2, bo_gl                   #  720 0x01b40
    addi s5, zero, 3                    #  721 0x01b44
    addi s6, zero, 3                    #  722 0x01b48
    addi t0, zero, 1                    #  723 0x01b4c
    addi t1, zero, 46                   #  724 0x01b50
    jal zero, bo_meta_done              #  725 0x01b54
bo_gl:
    slli t1, s0, 2                      #  726 0x01b58
    addi t2, zero, 5                    #  727 0x01b5c
    bltu s0, t2, bo_meta_done           #  728 0x01b60
    addi t1, t1, 1                      #  729 0x01b64
bo_meta_done:
    sd t0, 104(sp)                      #  730 0x01b68
    sd t1, 112(sp)                      #  731 0x01b6c
    slli t2, s0, 3                      #  732 0x01b70
    lui t3, 0x1                         #  733 0x01b74
    addi t3, t3, 272                    #  734 0x01b78
    add t3, t3, t2                      #  735 0x01b7c
    ld t3, 0(t3)                        #  736 0x01b80
    sd t3, 120(sp)                      #  737 0x01b84
    addi t2, zero, 1                    #  738 0x01b88
    sll t2, t2, s5                      #  739 0x01b8c
    sd t2, 128(sp)                      #  740 0x01b90
    addi s7, zero, 0                    #  741 0x01b94
bo_lf_loop:
    ld t0, 104(sp)                      #  742 0x01b98
    beq t0, zero, bo_no_guard           #  743 0x01b9c
    lui t0, 0x1                         #  744 0x01ba0
    slli t1, s0, 8                      #  745 0x01ba4
    ori t1, t1, 1                       #  746 0x01ba8
    slli t2, s1, 12                     #  747 0x01bac
    or t1, t1, t2                       #  748 0x01bb0
    slli t2, s7, 20                     #  749 0x01bb4
    or t1, t1, t2                       #  750 0x01bb8
    sd t1, 0(t0)                        #  751 0x01bbc
    sd s4, 8(t0)                        #  752 0x01bc0
    ld t1, 0(zero)                      #  753 0x01bc4
    ld t2, 8(zero)                      #  754 0x01bc8
    sd t1, 16(t0)                       #  755 0x01bcc
    sd t2, 24(t0)                       #  756 0x01bd0
    sd zero, 32(t0)                     #  757 0x01bd4
    sd zero, 40(t0)                     #  758 0x01bd8
    sd zero, 48(t0)                     #  759 0x01bdc
    sd zero, 56(t0)                     #  760 0x01be0
    addi t0, zero, 0                    #  761 0x01be4
    lui a0, 0x1                         #  762 0x01be8
    addi a1, zero, 64                   #  763 0x01bec
    lui a2, 0x1                         #  764 0x01bf0
    addi a2, a2, 64                     #  765 0x01bf4
    ecall                               #  766 0x01bf8
    jal ra, hout_nodec                  #  767 0x01bfc
    lui t0, 0x1000                      #  768 0x01c00
    addi t0, t0, -656                   #  769 0x01c04
    slli t1, s6, 3                      #  770 0x01c08
    add t0, t0, t1                      #  771 0x01c0c
    add t0, t0, s5                      #  772 0x01c10
    lbu t2, 0(t0)                       #  773 0x01c14
    slli a3, s0, 8                      #  774 0x01c18
    ori a3, a3, 4                       #  775 0x01c1c
    slli t0, s1, 12                     #  776 0x01c20
    or a3, a3, t0                       #  777 0x01c24
    slli t0, s7, 20                     #  778 0x01c28
    or a3, a3, t0                       #  779 0x01c2c
    addi a4, s4, 0                      #  780 0x01c30
    addi a5, zero, 24                   #  781 0x01c34
    addi a6, zero, 0                    #  782 0x01c38
    beq s3, zero, bo_guard_full         #  783 0x01c3c
    ld t0, 120(sp)                      #  784 0x01c40
    bne s7, t0, bo_guard_full           #  785 0x01c44
    slli t0, s0, 6                      #  786 0x01c48
    slli t1, s5, 3                      #  787 0x01c4c
    add t0, t0, t1                      #  788 0x01c50
    lui t1, 0x1                         #  789 0x01c54
    addi t1, t1, 512                    #  790 0x01c58
    add t0, t0, t1                      #  791 0x01c5c
    ld t3, 0(t0)                        #  792 0x01c60
    sub a7, t2, t3                      #  793 0x01c64
    sd a3, 136(sp)                      #  794 0x01c68
    jal ra, run_chain_c                 #  795 0x01c6c
    ld t0, 112(sp)                      #  796 0x01c70
    addi t0, t0, -1                     #  797 0x01c74
    slli t0, t0, 5                      #  798 0x01c78
    lui t1, 0x2                         #  799 0x01c7c
    add t1, t1, t0                      #  800 0x01c80
    sd a0, 0(t1)                        #  801 0x01c84
    sd a1, 8(t1)                        #  802 0x01c88
    sd a2, 16(t1)                       #  803 0x01c8c
    lui t0, 0x1000                      #  804 0x01c90
    addi t0, t0, -656                   #  805 0x01c94
    slli t1, s6, 3                      #  806 0x01c98
    add t0, t0, t1                      #  807 0x01c9c
    add t0, t0, s5                      #  808 0x01ca0
    lbu t2, 0(t0)                       #  809 0x01ca4
    slli t0, s0, 6                      #  810 0x01ca8
    slli t1, s5, 3                      #  811 0x01cac
    add t0, t0, t1                      #  812 0x01cb0
    lui t1, 0x1                         #  813 0x01cb4
    addi t1, t1, 512                    #  814 0x01cb8
    add t0, t0, t1                      #  815 0x01cbc
    ld a7, 0(t0)                        #  816 0x01cc0
    sub a6, t2, a7                      #  817 0x01cc4
    ld a3, 136(sp)                      #  818 0x01cc8
    addi a4, s4, 0                      #  819 0x01ccc
    addi a5, zero, 24                   #  820 0x01cd0
    jal ra, run_chain_c                 #  821 0x01cd4
    jal zero, bo_guard_done             #  822 0x01cd8
bo_guard_full:
    addi a7, t2, 0                      #  823 0x01cdc
    jal ra, run_chain_c                 #  824 0x01ce0
    jal zero, bo_guard_done             #  825 0x01ce4
bo_no_guard:
    addi a0, zero, 0                    #  826 0x01ce8
    addi a1, zero, 0                    #  827 0x01cec
    addi a2, zero, 0                    #  828 0x01cf0
bo_guard_done:
    addi a4, a2, 0                      #  829 0x01cf4
    addi a3, a1, 0                      #  830 0x01cf8
    addi a2, a0, 0                      #  831 0x01cfc
    addi t0, zero, 11                   #  832 0x01d00
    beq s0, t0, bo_child_zero           #  833 0x01d04
    andi t0, s1, 15                     #  834 0x01d08
    slli t0, t0, 4                      #  835 0x01d0c
    add t0, t0, s7                      #  836 0x01d10
    slli t0, t0, 5                      #  837 0x01d14
    add t0, s2, t0                      #  838 0x01d18
    ld a5, 0(t0)                        #  839 0x01d1c
    ld a6, 8(t0)                        #  840 0x01d20
    ld a7, 16(t0)                       #  841 0x01d24
    jal zero, bo_leaf_hash              #  842 0x01d28
bo_child_zero:
    addi a5, zero, 0                    #  843 0x01d2c
    addi a6, zero, 0                    #  844 0x01d30
    addi a7, zero, 0                    #  845 0x01d34
bo_leaf_hash:
    slli a0, s0, 8                      #  846 0x01d38
    ori a0, a0, 8                       #  847 0x01d3c
    slli t0, s1, 12                     #  848 0x01d40
    or a0, a0, t0                       #  849 0x01d44
    slli t0, s7, 20                     #  850 0x01d48
    or a0, a0, t0                       #  851 0x01d4c
    addi a1, s4, 0                      #  852 0x01d50
    jal ra, hash_merge_c                #  853 0x01d54
    jal ra, hout_nodec                  #  854 0x01d58
    addi s8, a0, 0                      #  855 0x01d5c
    addi s9, a1, 0                      #  856 0x01d60
    addi s10, a2, 0                     #  857 0x01d64
    addi s11, zero, 0                   #  858 0x01d68
bo_stack_loop:
    addi t5, s5, -1                     #  859 0x01d6c
    sub t5, t5, s11                     #  860 0x01d70
    srl t6, s7, s11                     #  861 0x01d74
    lui t0, 0x1000                      #  862 0x01d78
    addi t0, t0, -656                   #  863 0x01d7c
    slli t1, s6, 3                      #  864 0x01d80
    add t0, t0, t1                      #  865 0x01d84
    add t0, t0, t5                      #  866 0x01d88
    lbu t2, 0(t0)                       #  867 0x01d8c
    slli a3, s0, 8                      #  868 0x01d90
    ori a3, a3, 12                      #  869 0x01d94
    slli t0, s1, 12                     #  870 0x01d98
    or a3, a3, t0                       #  871 0x01d9c
    slli t0, t5, 20                     #  872 0x01da0
    or a3, a3, t0                       #  873 0x01da4
    slli t0, t6, 23                     #  874 0x01da8
    or a3, a3, t0                       #  875 0x01dac
    addi a0, s8, 0                      #  876 0x01db0
    addi a1, s9, 0                      #  877 0x01db4
    addi a2, s10, 0                     #  878 0x01db8
    addi a4, s4, 0                      #  879 0x01dbc
    addi a5, zero, 28                   #  880 0x01dc0
    addi a6, zero, 0                    #  881 0x01dc4
    beq s3, zero, bo_edge_full          #  882 0x01dc8
    ld t0, 120(sp)                      #  883 0x01dcc
    srl t0, t0, s11                     #  884 0x01dd0
    xori t0, t0, 1                      #  885 0x01dd4
    bne t6, t0, bo_edge_full            #  886 0x01dd8
    slli t0, s0, 6                      #  887 0x01ddc
    slli t1, t5, 3                      #  888 0x01de0
    add t0, t0, t1                      #  889 0x01de4
    lui t1, 0x1                         #  890 0x01de8
    addi t1, t1, 512                    #  891 0x01dec
    add t0, t0, t1                      #  892 0x01df0
    ld t3, 0(t0)                        #  893 0x01df4
    sub a7, t2, t3                      #  894 0x01df8
    sd a3, 136(sp)                      #  895 0x01dfc
    jal ra, run_chain_c                 #  896 0x01e00
    addi t5, s5, -1                     #  897 0x01e04
    sub t5, t5, s11                     #  898 0x01e08
    ld t0, 112(sp)                      #  899 0x01e0c
    add t0, t0, t5                      #  900 0x01e10
    slli t0, t0, 5                      #  901 0x01e14
    lui t1, 0x2                         #  902 0x01e18
    add t1, t1, t0                      #  903 0x01e1c
    sd a0, 0(t1)                        #  904 0x01e20
    sd a1, 8(t1)                        #  905 0x01e24
    sd a2, 16(t1)                       #  906 0x01e28
    lui t0, 0x1000                      #  907 0x01e2c
    addi t0, t0, -656                   #  908 0x01e30
    slli t1, s6, 3                      #  909 0x01e34
    add t0, t0, t1                      #  910 0x01e38
    add t0, t0, t5                      #  911 0x01e3c
    lbu t2, 0(t0)                       #  912 0x01e40
    slli t0, s0, 6                      #  913 0x01e44
    slli t1, t5, 3                      #  914 0x01e48
    add t0, t0, t1                      #  915 0x01e4c
    lui t1, 0x1                         #  916 0x01e50
    addi t1, t1, 512                    #  917 0x01e54
    add t0, t0, t1                      #  918 0x01e58
    ld a7, 0(t0)                        #  919 0x01e5c
    sub a6, t2, a7                      #  920 0x01e60
    ld a3, 136(sp)                      #  921 0x01e64
    addi a4, s4, 0                      #  922 0x01e68
    addi a5, zero, 28                   #  923 0x01e6c
    jal ra, run_chain_c                 #  924 0x01e70
    jal zero, bo_edge_done              #  925 0x01e74
bo_edge_full:
    addi a7, t2, 0                      #  926 0x01e78
    jal ra, run_chain_c                 #  927 0x01e7c
bo_edge_done:
    addi s8, a0, 0                      #  928 0x01e80
    addi s9, a1, 0                      #  929 0x01e84
    addi s10, a2, 0                     #  930 0x01e88
    srl t6, s7, s11                     #  931 0x01e8c
    andi t0, t6, 1                      #  932 0x01e90
    bne t0, zero, bo_stack_merge        #  933 0x01e94
    slli t0, s11, 5                     #  934 0x01e98
    lui t1, 0x2                         #  935 0x01e9c
    addi t1, t1, -768                   #  936 0x01ea0
    add t1, t1, t0                      #  937 0x01ea4
    sd s8, 0(t1)                        #  938 0x01ea8
    sd s9, 8(t1)                        #  939 0x01eac
    sd s10, 16(t1)                      #  940 0x01eb0
    jal zero, bo_lf_next                #  941 0x01eb4
bo_stack_merge:
    slli t0, s11, 5                     #  942 0x01eb8
    lui t1, 0x2                         #  943 0x01ebc
    addi t1, t1, -768                   #  944 0x01ec0
    add t1, t1, t0                      #  945 0x01ec4
    ld a2, 0(t1)                        #  946 0x01ec8
    ld a3, 8(t1)                        #  947 0x01ecc
    ld a4, 16(t1)                       #  948 0x01ed0
    addi a5, s8, 0                      #  949 0x01ed4
    addi a6, s9, 0                      #  950 0x01ed8
    addi a7, s10, 0                     #  951 0x01edc
    addi t5, s5, -1                     #  952 0x01ee0
    sub t5, t5, s11                     #  953 0x01ee4
    srli t6, t6, 1                      #  954 0x01ee8
    slli a0, s0, 8                      #  955 0x01eec
    ori a0, a0, 16                      #  956 0x01ef0
    slli t0, s1, 12                     #  957 0x01ef4
    or a0, a0, t0                       #  958 0x01ef8
    slli t0, t5, 20                     #  959 0x01efc
    or a0, a0, t0                       #  960 0x01f00
    slli t0, t6, 23                     #  961 0x01f04
    or a0, a0, t0                       #  962 0x01f08
    addi a1, s4, 0                      #  963 0x01f0c
    jal ra, hash_merge_c                #  964 0x01f10
    jal ra, hout_nodec                  #  965 0x01f14
    addi s8, a0, 0                      #  966 0x01f18
    addi s9, a1, 0                      #  967 0x01f1c
    addi s10, a2, 0                     #  968 0x01f20
    addi s11, s11, 1                    #  969 0x01f24
    bltu s11, s5, bo_stack_loop         #  970 0x01f28
bo_lf_next:
    addi s7, s7, 1                      #  971 0x01f2c
    ld t0, 128(sp)                      #  972 0x01f30
    bltu s7, t0, bo_lf_loop             #  973 0x01f34
    addi a0, s8, 0                      #  974 0x01f38
    addi a1, s9, 0                      #  975 0x01f3c
    addi a2, s10, 0                     #  976 0x01f40
    ld ra, 0(sp)                        #  977 0x01f44
    ld s0, 8(sp)                        #  978 0x01f48
    ld s1, 16(sp)                       #  979 0x01f4c
    ld s2, 24(sp)                       #  980 0x01f50
    ld s3, 32(sp)                       #  981 0x01f54
    ld s4, 40(sp)                       #  982 0x01f58
    ld s5, 48(sp)                       #  983 0x01f5c
    ld s6, 56(sp)                       #  984 0x01f60
    ld s7, 64(sp)                       #  985 0x01f64
    ld s8, 72(sp)                       #  986 0x01f68
    ld s9, 80(sp)                       #  987 0x01f6c
    ld s10, 88(sp)                      #  988 0x01f70
    ld s11, 96(sp)                      #  989 0x01f74
    addi sp, sp, 144                    #  990 0x01f78
    jalr zero, 0(ra)                    #  991 0x01f7c
bgs_sign:
    addi sp, sp, -80                    #  992 0x01f80
    sd ra, 0(sp)                        #  993 0x01f84
    sd s0, 8(sp)                        #  994 0x01f88
    sd s1, 16(sp)                       #  995 0x01f8c
    sd s2, 24(sp)                       #  996 0x01f90
    sd s3, 32(sp)                       #  997 0x01f94
    sd s4, 40(sp)                       #  998 0x01f98
    sd s5, 48(sp)                       #  999 0x01f9c
    sd s6, 56(sp)                       # 1000 0x01fa0
    addi s0, zero, 11                   # 1001 0x01fa4
    lui s1, 0x4                         # 1002 0x01fa8
    lui s2, 0x6                         # 1003 0x01fac
bs_round_loop:
    addi s4, zero, 256                  # 1004 0x01fb0
    bne s0, zero, bs_not_r0             # 1005 0x01fb4
    addi s4, zero, 32                   # 1006 0x01fb8
bs_not_r0:
    slli t0, s0, 3                      # 1007 0x01fbc
    lui t1, 0x1                         # 1008 0x01fc0
    addi t1, t1, 368                    # 1009 0x01fc4
    add t1, t1, t0                      # 1010 0x01fc8
    ld s5, 0(t1)                        # 1011 0x01fcc
    addi s3, zero, 0                    # 1012 0x01fd0
bs_ow_loop:
    addi a0, s0, 0                      # 1013 0x01fd4
    addi a1, s3, 0                      # 1014 0x01fd8
    addi a2, s2, 0                      # 1015 0x01fdc
    sub a3, s3, s5                      # 1016 0x01fe0
    sltiu a3, a3, 1                     # 1017 0x01fe4
    jal ra, bgs_build_owner             # 1018 0x01fe8
    slli t0, s3, 5                      # 1019 0x01fec
    add t0, s1, t0                      # 1020 0x01ff0
    sd a0, 0(t0)                        # 1021 0x01ff4
    sd a1, 8(t0)                        # 1022 0x01ff8
    sd a2, 16(t0)                       # 1023 0x01ffc
    addi s3, s3, 1                      # 1024 0x02000
    bltu s3, s4, bs_ow_loop             # 1025 0x02004
    addi t0, s1, 0                      # 1026 0x02008
    addi s1, s2, 0                      # 1027 0x0200c
    addi s2, t0, 0                      # 1028 0x02010
    addi s0, s0, -1                     # 1029 0x02014
    bge s0, zero, bs_round_loop         # 1030 0x02018
    lui t0, 0x1                         # 1031 0x0201c
    addi t0, t0, 256                    # 1032 0x02020
    ld s6, 0(t0)                        # 1033 0x02024
    lui t0, 0x1                         # 1034 0x02028
    addi t0, t0, 264                    # 1035 0x0202c
    ld s5, 0(t0)                        # 1036 0x02030
    xori t0, s5, 1                      # 1037 0x02034
    slli t0, t0, 5                      # 1038 0x02038
    add t0, s2, t0                      # 1039 0x0203c
    lui t1, 0x3                         # 1040 0x02040
    addi t1, t1, 224                    # 1041 0x02044
    ld t2, 0(t0)                        # 1042 0x02048
    sd t2, 0(t1)                        # 1043 0x0204c
    ld t2, 8(t0)                        # 1044 0x02050
    sd t2, 8(t1)                        # 1045 0x02054
    ld t2, 16(t0)                       # 1046 0x02058
    sd t2, 16(t1)                       # 1047 0x0205c
    addi s3, zero, 0                    # 1048 0x02060
    addi s4, zero, 16                   # 1049 0x02064
bs_top5_loop:
    slli t0, s3, 6                      # 1050 0x02068
    add t0, s2, t0                      # 1051 0x0206c
    ld a2, 0(t0)                        # 1052 0x02070
    ld a3, 8(t0)                        # 1053 0x02074
    ld a4, 16(t0)                       # 1054 0x02078
    ld a5, 32(t0)                       # 1055 0x0207c
    ld a6, 40(t0)                       # 1056 0x02080
    ld a7, 48(t0)                       # 1057 0x02084
    slli a0, s3, 12                     # 1058 0x02088
    ori a0, a0, 1300                    # 1059 0x0208c
    addi a1, s6, 0                      # 1060 0x02090
    jal ra, hash_merge_c                # 1061 0x02094
    jal ra, hout_nodem                  # 1062 0x02098
    slli t0, s3, 5                      # 1063 0x0209c
    lui t1, 0x8                         # 1064 0x020a0
    add t1, t1, t0                      # 1065 0x020a4
    sd a0, 0(t1)                        # 1066 0x020a8
    sd a1, 8(t1)                        # 1067 0x020ac
    sd a2, 16(t1)                       # 1068 0x020b0
    addi s3, s3, 1                      # 1069 0x020b4
    bltu s3, s4, bs_top5_loop           # 1070 0x020b8
    addi s0, zero, 0                    # 1071 0x020bc
    addi s4, zero, 16                   # 1072 0x020c0
bs_top_lvl:
    addi t0, s0, 1                      # 1073 0x020c4
    srl t1, s5, t0                      # 1074 0x020c8
    xori t1, t1, 1                      # 1075 0x020cc
    slli t1, t1, 5                      # 1076 0x020d0
    lui t2, 0x8                         # 1077 0x020d4
    add t1, t2, t1                      # 1078 0x020d8
    addi t2, s0, 136                    # 1079 0x020dc
    slli t2, t2, 5                      # 1080 0x020e0
    lui t3, 0x2                         # 1081 0x020e4
    add t2, t3, t2                      # 1082 0x020e8
    ld t3, 0(t1)                        # 1083 0x020ec
    sd t3, 0(t2)                        # 1084 0x020f0
    ld t3, 8(t1)                        # 1085 0x020f4
    sd t3, 8(t2)                        # 1086 0x020f8
    ld t3, 16(t1)                       # 1087 0x020fc
    sd t3, 16(t2)                       # 1088 0x02100
    srli s4, s4, 1                      # 1089 0x02104
    addi s3, zero, 0                    # 1090 0x02108
bs_top_pair:
    slli t0, s3, 6                      # 1091 0x0210c
    lui t1, 0x8                         # 1092 0x02110
    add t0, t1, t0                      # 1093 0x02114
    ld a2, 0(t0)                        # 1094 0x02118
    ld a3, 8(t0)                        # 1095 0x0211c
    ld a4, 16(t0)                       # 1096 0x02120
    ld a5, 32(t0)                       # 1097 0x02124
    ld a6, 40(t0)                       # 1098 0x02128
    ld a7, 48(t0)                       # 1099 0x0212c
    addi t0, zero, 3                    # 1100 0x02130
    sub t0, t0, s0                      # 1101 0x02134
    slli a0, t0, 8                      # 1102 0x02138
    ori a0, a0, 20                      # 1103 0x0213c
    slli t1, s3, 12                     # 1104 0x02140
    or a0, a0, t1                       # 1105 0x02144
    addi a1, s6, 0                      # 1106 0x02148
    jal ra, hash_merge_m                # 1107 0x0214c
    addi t0, zero, 3                    # 1108 0x02150
    beq s0, t0, bs_top_done             # 1109 0x02154
    jal ra, hout_nodem                  # 1110 0x02158
    slli t0, s3, 5                      # 1111 0x0215c
    lui t1, 0x8                         # 1112 0x02160
    add t1, t1, t0                      # 1113 0x02164
    sd a0, 0(t1)                        # 1114 0x02168
    sd a1, 8(t1)                        # 1115 0x0216c
    sd a2, 16(t1)                       # 1116 0x02170
    addi s3, s3, 1                      # 1117 0x02174
    bltu s3, s4, bs_top_pair            # 1118 0x02178
    addi s0, s0, 1                      # 1119 0x0217c
    jal zero, bs_top_lvl                # 1120 0x02180
bs_top_done:
    lui t0, 0x1                         # 1121 0x02184
    addi t0, t0, 64                     # 1122 0x02188
    lui t1, 0x1                         # 1123 0x0218c
    addi t1, t1, 128                    # 1124 0x02190
    ld t2, 0(t0)                        # 1125 0x02194
    sd t2, 0(t1)                        # 1126 0x02198
    ld t2, 8(t0)                        # 1127 0x0219c
    sd t2, 8(t1)                        # 1128 0x021a0
    ld t2, 16(t0)                       # 1129 0x021a4
    sd t2, 16(t1)                       # 1130 0x021a8
    ld t2, 24(t0)                       # 1131 0x021ac
    sd t2, 24(t1)                       # 1132 0x021b0
    ld ra, 0(sp)                        # 1133 0x021b4
    ld s0, 8(sp)                        # 1134 0x021b8
    ld s1, 16(sp)                       # 1135 0x021bc
    ld s2, 24(sp)                       # 1136 0x021c0
    ld s3, 32(sp)                       # 1137 0x021c4
    ld s4, 40(sp)                       # 1138 0x021c8
    ld s5, 48(sp)                       # 1139 0x021cc
    ld s6, 56(sp)                       # 1140 0x021d0
    addi sp, sp, 80                     # 1141 0x021d4
    jalr zero, 0(ra)                    # 1142 0x021d8
wots_leaf_sign:
    addi sp, sp, -112                   # 1143 0x021dc
    sd ra, 0(sp)                        # 1144 0x021e0
    sd s0, 8(sp)                        # 1145 0x021e4
    sd s1, 16(sp)                       # 1146 0x021e8
    sd s2, 24(sp)                       # 1147 0x021ec
    sd s3, 32(sp)                       # 1148 0x021f0
    sd s4, 40(sp)                       # 1149 0x021f4
    sd s5, 48(sp)                       # 1150 0x021f8
    sd s6, 56(sp)                       # 1151 0x021fc
    sd s7, 64(sp)                       # 1152 0x02200
    sd s8, 72(sp)                       # 1153 0x02204
    sd s9, 80(sp)                       # 1154 0x02208
    addi s0, a0, 0                      # 1155 0x0220c
    addi s1, a1, 0                      # 1156 0x02210
    addi s2, a2, 0                      # 1157 0x02214
    addi s3, a3, 0                      # 1158 0x02218
    lui t0, 0x1000                      # 1159 0x0221c
    addi t0, t0, -1200                  # 1160 0x02220
    slli t1, s0, 7                      # 1161 0x02224
    add t0, t0, t1                      # 1162 0x02228
    ld s4, 16(t0)                       # 1163 0x0222c
    ld s5, 24(t0)                       # 1164 0x02230
    addi s5, s5, -1                     # 1165 0x02234
    ld s6, 112(t0)                      # 1166 0x02238
    lui t0, 0x1                         # 1167 0x0223c
    addi t0, t0, 1536                   # 1168 0x02240
    lui t1, 0x1                         # 1169 0x02244
    addi t1, t1, 1920                   # 1170 0x02248
wl_wbuf_zero:
    sd zero, 0(t0)                      # 1171 0x0224c
    addi t0, t0, 8                      # 1172 0x02250
    bltu t0, t1, wl_wbuf_zero           # 1173 0x02254
    slli t0, s0, 8                      # 1174 0x02258
    ori t0, t0, 28                      # 1175 0x0225c
    slli t1, s1, 12                     # 1176 0x02260
    or t0, t0, t1                       # 1177 0x02264
    slli t1, s2, 24                     # 1178 0x02268
    or t0, t0, t1                       # 1179 0x0226c
    lui t1, 0x1                         # 1180 0x02270
    addi t1, t1, 1536                   # 1181 0x02274
    sd t0, 0(t1)                        # 1182 0x02278
    addi s8, zero, 0                    # 1183 0x0227c
    addi s7, zero, 0                    # 1184 0x02280
wl_loop:
    lui t0, 0x1                         # 1185 0x02284
    slli t1, s0, 8                      # 1186 0x02288
    ori t1, t1, 5                       # 1187 0x0228c
    slli t2, s1, 12                     # 1188 0x02290
    or t1, t1, t2                       # 1189 0x02294
    slli t2, s7, 24                     # 1190 0x02298
    or t1, t1, t2                       # 1191 0x0229c
    sd t1, 0(t0)                        # 1192 0x022a0
    sd s2, 8(t0)                        # 1193 0x022a4
    ld t1, 0(zero)                      # 1194 0x022a8
    ld t2, 8(zero)                      # 1195 0x022ac
    sd t1, 16(t0)                       # 1196 0x022b0
    sd t2, 24(t0)                       # 1197 0x022b4
    sd zero, 32(t0)                     # 1198 0x022b8
    sd zero, 40(t0)                     # 1199 0x022bc
    sd zero, 48(t0)                     # 1200 0x022c0
    sd zero, 56(t0)                     # 1201 0x022c4
    addi t0, zero, 0                    # 1202 0x022c8
    lui a0, 0x1                         # 1203 0x022cc
    addi a1, zero, 64                   # 1204 0x022d0
    lui a2, 0x1                         # 1205 0x022d4
    addi a2, a2, 64                     # 1206 0x022d8
    ecall                               # 1207 0x022dc
    jal ra, hout_nodec                  # 1208 0x022e0
    slli s9, s0, 8                      # 1209 0x022e4
    ori s9, s9, 24                      # 1210 0x022e8
    slli t0, s1, 12                     # 1211 0x022ec
    or s9, s9, t0                       # 1212 0x022f0
    slli t0, s7, 24                     # 1213 0x022f4
    or s9, s9, t0                       # 1214 0x022f8
    beq s3, zero, wl_no_tap             # 1215 0x022fc
    slli t0, s7, 3                      # 1216 0x02300
    lui t1, 0x1                         # 1217 0x02304
    addi t1, t1, 1280                   # 1218 0x02308
    add t1, t1, t0                      # 1219 0x0230c
    ld a7, 0(t1)                        # 1220 0x02310
    addi a3, s9, 0                      # 1221 0x02314
    addi a4, s2, 0                      # 1222 0x02318
    addi a5, zero, 32                   # 1223 0x0231c
    addi a6, zero, 0                    # 1224 0x02320
    jal ra, run_chain_c                 # 1225 0x02324
    add t0, s6, s7                      # 1226 0x02328
    slli t0, t0, 5                      # 1227 0x0232c
    lui t1, 0x2                         # 1228 0x02330
    add t1, t1, t0                      # 1229 0x02334
    sd a0, 0(t1)                        # 1230 0x02338
    sd a1, 8(t1)                        # 1231 0x0233c
    sd a2, 16(t1)                       # 1232 0x02340
    slli t0, s7, 3                      # 1233 0x02344
    lui t1, 0x1                         # 1234 0x02348
    addi t1, t1, 1280                   # 1235 0x0234c
    add t1, t1, t0                      # 1236 0x02350
    ld a6, 0(t1)                        # 1237 0x02354
    sub a7, s5, a6                      # 1238 0x02358
    addi a3, s9, 0                      # 1239 0x0235c
    addi a4, s2, 0                      # 1240 0x02360
    addi a5, zero, 32                   # 1241 0x02364
    jal ra, run_chain_c                 # 1242 0x02368
    jal zero, wl_store_end              # 1243 0x0236c
wl_no_tap:
    addi a3, s9, 0                      # 1244 0x02370
    addi a4, s2, 0                      # 1245 0x02374
    addi a5, zero, 32                   # 1246 0x02378
    addi a6, zero, 0                    # 1247 0x0237c
    addi a7, s5, 0                      # 1248 0x02380
    jal ra, run_chain_c                 # 1249 0x02384
wl_store_end:
    slli t0, s7, 4                      # 1250 0x02388
    lui t1, 0x1                         # 1251 0x0238c
    addi t1, t1, 1544                   # 1252 0x02390
    add t1, t1, t0                      # 1253 0x02394
    sd a0, 0(t1)                        # 1254 0x02398
    andi t2, a2, 31                     # 1255 0x0239c
    slli t2, t2, 59                     # 1256 0x023a0
    or t2, a1, t2                       # 1257 0x023a4
    sd t2, 8(t1)                        # 1258 0x023a8
    srli t2, a2, 5                      # 1259 0x023ac
    sll t2, t2, s7                      # 1260 0x023b0
    or s8, s8, t2                       # 1261 0x023b4
    addi s7, s7, 1                      # 1262 0x023b8
    bltu s7, s4, wl_loop                # 1263 0x023bc
    lui t0, 0x1                         # 1264 0x023c0
    addi t0, t0, 1536                   # 1265 0x023c4
    sd s8, 376(t0)                      # 1266 0x023c8
    addi t0, zero, 0                    # 1267 0x023cc
    lui a0, 0x1                         # 1268 0x023d0
    addi a0, a0, 1536                   # 1269 0x023d4
    addi a1, zero, 384                  # 1270 0x023d8
    lui a2, 0x1                         # 1271 0x023dc
    addi a2, a2, 64                     # 1272 0x023e0
    ecall                               # 1273 0x023e4
    jal ra, hout_nodem                  # 1274 0x023e8
    ld ra, 0(sp)                        # 1275 0x023ec
    ld s0, 8(sp)                        # 1276 0x023f0
    ld s1, 16(sp)                       # 1277 0x023f4
    ld s2, 24(sp)                       # 1278 0x023f8
    ld s3, 32(sp)                       # 1279 0x023fc
    ld s4, 40(sp)                       # 1280 0x02400
    ld s5, 48(sp)                       # 1281 0x02404
    ld s6, 56(sp)                       # 1282 0x02408
    ld s7, 64(sp)                       # 1283 0x0240c
    ld s8, 72(sp)                       # 1284 0x02410
    ld s9, 80(sp)                       # 1285 0x02414
    addi sp, sp, 112                    # 1286 0x02418
    jalr zero, 0(ra)                    # 1287 0x0241c
ht_sign:
    addi sp, sp, -128                   # 1288 0x02420
    sd ra, 0(sp)                        # 1289 0x02424
    sd s0, 8(sp)                        # 1290 0x02428
    sd s1, 16(sp)                       # 1291 0x0242c
    sd s2, 24(sp)                       # 1292 0x02430
    sd s3, 32(sp)                       # 1293 0x02434
    sd s4, 40(sp)                       # 1294 0x02438
    sd s5, 48(sp)                       # 1295 0x0243c
    sd s6, 56(sp)                       # 1296 0x02440
    sd s7, 64(sp)                       # 1297 0x02444
    sd s8, 72(sp)                       # 1298 0x02448
    sd s9, 80(sp)                       # 1299 0x0244c
    sd s10, 88(sp)                      # 1300 0x02450
    sd s11, 96(sp)                      # 1301 0x02454
    addi s0, zero, 0                    # 1302 0x02458
hs_layer_loop:
    lui s1, 0x1000                      # 1303 0x0245c
    addi s1, s1, -1200                  # 1304 0x02460
    slli t0, s0, 7                      # 1305 0x02464
    add s1, s1, t0                      # 1306 0x02468
    ld s11, 0(s1)                       # 1307 0x0246c
    ld t0, 96(s1)                       # 1308 0x02470
    lui t1, 0x1                         # 1309 0x02474
    addi t1, t1, 256                    # 1310 0x02478
    ld t2, 0(t1)                        # 1311 0x0247c
    srl t3, t2, t0                      # 1312 0x02480
    addi t4, zero, 1                    # 1313 0x02484
    sll t4, t4, s11                     # 1314 0x02488
    addi t4, t4, -1                     # 1315 0x0248c
    and s2, t3, t4                      # 1316 0x02490
    add t0, t0, s11                     # 1317 0x02494
    srl s3, t2, t0                      # 1318 0x02498
    addi a0, s0, 0                      # 1319 0x0249c
    xori a1, s2, 1                      # 1320 0x024a0
    addi a2, s3, 0                      # 1321 0x024a4
    addi a3, zero, 0                    # 1322 0x024a8
    jal ra, wots_leaf_sign              # 1323 0x024ac
    lui t0, 0x2                         # 1324 0x024b0
    addi t0, t0, -1536                  # 1325 0x024b4
    sd a0, 0(t0)                        # 1326 0x024b8
    sd a1, 8(t0)                        # 1327 0x024bc
    sd a2, 16(t0)                       # 1328 0x024c0
    ld t1, 88(s1)                       # 1329 0x024c4
    addi t2, zero, 1                    # 1330 0x024c8
    sll t2, t2, t1                      # 1331 0x024cc
    addi t2, t2, -1                     # 1332 0x024d0
    and s6, a0, t2                      # 1333 0x024d4
    lui t0, 0x1                         # 1334 0x024d8
    sd s3, 8(t0)                        # 1335 0x024dc
    lui t1, 0x1                         # 1336 0x024e0
    addi t1, t1, 128                    # 1337 0x024e4
    ld t2, 0(t1)                        # 1338 0x024e8
    sd t2, 16(t0)                       # 1339 0x024ec
    ld t2, 8(t1)                        # 1340 0x024f0
    sd t2, 24(t0)                       # 1341 0x024f4
    ld t2, 16(t1)                       # 1342 0x024f8
    sd t2, 32(t0)                       # 1343 0x024fc
    ld t2, 24(t1)                       # 1344 0x02500
    sd t2, 40(t0)                       # 1345 0x02504
    sd zero, 48(t0)                     # 1346 0x02508
    sd zero, 56(t0)                     # 1347 0x0250c
    slli s7, s0, 8                      # 1348 0x02510
    ori s7, s7, 36                      # 1349 0x02514
    slli t0, s2, 12                     # 1350 0x02518
    or s7, s7, t0                       # 1351 0x0251c
    addi s4, zero, 0                    # 1352 0x02520
    ld s5, 104(s1)                      # 1353 0x02524
hs_grind_loop:
    lui t0, 0x1                         # 1354 0x02528
    slli t1, s4, 24                     # 1355 0x0252c
    or t1, s7, t1                       # 1356 0x02530
    sd t1, 0(t0)                        # 1357 0x02534
    addi t0, zero, 0                    # 1358 0x02538
    lui a0, 0x1                         # 1359 0x0253c
    addi a1, zero, 64                   # 1360 0x02540
    lui a2, 0x1                         # 1361 0x02544
    addi a2, a2, 64                     # 1362 0x02548
    ecall                               # 1363 0x0254c
    addi a0, s0, 0                      # 1364 0x02550
    addi a1, zero, 1                    # 1365 0x02554
    addi a2, s6, 0                      # 1366 0x02558
    jal ra, wots_eval_digest            # 1367 0x0255c
    bne a0, zero, hs_grind_ok           # 1368 0x02560
    addi s4, s4, 1                      # 1369 0x02564
    bltu s4, s5, hs_grind_loop          # 1370 0x02568
    addi a0, zero, 1                    # 1371 0x0256c
    jal zero, hs_exit                   # 1372 0x02570
hs_grind_ok:
    slli t0, s0, 3                      # 1373 0x02574
    lui t1, 0x1                         # 1374 0x02578
    addi t1, t1, 192                    # 1375 0x0257c
    add t1, t1, t0                      # 1376 0x02580
    sd s4, 0(t1)                        # 1377 0x02584
    addi s4, zero, 0                    # 1378 0x02588
    ld s5, 8(s1)                        # 1379 0x0258c
hs_tree_loop:
    xori t0, s2, 1                      # 1380 0x02590
    bne s4, t0, hs_compute_leaf         # 1381 0x02594
    lui t0, 0x2                         # 1382 0x02598
    addi t0, t0, -1536                  # 1383 0x0259c
    ld s6, 0(t0)                        # 1384 0x025a0
    ld s7, 8(t0)                        # 1385 0x025a4
    ld s8, 16(t0)                       # 1386 0x025a8
    jal zero, hs_have_leaf              # 1387 0x025ac
hs_compute_leaf:
    addi a0, s0, 0                      # 1388 0x025b0
    addi a1, s4, 0                      # 1389 0x025b4
    addi a2, s3, 0                      # 1390 0x025b8
    sub a3, s4, s2                      # 1391 0x025bc
    sltiu a3, a3, 1                     # 1392 0x025c0
    jal ra, wots_leaf_sign              # 1393 0x025c4
    addi s6, a0, 0                      # 1394 0x025c8
    addi s7, a1, 0                      # 1395 0x025cc
    addi s8, a2, 0                      # 1396 0x025d0
hs_have_leaf:
    addi s9, zero, 0                    # 1397 0x025d4
    addi s10, s4, 0                     # 1398 0x025d8
hs_stack_loop:
    srl t0, s2, s9                      # 1399 0x025dc
    xori t0, t0, 1                      # 1400 0x025e0
    bne s10, t0, hs_no_auth_tap         # 1401 0x025e4
    ld t1, 120(s1)                      # 1402 0x025e8
    add t1, t1, s9                      # 1403 0x025ec
    slli t1, t1, 5                      # 1404 0x025f0
    lui t2, 0x2                         # 1405 0x025f4
    add t1, t1, t2                      # 1406 0x025f8
    addi t3, s6, 0                      # 1407 0x025fc
    bne s9, zero, hs_auth_store         # 1408 0x02600
    ld t4, 88(s1)                       # 1409 0x02604
    srl t3, t3, t4                      # 1410 0x02608
    sll t3, t3, t4                      # 1411 0x0260c
hs_auth_store:
    sd t3, 0(t1)                        # 1412 0x02610
    sd s7, 8(t1)                        # 1413 0x02614
    sd s8, 16(t1)                       # 1414 0x02618
hs_no_auth_tap:
    andi t0, s10, 1                     # 1415 0x0261c
    bne t0, zero, hs_stack_merge        # 1416 0x02620
    slli t0, s9, 5                      # 1417 0x02624
    lui t1, 0x2                         # 1418 0x02628
    addi t1, t1, -1280                  # 1419 0x0262c
    add t1, t1, t0                      # 1420 0x02630
    sd s6, 0(t1)                        # 1421 0x02634
    sd s7, 8(t1)                        # 1422 0x02638
    sd s8, 16(t1)                       # 1423 0x0263c
    jal zero, hs_tree_next              # 1424 0x02640
hs_stack_merge:
    slli t0, s9, 5                      # 1425 0x02644
    lui t1, 0x2                         # 1426 0x02648
    addi t1, t1, -1280                  # 1427 0x0264c
    add t1, t1, t0                      # 1428 0x02650
    ld a2, 0(t1)                        # 1429 0x02654
    ld a3, 8(t1)                        # 1430 0x02658
    ld a4, 16(t1)                       # 1431 0x0265c
    addi a5, s6, 0                      # 1432 0x02660
    addi a6, s7, 0                      # 1433 0x02664
    addi a7, s8, 0                      # 1434 0x02668
    srli s10, s10, 1                    # 1435 0x0266c
    addi s9, s9, 1                      # 1436 0x02670
    slli a0, s0, 8                      # 1437 0x02674
    ori a0, a0, 32                      # 1438 0x02678
    slli t0, s9, 12                     # 1439 0x0267c
    or a0, a0, t0                       # 1440 0x02680
    slli t0, s10, 16                    # 1441 0x02684
    or a0, a0, t0                       # 1442 0x02688
    addi a1, s3, 0                      # 1443 0x0268c
    jal ra, hash_merge_m                # 1444 0x02690
    beq s9, s11, hs_root_ready          # 1445 0x02694
    jal ra, hout_nodem                  # 1446 0x02698
    addi s6, a0, 0                      # 1447 0x0269c
    addi s7, a1, 0                      # 1448 0x026a0
    addi s8, a2, 0                      # 1449 0x026a4
    jal zero, hs_stack_loop             # 1450 0x026a8
hs_root_ready:
    lui t0, 0x1                         # 1451 0x026ac
    addi t0, t0, 64                     # 1452 0x026b0
    lui t1, 0x1                         # 1453 0x026b4
    addi t1, t1, 128                    # 1454 0x026b8
    ld t2, 0(t0)                        # 1455 0x026bc
    sd t2, 0(t1)                        # 1456 0x026c0
    ld t2, 8(t0)                        # 1457 0x026c4
    sd t2, 8(t1)                        # 1458 0x026c8
    ld t2, 16(t0)                       # 1459 0x026cc
    sd t2, 16(t1)                       # 1460 0x026d0
    ld t2, 24(t0)                       # 1461 0x026d4
    sd t2, 24(t1)                       # 1462 0x026d8
hs_tree_next:
    addi s4, s4, 1                      # 1463 0x026dc
    bltu s4, s5, hs_tree_loop           # 1464 0x026e0
    addi s0, s0, 1                      # 1465 0x026e4
    addi t0, zero, 3                    # 1466 0x026e8
    bltu s0, t0, hs_layer_loop          # 1467 0x026ec
    jal ra, gc_l3                       # 1468 0x026f0
hs_exit:
    ld ra, 0(sp)                        # 1469 0x026f4
    ld s0, 8(sp)                        # 1470 0x026f8
    ld s1, 16(sp)                       # 1471 0x026fc
    ld s2, 24(sp)                       # 1472 0x02700
    ld s3, 32(sp)                       # 1473 0x02704
    ld s4, 40(sp)                       # 1474 0x02708
    ld s5, 48(sp)                       # 1475 0x0270c
    ld s6, 56(sp)                       # 1476 0x02710
    ld s7, 64(sp)                       # 1477 0x02714
    ld s8, 72(sp)                       # 1478 0x02718
    ld s9, 80(sp)                       # 1479 0x0271c
    ld s10, 88(sp)                      # 1480 0x02720
    ld s11, 96(sp)                      # 1481 0x02724
    addi sp, sp, 128                    # 1482 0x02728
    jalr zero, 0(ra)                    # 1483 0x0272c
gc_tb:
    addi sp, sp, -128                   # 1484 0x02730
    addi s0, zero, 0                    # 1485 0x02734
    lui s1, 0x20                        # 1486 0x02738
    lui s2, 0x22                        # 1487 0x0273c
gc_tb__4:
    addi a0, zero, 3                    # 1488 0x02740
    addi a1, s0, 0                      # 1489 0x02744
    addi a2, zero, 0                    # 1490 0x02748
    addi a3, zero, 0                    # 1491 0x0274c
    jal ra, wots_leaf_sign              # 1492 0x02750
    slli t0, s0, 5                      # 1493 0x02754
    add t0, t0, s2                      # 1494 0x02758
    sd a0, 0(t0)                        # 1495 0x0275c
    sd a1, 8(t0)                        # 1496 0x02760
    sd a2, 16(t0)                       # 1497 0x02764
    addi s0, s0, 1                      # 1498 0x02768
    addi t0, zero, 256                  # 1499 0x0276c
    bltu s0, t0, gc_tb__4               # 1500 0x02770
    addi s3, zero, 128                  # 1501 0x02774
    addi s4, zero, 1                    # 1502 0x02778
gc_tb__19:
    addi s5, zero, 0                    # 1503 0x0277c
gc_tb__20:
    add s6, s3, s5                      # 1504 0x02780
    slli t0, s6, 6                      # 1505 0x02784
    add t0, t0, s1                      # 1506 0x02788
    ld a2, 0(t0)                        # 1507 0x0278c
    ld a3, 8(t0)                        # 1508 0x02790
    ld a4, 16(t0)                       # 1509 0x02794
    ld a5, 32(t0)                       # 1510 0x02798
    ld a6, 40(t0)                       # 1511 0x0279c
    ld a7, 48(t0)                       # 1512 0x027a0
    slli a0, s4, 12                     # 1513 0x027a4
    ori a0, a0, 800                     # 1514 0x027a8
    slli t1, s5, 16                     # 1515 0x027ac
    or a0, a0, t1                       # 1516 0x027b0
    addi a1, zero, 0                    # 1517 0x027b4
    jal ra, hash_merge_m                # 1518 0x027b8
    jal ra, hout_nodem                  # 1519 0x027bc
    slli t0, s6, 5                      # 1520 0x027c0
    add t0, t0, s1                      # 1521 0x027c4
    sd a0, 0(t0)                        # 1522 0x027c8
    sd a1, 8(t0)                        # 1523 0x027cc
    sd a2, 16(t0)                       # 1524 0x027d0
    addi s5, s5, 1                      # 1525 0x027d4
    bltu s5, s3, gc_tb__20              # 1526 0x027d8
    srli s3, s3, 1                      # 1527 0x027dc
    addi s4, s4, 1                      # 1528 0x027e0
    addi t0, zero, 2                    # 1529 0x027e4
    bgeu s3, t0, gc_tb__19              # 1530 0x027e8
    addi sp, sp, 128                    # 1531 0x027ec
    lui t0, 0x1                         # 1532 0x027f0
    jal zero, start__1                  # 1533 0x027f4
gc_gx:
    lui t0, 0x1                         # 1534 0x027f8
    ld t2, 96(t0)                       # 1535 0x027fc
    srli t3, t2, 36                     # 1536 0x02800
    andi t3, t3, 1                      # 1537 0x02804
    slli t3, t3, 5                      # 1538 0x02808
    lui t4, 0x20                        # 1539 0x0280c
    addi t4, t4, 96                     # 1540 0x02810
    sub t3, t4, t3                      # 1541 0x02814
    ld t3, 0(t3)                        # 1542 0x02818
    slli t3, t3, 48                     # 1543 0x0281c
    xor t2, t2, t3                      # 1544 0x02820
    sd t2, 96(t0)                       # 1545 0x02824
    jal zero, check_hmsg                # 1546 0x02828
gc_l3:
    lui s1, 0x1000                      # 1547 0x0282c
    addi s1, s1, -1200                  # 1548 0x02830
    slli t0, s0, 7                      # 1549 0x02834
    add s1, s1, t0                      # 1550 0x02838
    ld s11, 0(s1)                       # 1551 0x0283c
    ld t0, 96(s1)                       # 1552 0x02840
    lui t1, 0x1                         # 1553 0x02844
    addi t1, t1, 256                    # 1554 0x02848
    ld t2, 0(t1)                        # 1555 0x0284c
    srl t3, t2, t0                      # 1556 0x02850
    addi t4, zero, 1                    # 1557 0x02854
    sll t4, t4, s11                     # 1558 0x02858
    addi t4, t4, -1                     # 1559 0x0285c
    and s2, t3, t4                      # 1560 0x02860
    add t0, t0, s11                     # 1561 0x02864
    srl s3, t2, t0                      # 1562 0x02868
    addi a0, s0, 0                      # 1563 0x0286c
    xori a1, s2, 1                      # 1564 0x02870
    addi a2, s3, 0                      # 1565 0x02874
    addi a3, zero, 0                    # 1566 0x02878
    slli t0, a1, 5                      # 1567 0x0287c
    lui t1, 0x22                        # 1568 0x02880
    add t0, t0, t1                      # 1569 0x02884
    ld a0, 0(t0)                        # 1570 0x02888
    ld a1, 8(t0)                        # 1571 0x0288c
    ld a2, 16(t0)                       # 1572 0x02890
    lui t0, 0x2                         # 1573 0x02894
    addi t0, t0, -1536                  # 1574 0x02898
    sd a0, 0(t0)                        # 1575 0x0289c
    sd a1, 8(t0)                        # 1576 0x028a0
    sd a2, 16(t0)                       # 1577 0x028a4
    ld t1, 88(s1)                       # 1578 0x028a8
    addi t2, zero, 1                    # 1579 0x028ac
    sll t2, t2, t1                      # 1580 0x028b0
    addi t2, t2, -1                     # 1581 0x028b4
    and s6, a0, t2                      # 1582 0x028b8
    lui t0, 0x1                         # 1583 0x028bc
    sd s3, 8(t0)                        # 1584 0x028c0
    lui t1, 0x1                         # 1585 0x028c4
    addi t1, t1, 128                    # 1586 0x028c8
    ld t2, 0(t1)                        # 1587 0x028cc
    sd t2, 16(t0)                       # 1588 0x028d0
    ld t2, 8(t1)                        # 1589 0x028d4
    sd t2, 24(t0)                       # 1590 0x028d8
    ld t2, 16(t1)                       # 1591 0x028dc
    sd t2, 32(t0)                       # 1592 0x028e0
    ld t2, 24(t1)                       # 1593 0x028e4
    sd t2, 40(t0)                       # 1594 0x028e8
    sd zero, 48(t0)                     # 1595 0x028ec
    sd zero, 56(t0)                     # 1596 0x028f0
    slli s7, s0, 8                      # 1597 0x028f4
    ori s7, s7, 36                      # 1598 0x028f8
    slli t0, s2, 12                     # 1599 0x028fc
    or s7, s7, t0                       # 1600 0x02900
    addi s4, zero, 0                    # 1601 0x02904
    ld s5, 104(s1)                      # 1602 0x02908
gc_l3__56:
    lui t0, 0x1                         # 1603 0x0290c
    slli t1, s4, 24                     # 1604 0x02910
    or t1, s7, t1                       # 1605 0x02914
    sd t1, 0(t0)                        # 1606 0x02918
    addi t0, zero, 0                    # 1607 0x0291c
    lui a0, 0x1                         # 1608 0x02920
    addi a1, zero, 64                   # 1609 0x02924
    lui a2, 0x1                         # 1610 0x02928
    addi a2, a2, 64                     # 1611 0x0292c
    ecall                               # 1612 0x02930
    addi a0, s0, 0                      # 1613 0x02934
    addi a1, zero, 1                    # 1614 0x02938
    addi a2, s6, 0                      # 1615 0x0293c
    jal ra, wots_eval_digest            # 1616 0x02940
    bne a0, zero, gc_l3__75             # 1617 0x02944
    addi s4, s4, 1                      # 1618 0x02948
    bltu s4, s5, gc_l3__56              # 1619 0x0294c
    addi a0, zero, 1                    # 1620 0x02950
    jal zero, hs_exit                   # 1621 0x02954
gc_l3__75:
    slli t0, s0, 3                      # 1622 0x02958
    lui t1, 0x1                         # 1623 0x0295c
    addi t1, t1, 192                    # 1624 0x02960
    add t1, t1, t0                      # 1625 0x02964
    sd s4, 0(t1)                        # 1626 0x02968
    addi s4, zero, 0                    # 1627 0x0296c
    addi a0, s0, 0                      # 1628 0x02970
    addi a1, s2, 0                      # 1629 0x02974
    addi a2, s3, 0                      # 1630 0x02978
    addi a3, zero, 1                    # 1631 0x0297c
    jal ra, wots_leaf_sign              # 1632 0x02980
    addi s9, zero, 0                    # 1633 0x02984
    addi s8, zero, 256                  # 1634 0x02988
gc_l3__88:
    srl t0, s2, s9                      # 1635 0x0298c
    xori t0, t0, 1                      # 1636 0x02990
    add t0, t0, s8                      # 1637 0x02994
    slli t0, t0, 5                      # 1638 0x02998
    lui t1, 0x20                        # 1639 0x0299c
    add t0, t0, t1                      # 1640 0x029a0
    ld t3, 0(t0)                        # 1641 0x029a4
    ld t4, 8(t0)                        # 1642 0x029a8
    ld t5, 16(t0)                       # 1643 0x029ac
    bne s9, zero, gc_l3__101            # 1644 0x029b0
    ld t6, 88(s1)                       # 1645 0x029b4
    srl t3, t3, t6                      # 1646 0x029b8
    sll t3, t3, t6                      # 1647 0x029bc
gc_l3__101:
    addi t6, zero, 7                    # 1648 0x029c0
    bne s9, t6, gc_l3__105              # 1649 0x029c4
    srli t3, t3, 16                     # 1650 0x029c8
    slli t3, t3, 16                     # 1651 0x029cc
gc_l3__105:
    ld t1, 120(s1)                      # 1652 0x029d0
    add t1, t1, s9                      # 1653 0x029d4
    slli t1, t1, 5                      # 1654 0x029d8
    lui t2, 0x2                         # 1655 0x029dc
    add t1, t1, t2                      # 1656 0x029e0
    sd t3, 0(t1)                        # 1657 0x029e4
    sd t4, 8(t1)                        # 1658 0x029e8
    sd t5, 16(t1)                       # 1659 0x029ec
    srli s8, s8, 1                      # 1660 0x029f0
    addi s9, s9, 1                      # 1661 0x029f4
    bltu s9, s11, gc_l3__88             # 1662 0x029f8
    addi a0, zero, 0                    # 1663 0x029fc
    jal zero, hs_exit                   # 1664 0x02a00
