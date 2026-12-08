# verify: the 2,852-byte dense image's verifyCode: K's src/f5_verify.s with the dense patch (mk_src.py, from params.py);
# lines marked PATCH changed; build_f5d.py appends src/f5d_dense.s.
# images/f5_verify.code; labels from AutoLayout.lean where they exist, else <label>__<words after it>.
# Assemble with build.py (rv.py syntax: one word per line, loads/stores `op r, imm(base)`).
start:
    jal ra, vf_entry_shim               #    0 0x01000  PATCH: entry: through the sp shim (ra = 0x1004; unpack_sig returns to word 1) (was `jal ra, unpack_sig`)
    bne a0, zero, ver_fail              #    1 0x01004
    lui t0, 0x1                         #    2 0x01008
    addi t0, t0, 160                    #    3 0x0100c
    ld t1, 0(t0)                        #    4 0x01010
    ld t2, 8(t0)                        #    5 0x01014
    ld t3, 16(t0)                       #    6 0x01018
    slli t3, t3, 8                      #    7 0x0101c
    ori t3, t3, 3                       #    8 0x01020
    lui t4, 0x1                         #    9 0x01024
    sd t3, 0(t4)                        #   10 0x01028
    sd zero, 8(t4)                      #   11 0x0102c
    sd t1, 16(t4)                       #   12 0x01030
    sd t2, 24(t4)                       #   13 0x01034
    ld t1, 48(zero)                     #   14 0x01038
    sd t1, 32(t4)                       #   15 0x0103c
    ld t1, 56(zero)                     #   16 0x01040
    sd t1, 40(t4)                       #   17 0x01044
    ld t1, 64(zero)                     #   18 0x01048
    sd t1, 48(t4)                       #   19 0x0104c
    ld t1, 72(zero)                     #   20 0x01050
    sd t1, 56(t4)                       #   21 0x01054
    addi t0, zero, 0                    #   22 0x01058
    lui a0, 0x1                         #   23 0x0105c
    addi a1, zero, 64                   #   24 0x01060
    lui a2, 0x1                         #   25 0x01064
    addi a2, a2, 96                     #   26 0x01068
    ecall                               #   27 0x0106c
    jal ra, gc_hook                     #   28 0x01070
    beq a0, zero, ver_fail              #   29 0x01074
    jal ra, decode_hmsg                 #   30 0x01078
    jal ra, bgs_verify                  #   31 0x0107c
    jal ra, ht_verify                   #   32 0x01080
    bne a0, zero, ver_fail              #   33 0x01084
    addi t0, zero, 1                    #   34 0x01088
    addi a0, zero, 0                    #   35 0x0108c
    ecall                               #   36 0x01090
ver_fail:
    addi t0, zero, 1                    #   37 0x01094
    addi a0, zero, 1                    #   38 0x01098
    ecall                               #   39 0x0109c
hout_nodec:
    lui t0, 0x1                         #   40 0x010a0
    addi t0, t0, 64                     #   41 0x010a4
    ld a0, 0(t0)                        #   42 0x010a8
    ld a1, 8(t0)                        #   43 0x010ac
    slli a1, a1, 5                      #   44 0x010b0
    srli a1, a1, 5                      #   45 0x010b4
    ld t1, 16(t0)                       #   46 0x010b8
    ld t2, 24(t0)                       #   47 0x010bc
    addi a2, zero, 35                   #   48 0x010c0
    remu t1, t1, a2                     #   49 0x010c4
    remu t2, t2, a2                     #   50 0x010c8
    slli t2, t2, 4                      #   51 0x010cc
    add t1, t1, t2                      #   52 0x010d0
    remu a2, t1, a2                     #   53 0x010d4
    jalr zero, 0(ra)                    #   54 0x010d8
hout_nodem:
    lui t0, 0x1                         #   55 0x010dc
    addi t0, t0, 64                     #   56 0x010e0
    ld a0, 0(t0)                        #   57 0x010e4
    ld a1, 8(t0)                        #   58 0x010e8
    slli a1, a1, 6                      #   59 0x010ec
    srli a1, a1, 6                      #   60 0x010f0
    ld t1, 16(t0)                       #   61 0x010f4
    ld t2, 24(t0)                       #   62 0x010f8
    addi a2, zero, 35                   #   63 0x010fc
    remu t1, t1, a2                     #   64 0x01100
    remu t2, t2, a2                     #   65 0x01104
    slli t2, t2, 4                      #   66 0x01108
    add t1, t1, t2                      #   67 0x0110c
    remu a2, t1, a2                     #   68 0x01110
    jalr zero, 0(ra)                    #   69 0x01114
hash_merge_c:
    lui t1, 0x1                         #   70 0x01118
    sd a0, 0(t1)                        #   71 0x0111c
    sd a1, 8(t1)                        #   72 0x01120
    sd a2, 16(t1)                       #   73 0x01124
    sd a3, 24(t1)                       #   74 0x01128
    sd a5, 32(t1)                       #   75 0x0112c
    sd a6, 40(t1)                       #   76 0x01130
    sd a4, 48(t1)                       #   77 0x01134
    sd a7, 56(t1)                       #   78 0x01138
    addi t0, zero, 0                    #   79 0x0113c
    addi a0, t1, 0                      #   80 0x01140
    addi a1, zero, 64                   #   81 0x01144
    lui a2, 0x1                         #   82 0x01148
    addi a2, a2, 64                     #   83 0x0114c
    ecall                               #   84 0x01150
    jalr zero, 0(ra)                    #   85 0x01154
hash_merge_m:
    lui t1, 0x1                         #   86 0x01158
    slli t2, a4, 58                     #   87 0x0115c
    or t2, a3, t2                       #   88 0x01160
    slli t3, a7, 58                     #   89 0x01164
    or t3, a6, t3                       #   90 0x01168
    sd a0, 0(t1)                        #   91 0x0116c
    sd a1, 8(t1)                        #   92 0x01170
    sd a2, 16(t1)                       #   93 0x01174
    sd t2, 24(t1)                       #   94 0x01178
    sd a5, 32(t1)                       #   95 0x0117c
    sd t3, 40(t1)                       #   96 0x01180
    sd zero, 48(t1)                     #   97 0x01184
    sd zero, 56(t1)                     #   98 0x01188
    addi t0, zero, 0                    #   99 0x0118c
    addi a0, t1, 0                      #  100 0x01190
    addi a1, zero, 64                   #  101 0x01194
    lui a2, 0x1                         #  102 0x01198
    addi a2, a2, 64                     #  103 0x0119c
    ecall                               #  104 0x011a0
    jalr zero, 0(ra)                    #  105 0x011a4
run_chain_c:
    beq a7, zero, run_chain_c_done      #  106 0x011a8
    addi t3, a0, 0                      #  107 0x011ac
    addi t4, a1, 0                      #  108 0x011b0
    addi t5, a2, 0                      #  109 0x011b4
    lui t6, 0x1                         #  110 0x011b8
    sd a4, 8(t6)                        #  111 0x011bc
    sd zero, 32(t6)                     #  112 0x011c0
    sd zero, 40(t6)                     #  113 0x011c4
    sd zero, 56(t6)                     #  114 0x011c8
run_chain_c_loop:
    sll t1, a6, a5                      #  115 0x011cc
    or t1, t1, a3                       #  116 0x011d0
    sd t1, 0(t6)                        #  117 0x011d4
    sd t3, 16(t6)                       #  118 0x011d8
    sd t4, 24(t6)                       #  119 0x011dc
    sd t5, 48(t6)                       #  120 0x011e0
    addi t0, zero, 0                    #  121 0x011e4
    addi a0, t6, 0                      #  122 0x011e8
    addi a1, zero, 64                   #  123 0x011ec
    lui a2, 0x1                         #  124 0x011f0
    addi a2, a2, 64                     #  125 0x011f4
    ecall                               #  126 0x011f8
    ld t3, 0(a2)                        #  127 0x011fc
    ld t4, 8(a2)                        #  128 0x01200
    slli t4, t4, 5                      #  129 0x01204
    srli t4, t4, 5                      #  130 0x01208
    ld t1, 16(a2)                       #  131 0x0120c
    ld t2, 24(a2)                       #  132 0x01210
    addi t5, zero, 35                   #  133 0x01214
    remu t1, t1, t5                     #  134 0x01218
    remu t2, t2, t5                     #  135 0x0121c
    slli t2, t2, 4                      #  136 0x01220
    add t1, t1, t2                      #  137 0x01224
    remu t5, t1, t5                     #  138 0x01228
    addi a6, a6, 1                      #  139 0x0122c
    addi a7, a7, -1                     #  140 0x01230
    bne a7, zero, run_chain_c_loop      #  141 0x01234
    addi a0, t3, 0                      #  142 0x01238
    addi a1, t4, 0                      #  143 0x0123c
    addi a2, t5, 0                      #  144 0x01240
run_chain_c_done:
    jalr zero, 0(ra)                    #  145 0x01244
unrank_shape:
    lui t0, 0x1000                      #  146 0x01248
    addi t0, t0, -656                   #  147 0x0124c
    slli t1, a0, 3                      #  148 0x01250
    add t0, t0, t1                      #  149 0x01254
    lbu a3, 5(t0)                       #  150 0x01258
    lbu a4, 6(t0)                       #  151 0x0125c
    lbu t1, 7(t0)                       #  152 0x01260
    slli t1, t1, 2                      #  153 0x01264
    lui a5, 0x1000                      #  154 0x01268
    addi a5, a5, -624                   #  155 0x0126c
    add a5, a5, t1                      #  156 0x01270
    addi a6, zero, 0                    #  157 0x01274
unrank_k_loop:
    add t1, t0, a6                      #  158 0x01278
    lbu t2, 0(t1)                       #  159 0x0127c
    bltu t2, a4, unrank_hi_ok           #  160 0x01280
    addi t2, a4, 0                      #  161 0x01284
unrank_hi_ok:
    addi t3, zero, 0                    #  162 0x01288
    beq t2, zero, unrank_pick_done      #  163 0x0128c
unrank_d_loop:
    sub t4, a4, t3                      #  164 0x01290
    slli t4, t4, 1                      #  165 0x01294
    add t4, a5, t4                      #  166 0x01298
    lhu t5, 0(t4)                       #  167 0x0129c
    bltu a1, t5, unrank_pick_done       #  168 0x012a0
    sub a1, a1, t5                      #  169 0x012a4
    addi t3, t3, 1                      #  170 0x012a8
    bltu t3, t2, unrank_d_loop          #  171 0x012ac
unrank_pick_done:
    slli t4, a6, 3                      #  172 0x012b0
    add t4, a2, t4                      #  173 0x012b4
    sd t3, 0(t4)                        #  174 0x012b8
    sub a4, a4, t3                      #  175 0x012bc
    addi a5, a5, 36                     #  176 0x012c0
    addi a6, a6, 1                      #  177 0x012c4
    bltu a6, a3, unrank_k_loop          #  178 0x012c8
    jalr zero, 0(ra)                    #  179 0x012cc
check_hmsg:
    lui t0, 0x1                         #  180 0x012d0
    addi t0, t0, 96                     #  181 0x012d4
    lui t1, 0x1000                      #  182 0x012d8
    addi t1, t1, -688                   #  183 0x012dc
    ld t2, 0(t0)                        #  184 0x012e0
    srli t2, t2, 37                     #  185 0x012e4
    addi t3, zero, 1228                 #  186 0x012e8
    bgeu t2, t3, check_hmsg_fail        #  187 0x012ec
    ld t2, 16(t0)                       #  188 0x012f0
    ld t3, 0(t1)                        #  189 0x012f4
    bgeu t2, t3, check_hmsg_fail        #  190 0x012f8
    ld t2, 24(t0)                       #  191 0x012fc
    ld t3, 16(t1)                       #  192 0x01300
    bgeu t2, t3, check_hmsg_fail        #  193 0x01304
    addi a0, zero, 1                    #  194 0x01308
    jalr zero, 0(ra)                    #  195 0x0130c
check_hmsg_fail:
    addi a0, zero, 0                    #  196 0x01310
    jalr zero, 0(ra)                    #  197 0x01314
decode_hmsg:
    addi sp, sp, -64                    #  198 0x01318
    sd ra, 0(sp)                        #  199 0x0131c
    sd s0, 8(sp)                        #  200 0x01320
    sd s1, 16(sp)                       #  201 0x01324
    sd s2, 24(sp)                       #  202 0x01328
    sd s3, 32(sp)                       #  203 0x0132c
    sd s4, 40(sp)                       #  204 0x01330
    lui t0, 0x1                         #  205 0x01334
    addi t0, t0, 96                     #  206 0x01338
    ld t1, 0(t0)                        #  207 0x0133c
    slli t1, t1, 27                     #  208 0x01340
    srli t1, t1, 27                     #  209 0x01344
    lui t2, 0x1                         #  210 0x01348
    addi t2, t2, 256                    #  211 0x0134c
    sd t1, 0(t2)                        #  212 0x01350
    ld t1, 8(t0)                        #  213 0x01354
    srli t3, t1, 47                     #  214 0x01358
    andi t3, t3, 31                     #  215 0x0135c
    sd t3, 8(t2)                        #  216 0x01360
    lui t4, 0x1                         #  217 0x01364
    addi t4, t4, 272                    #  218 0x01368
    lui t5, 0x1                         #  219 0x0136c
    addi t5, t5, 368                    #  220 0x01370
    sd t3, 0(t5)                        #  221 0x01374
    addi t6, zero, 0                    #  222 0x01378
    addi a0, zero, 11                   #  223 0x0137c
dec_edges_loop:
    andi a1, t1, 15                     #  224 0x01380
    slli a2, t6, 3                      #  225 0x01384
    add a3, t4, a2                      #  226 0x01388
    sd a1, 0(a3)                        #  227 0x0138c
    andi t3, t3, 15                     #  228 0x01390
    slli t3, t3, 4                      #  229 0x01394
    or t3, t3, a1                       #  230 0x01398
    add a3, t5, a2                      #  231 0x0139c
    sd t3, 8(a3)                        #  232 0x013a0
    srli t1, t1, 4                      #  233 0x013a4
    addi t6, t6, 1                      #  234 0x013a8
    bltu t6, a0, dec_edges_loop         #  235 0x013ac
    andi a1, t1, 7                      #  236 0x013b0
    sd a1, 88(t4)                       #  237 0x013b4
    lui t1, 0x1000                      #  238 0x013b8
    addi t1, t1, -688                   #  239 0x013bc
    ld s0, 16(t0)                       #  240 0x013c0
    ld t2, 8(t1)                        #  241 0x013c4
    remu s0, s0, t2                     #  242 0x013c8
    addi t2, zero, 375                  #  243 0x013cc
    remu a1, s0, t2                     #  244 0x013d0
    divu s0, s0, t2                     #  245 0x013d4
    addi a0, zero, 0                    #  246 0x013d8
    lui a2, 0x1                         #  247 0x013dc
    addi a2, a2, 512                    #  248 0x013e0
    jal ra, unrank_shape                #  249 0x013e4
    addi s1, zero, 1                    #  250 0x013e8
    addi s2, zero, 5                    #  251 0x013ec
dec_gl_hi_loop:
    addi t2, zero, 240                  #  252 0x013f0
    remu a1, s0, t2                     #  253 0x013f4
    divu s0, s0, t2                     #  254 0x013f8
    addi a0, zero, 1                    #  255 0x013fc
    slli a2, s1, 6                      #  256 0x01400
    lui t3, 0x1                         #  257 0x01404
    addi t3, t3, 512                    #  258 0x01408
    add a2, a2, t3                      #  259 0x0140c
    jal ra, unrank_shape                #  260 0x01410
    addi s1, s1, 1                      #  261 0x01414
    bltu s1, s2, dec_gl_hi_loop         #  262 0x01418
    addi s1, zero, 6                    #  263 0x0141c
    addi s2, zero, 7                    #  264 0x01420
dec_gl_mid_loop:
    addi t2, zero, 240                  #  265 0x01424
    remu a1, s0, t2                     #  266 0x01428
    divu s0, s0, t2                     #  267 0x0142c
    addi a0, zero, 1                    #  268 0x01430
    slli a2, s1, 6                      #  269 0x01434
    lui t3, 0x1                         #  270 0x01438
    addi t3, t3, 512                    #  271 0x0143c
    add a2, a2, t3                      #  272 0x01440
    jal ra, unrank_shape                #  273 0x01444
    addi s1, s1, 1                      #  274 0x01448
    bltu s1, s2, dec_gl_mid_loop        #  275 0x0144c
    lui t0, 0x1                         #  276 0x01450
    addi t0, t0, 96                     #  277 0x01454
    lui t1, 0x1000                      #  278 0x01458
    addi t1, t1, -688                   #  279 0x0145c
    ld s0, 24(t0)                       #  280 0x01460
    ld t2, 24(t1)                       #  281 0x01464
    remu s0, s0, t2                     #  282 0x01468
    addi s1, zero, 7                    #  283 0x0146c
    addi s2, zero, 11                   #  284 0x01470
dec_gl_lo_loop:
    addi t2, zero, 240                  #  285 0x01474
    remu a1, s0, t2                     #  286 0x01478
    divu s0, s0, t2                     #  287 0x0147c
    addi a0, zero, 1                    #  288 0x01480
    slli a2, s1, 6                      #  289 0x01484
    lui t3, 0x1                         #  290 0x01488
    addi t3, t3, 512                    #  291 0x0148c
    add a2, a2, t3                      #  292 0x01490
    jal ra, unrank_shape                #  293 0x01494
    addi s1, s1, 1                      #  294 0x01498
    bltu s1, s2, dec_gl_lo_loop         #  295 0x0149c
    addi t2, zero, 1218                 #  296 0x014a0
    remu a1, s0, t2                     #  297 0x014a4
    divu s0, s0, t2                     #  298 0x014a8
    addi a0, zero, 2                    #  299 0x014ac
    lui a2, 0x1                         #  300 0x014b0
    addi a2, a2, 832                    #  301 0x014b4
    jal ra, unrank_shape                #  302 0x014b8
    addi t2, zero, 510                  #  303 0x014bc
    remu a1, s0, t2                     #  304 0x014c0
    addi a0, zero, 3                    #  305 0x014c4
    lui a2, 0x1                         #  306 0x014c8
    addi a2, a2, 1216                   #  307 0x014cc
    jal ra, unrank_shape                #  308 0x014d0
    ld ra, 0(sp)                        #  309 0x014d4
    ld s0, 8(sp)                        #  310 0x014d8
    ld s1, 16(sp)                       #  311 0x014dc
    ld s2, 24(sp)                       #  312 0x014e0
    ld s3, 32(sp)                       #  313 0x014e4
    ld s4, 40(sp)                       #  314 0x014e8
    addi sp, sp, 64                     #  315 0x014ec
    jalr zero, 0(ra)                    #  316 0x014f0
wots_eval_digest:
    jal zero, dense_eval                #  317 0x014f4  PATCH: wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`)
vf_entry_shim:
    lui sp, 0x1000                      #  318 0x014f8  PATCH: entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `addi t0, t0, 64`)
    addi sp, sp, -1200                  #  319 0x014fc  PATCH: entry shim: the data now starts below 0xfffb50; set sp = 0xfffb50 (the base's initial sp) first (was `ld t3, 0(t0)`)
    jal zero, unpack_sig                #  320 0x01500  PATCH: entry shim: tail-jump to unpack_sig (returns to 0x1004) (was `ld t4, 8(t0)`)
    slli t4, t4, 6                      #  321 0x01504
    srli t4, t4, 6                      #  322 0x01508
    ld t1, 16(t0)                       #  323 0x0150c
    ld t2, 24(t0)                       #  324 0x01510
    addi t5, zero, 35                   #  325 0x01514
    remu t1, t1, t5                     #  326 0x01518
    remu t2, t2, t5                     #  327 0x0151c
    slli t2, t2, 4                      #  328 0x01520
    add t1, t1, t2                      #  329 0x01524
    remu t1, t1, t5                     #  330 0x01528
    slli t1, t1, 58                     #  331 0x0152c
    or t4, t4, t1                       #  332 0x01530
    lui t0, 0x1000                      #  333 0x01534
    addi t0, t0, -1200                  #  334 0x01538
    slli t1, a0, 7                      #  335 0x0153c
    add t0, t0, t1                      #  336 0x01540
    ld t1, 48(t0)                       #  337 0x01544
    divu t5, t3, t1                     #  338 0x01548
    remu t3, t3, t1                     #  339 0x0154c
    ld t2, 64(t0)                       #  340 0x01550
    bgeu t5, t2, wed_fail               #  341 0x01554
    ld t1, 56(t0)                       #  342 0x01558
    divu t6, t4, t1                     #  343 0x0155c
    remu t4, t4, t1                     #  344 0x01560
    ld a3, 72(t0)                       #  345 0x01564
    bgeu t6, a3, wed_fail               #  346 0x01568
    mul a4, t2, t6                      #  347 0x0156c
    add a4, a4, t5                      #  348 0x01570
    beq a1, zero, wed_extract           #  349 0x01574
    bne a4, a2, wed_fail                #  350 0x01578
wed_extract:
    ld a5, 24(t0)                       #  351 0x0157c
    ld a6, 32(t0)                       #  352 0x01580
    ld a7, 40(t0)                       #  353 0x01584
    lui t5, 0x1                         #  354 0x01588
    addi t5, t5, 1280                   #  355 0x0158c
    addi t6, zero, 0                    #  356 0x01590
    addi a3, zero, 0                    #  357 0x01594
wed_lo_loop:
    remu t1, t3, a5                     #  358 0x01598
    divu t3, t3, a5                     #  359 0x0159c
    sd t1, 0(t5)                        #  360 0x015a0
    add t6, t6, t1                      #  361 0x015a4
    addi t5, t5, 8                      #  362 0x015a8
    addi a3, a3, 1                      #  363 0x015ac
    bltu a3, a6, wed_lo_loop            #  364 0x015b0
    addi a3, zero, 0                    #  365 0x015b4
wed_hi_loop:
    remu t1, t4, a5                     #  366 0x015b8
    divu t4, t4, a5                     #  367 0x015bc
    sd t1, 0(t5)                        #  368 0x015c0
    add t6, t6, t1                      #  369 0x015c4
    addi t5, t5, 8                      #  370 0x015c8
    addi a3, a3, 1                      #  371 0x015cc
    bltu a3, a7, wed_hi_loop            #  372 0x015d0
    ld t1, 80(t0)                       #  373 0x015d4
    bltu t1, t6, wed_fail               #  374 0x015d8
    sub t2, t1, t6                      #  375 0x015dc
    bgeu t2, a5, wed_fail               #  376 0x015e0
    sd t2, 0(t5)                        #  377 0x015e4
    addi a0, zero, 1                    #  378 0x015e8
    addi a1, a4, 0                      #  379 0x015ec
    jalr zero, 0(ra)                    #  380 0x015f0
wed_fail:
    addi a0, zero, 0                    #  381 0x015f4
    addi a1, zero, 0                    #  382 0x015f8
    jalr zero, 0(ra)                    #  383 0x015fc
divmod_u32:
    lui t0, 0x2                         #  384 0x01600
    addi t0, t0, -1576                  #  385 0x01604
    lui t1, 0x2                         #  386 0x01608
    addi t1, t1, -1856                  #  387 0x0160c
    addi t2, zero, 0                    #  388 0x01610
divmod_loop:
    ld t3, 0(t0)                        #  389 0x01614
    slli t4, t2, 32                     #  390 0x01618
    or t4, t4, t3                       #  391 0x0161c
    divu t5, t4, a0                     #  392 0x01620
    remu t2, t4, a0                     #  393 0x01624
    sd t5, 0(t0)                        #  394 0x01628
    addi t0, t0, -8                     #  395 0x0162c
    bgeu t0, t1, divmod_loop            #  396 0x01630
    addi a0, t2, 0                      #  397 0x01634
    jalr zero, 0(ra)                    #  398 0x01638
bit_get:
    srli t0, a0, 3                      #  399 0x0163c
    andi t1, a0, 7                      #  400 0x01640
    lui t2, 0x2                         #  401 0x01644
    addi t2, t2, -2048                  #  402 0x01648
    add t2, t2, t0                      #  403 0x0164c
    lbu t3, 0(t2)                       #  404 0x01650
    lbu t4, 1(t2)                       #  405 0x01654
    slli t4, t4, 8                      #  406 0x01658
    or t3, t3, t4                       #  407 0x0165c
    lbu t4, 2(t2)                       #  408 0x01660
    slli t4, t4, 16                     #  409 0x01664
    or t3, t3, t4                       #  410 0x01668
    lbu t4, 3(t2)                       #  411 0x0166c
    slli t4, t4, 24                     #  412 0x01670
    or t3, t3, t4                       #  413 0x01674
    srl t3, t3, t1                      #  414 0x01678
    addi t4, zero, 1                    #  415 0x0167c
    sll t4, t4, a1                      #  416 0x01680
    addi t4, t4, -1                     #  417 0x01684
    and a0, t3, t4                      #  418 0x01688
    jalr zero, 0(ra)                    #  419 0x0168c
load_le_bytes:
    addi t0, a0, 0                      #  420 0x01690
    addi a0, zero, 0                    #  421 0x01694
    addi t1, zero, 0                    #  422 0x01698
    addi t2, zero, 0                    #  423 0x0169c
load_le_loop:
    add t3, t0, t2                      #  424 0x016a0
    lbu t4, 0(t3)                       #  425 0x016a4
    sll t4, t4, t1                      #  426 0x016a8
    or a0, a0, t4                       #  427 0x016ac
    addi t1, t1, 8                      #  428 0x016b0
    addi t2, t2, 1                      #  429 0x016b4
    bltu t2, a1, load_le_loop           #  430 0x016b8
    jalr zero, 0(ra)                    #  431 0x016bc
unpack_sig:
    addi sp, sp, -64                    #  432 0x016c0
    sd ra, 0(sp)                        #  433 0x016c4
    sd s0, 8(sp)                        #  434 0x016c8
    sd s1, 16(sp)                       #  435 0x016cc
    sd s2, 24(sp)                       #  436 0x016d0
    sd s3, 32(sp)                       #  437 0x016d4
    sd s4, 40(sp)                       #  438 0x016d8
    sd s5, 48(sp)                       #  439 0x016dc
    lui s0, 0x1                         #  440 0x016e0
    addi s0, s0, -1312                  #  441 0x016e4  PATCH: tail at wire byte 2704 (was `addi s0, s0, -1311`)
    lui s1, 0x2                         #  442 0x016e8
    addi s1, s1, -1856                  #  443 0x016ec
    addi s2, zero, 0                    #  444 0x016f0
    addi s3, zero, 36                   #  445 0x016f4
us_tail_load:
    addi a0, s0, 0                      #  446 0x016f8
    addi a1, zero, 4                    #  447 0x016fc
    jal ra, load_le_bytes               #  448 0x01700
    sd a0, 0(s1)                        #  449 0x01704
    addi s0, s0, 4                      #  450 0x01708
    addi s1, s1, 8                      #  451 0x0170c
    addi s2, s2, 1                      #  452 0x01710
    bltu s2, s3, us_tail_load           #  453 0x01714
    addi s0, zero, 0                    #  454 0x01718
    addi s1, zero, 29                   #  455 0x0171c
    lui s2, 0x2                         #  456 0x01720
us_q6_grp:
    lui a0, 0x6d91b                     #  457 0x01724
    addi a0, a0, 1305                   #  458 0x01728
    jal ra, divmod_u32                  #  459 0x0172c
    addi t0, zero, 0                    #  460 0x01730
    addi t1, zero, 6                    #  461 0x01734
    addi t2, zero, 35                   #  462 0x01738
us_q6_inner:
    remu t3, a0, t2                     #  463 0x0173c
    divu a0, a0, t2                     #  464 0x01740
    sd t3, 16(s2)                       #  465 0x01744
    addi s2, s2, 32                     #  466 0x01748
    addi t0, t0, 1                      #  467 0x0174c
    bltu t0, t1, us_q6_inner            #  468 0x01750
    addi s0, s0, 1                      #  469 0x01754
    bltu s0, s1, us_q6_grp              #  470 0x01758
    lui a0, 0xa                         #  471 0x0175c
    addi a0, a0, 1915                   #  472 0x01760
    jal ra, divmod_u32                  #  473 0x01764
    addi t0, zero, 0                    #  474 0x01768
    addi t1, zero, 3                    #  475 0x0176c
    addi t2, zero, 35                   #  476 0x01770
us_q3_inner:
    remu t3, a0, t2                     #  477 0x01774
    divu a0, a0, t2                     #  478 0x01778
    sd t3, 16(s2)                       #  479 0x0177c
    addi s2, s2, 32                     #  480 0x01780
    addi t0, t0, 1                      #  481 0x01784
    bltu t0, t1, us_q3_inner            #  482 0x01788
    lui t0, 0x2                         #  483 0x0178c
    addi t0, t0, -1792                  #  484 0x01790
    addi t1, t0, 224                    #  485 0x01794
    ld t2, -8(t0)                       #  486 0x01798
    srli t2, t2, 20                     #  487 0x0179c
us_chk_top:
    ld t3, 0(t0)                        #  488 0x017a0
    or t2, t2, t3                       #  489 0x017a4
    addi t0, t0, 8                      #  490 0x017a8
    bltu t0, t1, us_chk_top             #  491 0x017ac
    bne t2, zero, us_invalid            #  492 0x017b0
    lui t0, 0x2                         #  493 0x017b4
    addi t0, t0, -1856                  #  494 0x017b8
    ld t1, 0(t0)                        #  495 0x017bc
    ld t2, 8(t0)                        #  496 0x017c0
    slli t2, t2, 32                     #  497 0x017c4
    or t1, t1, t2                       #  498 0x017c8
    ld t2, 16(t0)                       #  499 0x017cc
    ld t3, 24(t0)                       #  500 0x017d0
    slli t3, t3, 32                     #  501 0x017d4
    or t2, t2, t3                       #  502 0x017d8
    ld t3, 32(t0)                       #  503 0x017dc
    ld t4, 40(t0)                       #  504 0x017e0
    slli t4, t4, 32                     #  505 0x017e4
    or t3, t3, t4                       #  506 0x017e8
    ld t4, 48(t0)                       #  507 0x017ec
    ld t5, 56(t0)                       #  508 0x017f0
    slli t5, t5, 32                     #  509 0x017f4
    or t4, t4, t5                       #  510 0x017f8
    slli s5, t1, 40                     #  511 0x017fc
    srli s5, s5, 40                     #  512 0x01800
    lui t0, 0x1                         #  513 0x01804
    addi t0, t0, 160                    #  514 0x01808
    srli t5, t1, 24                     #  515 0x0180c
    slli t6, t2, 40                     #  516 0x01810
    or t5, t5, t6                       #  517 0x01814
    sd t5, 0(t0)                        #  518 0x01818
    srli t5, t2, 24                     #  519 0x0181c
    slli t6, t3, 40                     #  520 0x01820
    or t5, t5, t6                       #  521 0x01824
    sd t5, 8(t0)                        #  522 0x01828
    srli t5, t3, 24                     #  523 0x0182c
    andi t5, t5, 1                      #  524 0x01830
    sd t5, 16(t0)                       #  525 0x01834
    lui t0, 0x1                         #  526 0x01838
    addi t0, t0, 192                    #  527 0x0183c
    srli t5, t3, 25                     #  528 0x01840
    slli t5, t5, 41                     #  529 0x01844
    srli t5, t5, 41                     #  530 0x01848
    sd t5, 0(t0)                        #  531 0x0184c
    srli t5, t3, 48                     #  532 0x01850
    andi t6, t4, 127                    #  533 0x01854
    slli t6, t6, 16                     #  534 0x01858
    or t5, t5, t6                       #  535 0x0185c
    sd t5, 8(t0)                        #  536 0x01860
    srli t5, t4, 7                      #  537 0x01864
    slli t5, t5, 41                     #  538 0x01868
    srli t5, t5, 41                     #  539 0x0186c
    sd t5, 16(t0)                       #  540 0x01870
    srli t5, t4, 30                     #  541 0x01874
    sd t5, 24(t0)                       #  542 0x01878
    lui t0, 0x2                         #  543 0x0187c
    addi t0, t0, -2048                  #  544 0x01880
    lui t1, 0x2                         #  545 0x01884
    addi t1, t1, -1920                  #  546 0x01888
us_mid_zero:
    sd zero, 0(t0)                      #  547 0x0188c
    addi t0, t0, 8                      #  548 0x01890
    bltu t0, t1, us_mid_zero            #  549 0x01894
    lui t0, 0x1                         #  550 0x01898
    addi t0, t0, -1412                  #  551 0x0189c
    lui t1, 0x2                         #  552 0x018a0
    addi t1, t1, -2048                  #  553 0x018a4
    addi t2, zero, 0                    #  554 0x018a8
    addi t3, zero, 100                  #  555 0x018ac  PATCH: 100 middle bytes (was `addi t3, zero, 101`)
us_mid_copy:
    add t4, t0, t2                      #  556 0x018b0
    lbu t5, 0(t4)                       #  557 0x018b4
    add t4, t1, t2                      #  558 0x018b8
    sb t5, 0(t4)                        #  559 0x018bc
    addi t2, t2, 1                      #  560 0x018c0
    bltu t2, t3, us_mid_copy            #  561 0x018c4
    sb s5, 100(t1)                      #  562 0x018c8  PATCH: remMid to MIDBUF byte 100 (was `sb s5, 101(t1)`)
    srli t5, s5, 8                      #  563 0x018cc
    sb t5, 101(t1)                      #  564 0x018d0  PATCH: remMid (was `sb t5, 102(t1)`)
    srli t5, s5, 16                     #  565 0x018d4
    sb t5, 102(t1)                      #  566 0x018d8  PATCH: remMid (was `sb t5, 103(t1)`)
    addi s0, zero, 80                   #  567 0x018dc
    lui s1, 0x2                         #  568 0x018e0
    addi s2, zero, 0                    #  569 0x018e4
    addi s3, zero, 136                  #  570 0x018e8
    addi s4, zero, 0                    #  571 0x018ec
us_chain_loop:
    addi a0, s0, 0                      #  572 0x018f0
    addi a1, zero, 8                    #  573 0x018f4
    jal ra, load_le_bytes               #  574 0x018f8
    sd a0, 0(s1)                        #  575 0x018fc
    addi a0, s0, 8                      #  576 0x01900
    addi a1, zero, 7                    #  577 0x01904
    jal ra, load_le_bytes               #  578 0x01908
    addi s5, a0, 0                      #  579 0x0190c
    addi a0, s4, 0                      #  580 0x01910
    addi a1, zero, 3                    #  581 0x01914
    jal ra, bit_get                     #  582 0x01918
    slli a0, a0, 56                     #  583 0x0191c
    or s5, s5, a0                       #  584 0x01920
    sd s5, 8(s1)                        #  585 0x01924
    addi s0, s0, 15                     #  586 0x01928
    addi s1, s1, 32                     #  587 0x0192c
    addi s4, s4, 3                      #  588 0x01930
    addi s2, s2, 1                      #  589 0x01934
    bltu s2, s3, us_chain_loop          #  590 0x01938
    addi s2, zero, 0                    #  591 0x0193c
    addi s3, zero, 41                   #  592 0x01940
us_merkle_loop:
    addi t0, zero, 4                    #  593 0x01944
    addi s5, zero, 14                   #  594 0x01948  PATCH: carried layer-0 slot: P (was `addi s5, zero, 13`)
    beq s2, t0, us_m_carried            #  595 0x0194c
us_chk14:
    addi t0, zero, 14                   #  596 0x01950
    addi s5, zero, 15                   #  597 0x01954  PATCH: carried layer-1 slot: P (was `addi s5, zero, 13`)
    beq s2, t0, us_m_carried            #  598 0x01958
us_chk24:
    addi t0, zero, 24                   #  599 0x0195c
    addi s5, zero, 15                   #  600 0x01960  PATCH: carried layer-2 slot: P (was `addi s5, zero, 13`)
    beq s2, t0, us_m_carried            #  601 0x01964
us_chk33:
    addi t0, zero, 33                   #  602 0x01968
    addi s5, zero, 14                   #  603 0x0196c  PATCH: carried layer-3 slot: P (was `addi s5, zero, 11`)
    beq s2, t0, us_m_carried            #  604 0x01970
us_chk40:
    addi t0, zero, 40                   #  605 0x01974
    addi s5, zero, 16                   #  606 0x01978
    beq s2, t0, us_m_carried            #  607 0x0197c
    addi s5, zero, 0                    #  608 0x01980
us_m_uncarried:
    addi a0, s0, 0                      #  609 0x01984
    addi a1, zero, 8                    #  610 0x01988
    jal ra, load_le_bytes               #  611 0x0198c
    sd a0, 0(s1)                        #  612 0x01990
    addi a0, s0, 8                      #  613 0x01994
    addi a1, zero, 6                    #  614 0x01998
    jal ra, load_le_bytes               #  615 0x0199c
    addi s5, a0, 0                      #  616 0x019a0
    addi a0, s4, 0                      #  617 0x019a4
    addi a1, zero, 10                   #  618 0x019a8
    jal ra, bit_get                     #  619 0x019ac
    slli a0, a0, 48                     #  620 0x019b0
    or s5, s5, a0                       #  621 0x019b4
    sd s5, 8(s1)                        #  622 0x019b8
    addi s0, s0, 14                     #  623 0x019bc
    addi s4, s4, 10                     #  624 0x019c0
    jal zero, us_m_next                 #  625 0x019c4
us_m_carried:
    addi a0, s0, 0                      #  626 0x019c8
    addi a1, zero, 8                    #  627 0x019cc
    jal ra, load_le_bytes               #  628 0x019d0
    sd a0, 56(sp)                       #  629 0x019d4
    addi a0, s0, 8                      #  630 0x019d8
    addi a1, zero, 4                    #  631 0x019dc
    jal ra, load_le_bytes               #  632 0x019e0
    addi t6, a0, 0                      #  633 0x019e4
    sd t6, 24(s1)                       #  634 0x019e8
    addi a0, s4, 0                      #  635 0x019ec
    addi t0, zero, 26                   #  636 0x019f0
    sub a1, t0, s5                      #  637 0x019f4
    jal ra, bit_get                     #  638 0x019f8
    ld t1, 56(sp)                       #  639 0x019fc
    ld t2, 24(s1)                       #  640 0x01a00
    sd zero, 24(s1)                     #  641 0x01a04
    slli a0, a0, 32                     #  642 0x01a08
    or t2, t2, a0                       #  643 0x01a0c
    sll t3, t1, s5                      #  644 0x01a10
    sd t3, 0(s1)                        #  645 0x01a14
    addi t4, zero, 64                   #  646 0x01a18
    sub t4, t4, s5                      #  647 0x01a1c
    srl t5, t1, t4                      #  648 0x01a20
    sll t6, t2, s5                      #  649 0x01a24
    or t5, t5, t6                       #  650 0x01a28
    sd t5, 8(s1)                        #  651 0x01a2c
    addi s0, s0, 12                     #  652 0x01a30
    addi t0, zero, 26                   #  653 0x01a34
    sub t0, t0, s5                      #  654 0x01a38
    add s4, s4, t0                      #  655 0x01a3c
us_m_next:
    addi s1, s1, 32                     #  656 0x01a40
    addi s2, s2, 1                      #  657 0x01a44
    bltu s2, s3, us_merkle_loop         #  658 0x01a48
    addi a0, zero, 0                    #  659 0x01a4c
    jal zero, us_exit                   #  660 0x01a50
us_invalid:
    addi a0, zero, 1                    #  661 0x01a54
us_exit:
    ld ra, 0(sp)                        #  662 0x01a58
    ld s0, 8(sp)                        #  663 0x01a5c
    ld s1, 16(sp)                       #  664 0x01a60
    ld s2, 24(sp)                       #  665 0x01a64
    ld s3, 32(sp)                       #  666 0x01a68
    ld s4, 40(sp)                       #  667 0x01a6c
    ld s5, 48(sp)                       #  668 0x01a70
    addi sp, sp, 64                     #  669 0x01a74
    jalr zero, 0(ra)                    #  670 0x01a78
bgs_verify:
    addi sp, sp, -112                   #  671 0x01a7c
    sd ra, 0(sp)                        #  672 0x01a80
    sd s0, 8(sp)                        #  673 0x01a84
    sd s1, 16(sp)                       #  674 0x01a88
    sd s2, 24(sp)                       #  675 0x01a8c
    sd s3, 32(sp)                       #  676 0x01a90
    sd s4, 40(sp)                       #  677 0x01a94
    sd s5, 48(sp)                       #  678 0x01a98
    sd s6, 56(sp)                       #  679 0x01a9c
    sd s7, 64(sp)                       #  680 0x01aa0
    sd s8, 72(sp)                       #  681 0x01aa4
    sd s9, 80(sp)                       #  682 0x01aa8
    sd s10, 88(sp)                      #  683 0x01aac
    sd s11, 96(sp)                      #  684 0x01ab0
    lui t0, 0x1                         #  685 0x01ab4
    addi t0, t0, 256                    #  686 0x01ab8
    ld s4, 0(t0)                        #  687 0x01abc
    addi s1, zero, 0                    #  688 0x01ac0
    addi s2, zero, 0                    #  689 0x01ac4
    addi s3, zero, 0                    #  690 0x01ac8
    addi s0, zero, 11                   #  691 0x01acc
bv_round_loop:
    slli t0, s0, 3                      #  692 0x01ad0
    lui t1, 0x1                         #  693 0x01ad4
    addi t1, t1, 368                    #  694 0x01ad8
    add t1, t1, t0                      #  695 0x01adc
    ld s5, 0(t1)                        #  696 0x01ae0
    lui t1, 0x1                         #  697 0x01ae4
    addi t1, t1, 272                    #  698 0x01ae8
    add t1, t1, t0                      #  699 0x01aec
    ld s6, 0(t1)                        #  700 0x01af0
    addi s7, zero, 4                    #  701 0x01af4
    addi s8, zero, 1                    #  702 0x01af8
    addi t6, zero, 0                    #  703 0x01afc
    bne s0, zero, bv_chk5               #  704 0x01b00
    addi s8, zero, 0                    #  705 0x01b04
    addi s9, zero, 0                    #  706 0x01b08
    jal zero, bv_shape_done             #  707 0x01b0c
bv_chk5:
    addi t0, zero, 5                    #  708 0x01b10
    bne s0, t0, bv_chk11                #  709 0x01b14
    addi s8, zero, 2                    #  710 0x01b18
    addi s9, zero, 21                   #  711 0x01b1c
    addi t6, zero, 1                    #  712 0x01b20
    jal zero, bv_shape_done             #  713 0x01b24
bv_chk11:
    addi t0, zero, 11                   #  714 0x01b28
    bne s0, t0, bv_is_gl                #  715 0x01b2c
    addi s7, zero, 3                    #  716 0x01b30
    addi s8, zero, 3                    #  717 0x01b34
    addi s9, zero, 46                   #  718 0x01b38
    addi t6, zero, 1                    #  719 0x01b3c
    jal zero, bv_shape_done             #  720 0x01b40
bv_is_gl:
    slli s9, s0, 2                      #  721 0x01b44
    addi t0, zero, 5                    #  722 0x01b48
    bltu s0, t0, bv_shape_done          #  723 0x01b4c
    addi s9, s9, 1                      #  724 0x01b50
bv_shape_done:
    beq t6, zero, bv_no_guard           #  725 0x01b54
    addi t0, s9, -1                     #  726 0x01b58
    slli t0, t0, 5                      #  727 0x01b5c
    lui t1, 0x2                         #  728 0x01b60
    add t1, t1, t0                      #  729 0x01b64
    ld a0, 0(t1)                        #  730 0x01b68
    ld a1, 8(t1)                        #  731 0x01b6c
    ld a2, 16(t1)                       #  732 0x01b70
    lui t0, 0x1000                      #  733 0x01b74
    addi t0, t0, -656                   #  734 0x01b78
    slli t1, s8, 3                      #  735 0x01b7c
    add t0, t0, t1                      #  736 0x01b80
    add t0, t0, s7                      #  737 0x01b84
    lbu t2, 0(t0)                       #  738 0x01b88
    slli t0, s0, 6                      #  739 0x01b8c
    slli t1, s7, 3                      #  740 0x01b90
    add t0, t0, t1                      #  741 0x01b94
    lui t1, 0x1                         #  742 0x01b98
    addi t1, t1, 512                    #  743 0x01b9c
    add t0, t0, t1                      #  744 0x01ba0
    ld a7, 0(t0)                        #  745 0x01ba4
    sub a6, t2, a7                      #  746 0x01ba8
    slli a3, s0, 8                      #  747 0x01bac
    ori a3, a3, 4                       #  748 0x01bb0
    slli t0, s5, 12                     #  749 0x01bb4
    or a3, a3, t0                       #  750 0x01bb8
    slli t0, s6, 20                     #  751 0x01bbc
    or a3, a3, t0                       #  752 0x01bc0
    addi a4, s4, 0                      #  753 0x01bc4
    addi a5, zero, 24                   #  754 0x01bc8
    jal ra, run_chain_c                 #  755 0x01bcc
    addi a4, a2, 0                      #  756 0x01bd0
    addi a3, a1, 0                      #  757 0x01bd4
    addi a2, a0, 0                      #  758 0x01bd8
    jal zero, bv_do_leaf                #  759 0x01bdc
bv_no_guard:
    addi a2, zero, 0                    #  760 0x01be0
    addi a3, zero, 0                    #  761 0x01be4
    addi a4, zero, 0                    #  762 0x01be8
bv_do_leaf:
    slli a0, s0, 8                      #  763 0x01bec
    ori a0, a0, 8                       #  764 0x01bf0
    slli t0, s5, 12                     #  765 0x01bf4
    or a0, a0, t0                       #  766 0x01bf8
    slli t0, s6, 20                     #  767 0x01bfc
    or a0, a0, t0                       #  768 0x01c00
    addi a1, s4, 0                      #  769 0x01c04
    addi a5, s1, 0                      #  770 0x01c08
    addi a6, s2, 0                      #  771 0x01c0c
    addi a7, s3, 0                      #  772 0x01c10
    jal ra, hash_merge_c                #  773 0x01c14
    jal ra, hout_nodec                  #  774 0x01c18
    addi s1, a0, 0                      #  775 0x01c1c
    addi s2, a1, 0                      #  776 0x01c20
    addi s3, a2, 0                      #  777 0x01c24
    addi s10, zero, 0                   #  778 0x01c28
bv_climb_loop:
    addi s11, s7, -1                    #  779 0x01c2c
    sub s11, s11, s10                   #  780 0x01c30
    srl t0, s6, s10                     #  781 0x01c34
    lui t1, 0x1000                      #  782 0x01c38
    addi t1, t1, -656                   #  783 0x01c3c
    slli t2, s8, 3                      #  784 0x01c40
    add t1, t1, t2                      #  785 0x01c44
    add t1, t1, s11                     #  786 0x01c48
    lbu a7, 0(t1)                       #  787 0x01c4c
    slli a3, s0, 8                      #  788 0x01c50
    ori a3, a3, 12                      #  789 0x01c54
    slli t1, s5, 12                     #  790 0x01c58
    or a3, a3, t1                       #  791 0x01c5c
    slli t1, s11, 20                    #  792 0x01c60
    or a3, a3, t1                       #  793 0x01c64
    slli t1, t0, 23                     #  794 0x01c68
    or a3, a3, t1                       #  795 0x01c6c
    addi a0, s1, 0                      #  796 0x01c70
    addi a1, s2, 0                      #  797 0x01c74
    addi a2, s3, 0                      #  798 0x01c78
    addi a4, s4, 0                      #  799 0x01c7c
    addi a5, zero, 28                   #  800 0x01c80
    addi a6, zero, 0                    #  801 0x01c84
    jal ra, run_chain_c                 #  802 0x01c88
    addi s1, a0, 0                      #  803 0x01c8c
    addi s2, a1, 0                      #  804 0x01c90
    addi s3, a2, 0                      #  805 0x01c94
    add t0, s9, s11                     #  806 0x01c98
    slli t0, t0, 5                      #  807 0x01c9c
    lui t1, 0x2                         #  808 0x01ca0
    add t1, t1, t0                      #  809 0x01ca4
    ld a0, 0(t1)                        #  810 0x01ca8
    ld a1, 8(t1)                        #  811 0x01cac
    ld a2, 16(t1)                       #  812 0x01cb0
    lui t1, 0x1000                      #  813 0x01cb4
    addi t1, t1, -656                   #  814 0x01cb8
    slli t2, s8, 3                      #  815 0x01cbc
    add t1, t1, t2                      #  816 0x01cc0
    add t1, t1, s11                     #  817 0x01cc4
    lbu t2, 0(t1)                       #  818 0x01cc8
    slli t0, s0, 6                      #  819 0x01ccc
    slli t1, s11, 3                     #  820 0x01cd0
    add t0, t0, t1                      #  821 0x01cd4
    lui t1, 0x1                         #  822 0x01cd8
    addi t1, t1, 512                    #  823 0x01cdc
    add t0, t0, t1                      #  824 0x01ce0
    ld a7, 0(t0)                        #  825 0x01ce4
    sub a6, t2, a7                      #  826 0x01ce8
    srl t0, s6, s10                     #  827 0x01cec
    xori t0, t0, 1                      #  828 0x01cf0
    slli a3, s0, 8                      #  829 0x01cf4
    ori a3, a3, 12                      #  830 0x01cf8
    slli t1, s5, 12                     #  831 0x01cfc
    or a3, a3, t1                       #  832 0x01d00
    slli t1, s11, 20                    #  833 0x01d04
    or a3, a3, t1                       #  834 0x01d08
    slli t1, t0, 23                     #  835 0x01d0c
    or a3, a3, t1                       #  836 0x01d10
    addi a4, s4, 0                      #  837 0x01d14
    addi a5, zero, 28                   #  838 0x01d18
    jal ra, run_chain_c                 #  839 0x01d1c
    srl t0, s6, s10                     #  840 0x01d20
    andi t1, t0, 1                      #  841 0x01d24
    bne t1, zero, bv_sib_left           #  842 0x01d28
    addi a5, a0, 0                      #  843 0x01d2c
    addi a6, a1, 0                      #  844 0x01d30
    addi a7, a2, 0                      #  845 0x01d34
    addi a2, s1, 0                      #  846 0x01d38
    addi a3, s2, 0                      #  847 0x01d3c
    addi a4, s3, 0                      #  848 0x01d40
    jal zero, bv_do_merge               #  849 0x01d44
bv_sib_left:
    addi a4, a2, 0                      #  850 0x01d48
    addi a3, a1, 0                      #  851 0x01d4c
    addi a2, a0, 0                      #  852 0x01d50
    addi a5, s1, 0                      #  853 0x01d54
    addi a6, s2, 0                      #  854 0x01d58
    addi a7, s3, 0                      #  855 0x01d5c
bv_do_merge:
    srli t0, t0, 1                      #  856 0x01d60
    slli a0, s0, 8                      #  857 0x01d64
    ori a0, a0, 16                      #  858 0x01d68
    slli t1, s5, 12                     #  859 0x01d6c
    or a0, a0, t1                       #  860 0x01d70
    slli t1, s11, 20                    #  861 0x01d74
    or a0, a0, t1                       #  862 0x01d78
    slli t1, t0, 23                     #  863 0x01d7c
    or a0, a0, t1                       #  864 0x01d80
    addi a1, s4, 0                      #  865 0x01d84
    jal ra, hash_merge_c                #  866 0x01d88
    jal ra, hout_nodec                  #  867 0x01d8c
    addi s1, a0, 0                      #  868 0x01d90
    addi s2, a1, 0                      #  869 0x01d94
    addi s3, a2, 0                      #  870 0x01d98
    addi s10, s10, 1                    #  871 0x01d9c
    bltu s10, s7, bv_climb_loop         #  872 0x01da0
    addi s0, s0, -1                     #  873 0x01da4
    bge s0, zero, bv_round_loop         #  874 0x01da8
    lui t0, 0x1                         #  875 0x01dac
    addi t0, t0, 264                    #  876 0x01db0
    ld s5, 0(t0)                        #  877 0x01db4
    lui t1, 0x3                         #  878 0x01db8
    addi t1, t1, 224                    #  879 0x01dbc
    ld t2, 0(t1)                        #  880 0x01dc0
    ld t3, 8(t1)                        #  881 0x01dc4
    ld t4, 16(t1)                       #  882 0x01dc8
    andi t5, s5, 1                      #  883 0x01dcc
    bne t5, zero, bv_top5_swap          #  884 0x01dd0
    addi a2, s1, 0                      #  885 0x01dd4
    addi a3, s2, 0                      #  886 0x01dd8
    addi a4, s3, 0                      #  887 0x01ddc
    addi a5, t2, 0                      #  888 0x01de0
    addi a6, t3, 0                      #  889 0x01de4
    addi a7, t4, 0                      #  890 0x01de8
    jal zero, bv_top5_hash              #  891 0x01dec
bv_top5_swap:
    addi a2, t2, 0                      #  892 0x01df0
    addi a3, t3, 0                      #  893 0x01df4
    addi a4, t4, 0                      #  894 0x01df8
    addi a5, s1, 0                      #  895 0x01dfc
    addi a6, s2, 0                      #  896 0x01e00
    addi a7, s3, 0                      #  897 0x01e04
bv_top5_hash:
    srli s5, s5, 1                      #  898 0x01e08
    slli a0, s5, 12                     #  899 0x01e0c
    ori a0, a0, 1300                    #  900 0x01e10
    addi a1, s4, 0                      #  901 0x01e14
    jal ra, hash_merge_c                #  902 0x01e18
    jal ra, hout_nodem                  #  903 0x01e1c
    addi s1, a0, 0                      #  904 0x01e20
    addi s2, a1, 0                      #  905 0x01e24
    addi s3, a2, 0                      #  906 0x01e28
    addi s0, zero, 0                    #  907 0x01e2c
    addi s6, zero, 4                    #  908 0x01e30
bv_top_loop:
    addi t0, s0, 136                    #  909 0x01e34
    slli t0, t0, 5                      #  910 0x01e38
    lui t1, 0x2                         #  911 0x01e3c
    add t1, t1, t0                      #  912 0x01e40
    ld t2, 0(t1)                        #  913 0x01e44
    ld t3, 8(t1)                        #  914 0x01e48
    ld t4, 16(t1)                       #  915 0x01e4c
    andi t5, s5, 1                      #  916 0x01e50
    bne t5, zero, bv_top_swap           #  917 0x01e54
    addi a2, s1, 0                      #  918 0x01e58
    addi a3, s2, 0                      #  919 0x01e5c
    addi a4, s3, 0                      #  920 0x01e60
    addi a5, t2, 0                      #  921 0x01e64
    addi a6, t3, 0                      #  922 0x01e68
    addi a7, t4, 0                      #  923 0x01e6c
    jal zero, bv_top_hash               #  924 0x01e70
bv_top_swap:
    addi a2, t2, 0                      #  925 0x01e74
    addi a3, t3, 0                      #  926 0x01e78
    addi a4, t4, 0                      #  927 0x01e7c
    addi a5, s1, 0                      #  928 0x01e80
    addi a6, s2, 0                      #  929 0x01e84
    addi a7, s3, 0                      #  930 0x01e88
bv_top_hash:
    srli s5, s5, 1                      #  931 0x01e8c
    addi t0, zero, 3                    #  932 0x01e90
    sub t0, t0, s0                      #  933 0x01e94
    slli a0, t0, 8                      #  934 0x01e98
    ori a0, a0, 20                      #  935 0x01e9c
    slli t1, s5, 12                     #  936 0x01ea0
    or a0, a0, t1                       #  937 0x01ea4
    addi a1, s4, 0                      #  938 0x01ea8
    jal ra, hash_merge_m                #  939 0x01eac
    addi t0, zero, 3                    #  940 0x01eb0
    beq s0, t0, bv_top_done             #  941 0x01eb4
    jal ra, hout_nodem                  #  942 0x01eb8
    addi s1, a0, 0                      #  943 0x01ebc
    addi s2, a1, 0                      #  944 0x01ec0
    addi s3, a2, 0                      #  945 0x01ec4
    addi s0, s0, 1                      #  946 0x01ec8
    bltu s0, s6, bv_top_loop            #  947 0x01ecc
bv_top_done:
    lui t0, 0x1                         #  948 0x01ed0
    addi t0, t0, 64                     #  949 0x01ed4
    lui t1, 0x1                         #  950 0x01ed8
    addi t1, t1, 128                    #  951 0x01edc
    ld t2, 0(t0)                        #  952 0x01ee0
    sd t2, 0(t1)                        #  953 0x01ee4
    ld t2, 8(t0)                        #  954 0x01ee8
    sd t2, 8(t1)                        #  955 0x01eec
    ld t2, 16(t0)                       #  956 0x01ef0
    sd t2, 16(t1)                       #  957 0x01ef4
    ld t2, 24(t0)                       #  958 0x01ef8
    sd t2, 24(t1)                       #  959 0x01efc
    ld ra, 0(sp)                        #  960 0x01f00
    ld s0, 8(sp)                        #  961 0x01f04
    ld s1, 16(sp)                       #  962 0x01f08
    ld s2, 24(sp)                       #  963 0x01f0c
    ld s3, 32(sp)                       #  964 0x01f10
    ld s4, 40(sp)                       #  965 0x01f14
    ld s5, 48(sp)                       #  966 0x01f18
    ld s6, 56(sp)                       #  967 0x01f1c
    ld s7, 64(sp)                       #  968 0x01f20
    ld s8, 72(sp)                       #  969 0x01f24
    ld s9, 80(sp)                       #  970 0x01f28
    ld s10, 88(sp)                      #  971 0x01f2c
    ld s11, 96(sp)                      #  972 0x01f30
    addi sp, sp, 112                    #  973 0x01f34
    jalr zero, 0(ra)                    #  974 0x01f38
ht_verify:
    addi sp, sp, -112                   #  975 0x01f3c
    sd ra, 0(sp)                        #  976 0x01f40
    sd s0, 8(sp)                        #  977 0x01f44
    sd s1, 16(sp)                       #  978 0x01f48
    sd s2, 24(sp)                       #  979 0x01f4c
    sd s3, 32(sp)                       #  980 0x01f50
    sd s4, 40(sp)                       #  981 0x01f54
    sd s5, 48(sp)                       #  982 0x01f58
    sd s6, 56(sp)                       #  983 0x01f5c
    sd s7, 64(sp)                       #  984 0x01f60
    sd s8, 72(sp)                       #  985 0x01f64
    sd s9, 80(sp)                       #  986 0x01f68
    sd s10, 88(sp)                      #  987 0x01f6c
    addi s0, zero, 0                    #  988 0x01f70
hv_layer_loop:
    lui s1, 0x1000                      #  989 0x01f74
    addi s1, s1, -1200                  #  990 0x01f78
    slli t0, s0, 7                      #  991 0x01f7c
    add s1, s1, t0                      #  992 0x01f80
    ld t0, 96(s1)                       #  993 0x01f84
    ld t1, 0(s1)                        #  994 0x01f88
    lui t2, 0x1                         #  995 0x01f8c
    addi t2, t2, 256                    #  996 0x01f90
    ld t3, 0(t2)                        #  997 0x01f94
    srl t4, t3, t0                      #  998 0x01f98
    addi t5, zero, 1                    #  999 0x01f9c
    sll t5, t5, t1                      # 1000 0x01fa0
    addi t5, t5, -1                     # 1001 0x01fa4
    and s2, t4, t5                      # 1002 0x01fa8
    add t0, t0, t1                      # 1003 0x01fac
    srl s3, t3, t0                      # 1004 0x01fb0
    lui t0, 0x1                         # 1005 0x01fb4
    addi t0, t0, 192                    # 1006 0x01fb8
    slli t1, s0, 3                      # 1007 0x01fbc
    add t0, t0, t1                      # 1008 0x01fc0
    ld t2, 0(t0)                        # 1009 0x01fc4
    slli t3, s0, 8                      # 1010 0x01fc8
    ori t3, t3, 36                      # 1011 0x01fcc
    slli t4, s2, 12                     # 1012 0x01fd0
    or t3, t3, t4                       # 1013 0x01fd4
    slli t4, t2, 24                     # 1014 0x01fd8
    or t3, t3, t4                       # 1015 0x01fdc
    lui t0, 0x1                         # 1016 0x01fe0
    sd t3, 0(t0)                        # 1017 0x01fe4
    sd s3, 8(t0)                        # 1018 0x01fe8
    lui t1, 0x1                         # 1019 0x01fec
    addi t1, t1, 128                    # 1020 0x01ff0
    ld t2, 0(t1)                        # 1021 0x01ff4
    sd t2, 16(t0)                       # 1022 0x01ff8
    ld t2, 8(t1)                        # 1023 0x01ffc
    sd t2, 24(t0)                       # 1024 0x02000
    ld t2, 16(t1)                       # 1025 0x02004
    sd t2, 32(t0)                       # 1026 0x02008
    ld t2, 24(t1)                       # 1027 0x0200c
    sd t2, 40(t0)                       # 1028 0x02010
    sd zero, 48(t0)                     # 1029 0x02014
    sd zero, 56(t0)                     # 1030 0x02018
    addi t0, zero, 0                    # 1031 0x0201c
    lui a0, 0x1                         # 1032 0x02020
    addi a1, zero, 64                   # 1033 0x02024
    lui a2, 0x1                         # 1034 0x02028
    addi a2, a2, 64                     # 1035 0x0202c
    ecall                               # 1036 0x02030
    addi a0, s0, 0                      # 1037 0x02034
    addi a1, zero, 0                    # 1038 0x02038
    addi a2, zero, 0                    # 1039 0x0203c
    jal ra, wots_eval_digest            # 1040 0x02040
    beq a0, zero, hv_fail               # 1041 0x02044
    addi s4, a1, 0                      # 1042 0x02048
    lui t0, 0x1                         # 1043 0x0204c
    addi t0, t0, 1536                   # 1044 0x02050
    lui t1, 0x1                         # 1045 0x02054
    addi t1, t1, 1920                   # 1046 0x02058
hv_wbuf_zero:
    sd zero, 0(t0)                      # 1047 0x0205c
    addi t0, t0, 8                      # 1048 0x02060
    bltu t0, t1, hv_wbuf_zero           # 1049 0x02064
    slli t0, s0, 8                      # 1050 0x02068
    ori t0, t0, 28                      # 1051 0x0206c
    slli t1, s2, 12                     # 1052 0x02070
    or t0, t0, t1                       # 1053 0x02074
    slli t1, s3, 24                     # 1054 0x02078
    or t0, t0, t1                       # 1055 0x0207c
    lui t1, 0x1                         # 1056 0x02080
    addi t1, t1, 1536                   # 1057 0x02084
    sd t0, 0(t1)                        # 1058 0x02088
    ld s6, 16(s1)                       # 1059 0x0208c
    ld s7, 24(s1)                       # 1060 0x02090
    ld s9, 112(s1)                      # 1061 0x02094
    ld s10, 120(s1)                     # 1062 0x02098
    addi s8, zero, 0                    # 1063 0x0209c
    addi s5, zero, 0                    # 1064 0x020a0
hv_wots_loop:
    add t0, s9, s5                      # 1065 0x020a4
    slli t0, t0, 5                      # 1066 0x020a8
    lui t1, 0x2                         # 1067 0x020ac
    add t1, t1, t0                      # 1068 0x020b0
    ld a0, 0(t1)                        # 1069 0x020b4
    ld a1, 8(t1)                        # 1070 0x020b8
    ld a2, 16(t1)                       # 1071 0x020bc
    slli t0, s5, 3                      # 1072 0x020c0
    lui t1, 0x1                         # 1073 0x020c4
    addi t1, t1, 1280                   # 1074 0x020c8
    add t1, t1, t0                      # 1075 0x020cc
    ld a6, 0(t1)                        # 1076 0x020d0
    addi t2, s7, -1                     # 1077 0x020d4
    sub a7, t2, a6                      # 1078 0x020d8
    slli a3, s0, 8                      # 1079 0x020dc
    ori a3, a3, 24                      # 1080 0x020e0
    slli t0, s2, 12                     # 1081 0x020e4
    or a3, a3, t0                       # 1082 0x020e8
    slli t0, s5, 24                     # 1083 0x020ec
    or a3, a3, t0                       # 1084 0x020f0
    addi a4, s3, 0                      # 1085 0x020f4
    addi a5, zero, 32                   # 1086 0x020f8
    jal ra, run_chain_c                 # 1087 0x020fc
    slli t0, s5, 4                      # 1088 0x02100
    lui t1, 0x1                         # 1089 0x02104
    addi t1, t1, 1544                   # 1090 0x02108
    add t1, t1, t0                      # 1091 0x0210c
    sd a0, 0(t1)                        # 1092 0x02110
    andi t2, a2, 31                     # 1093 0x02114
    slli t2, t2, 59                     # 1094 0x02118
    or t2, a1, t2                       # 1095 0x0211c
    sd t2, 8(t1)                        # 1096 0x02120
    srli t2, a2, 5                      # 1097 0x02124
    sll t2, t2, s5                      # 1098 0x02128
    or s8, s8, t2                       # 1099 0x0212c
    addi s5, s5, 1                      # 1100 0x02130
    bltu s5, s6, hv_wots_loop           # 1101 0x02134
    lui t0, 0x1                         # 1102 0x02138
    addi t0, t0, 1536                   # 1103 0x0213c
    sd s8, 376(t0)                      # 1104 0x02140
    addi t0, zero, 0                    # 1105 0x02144
    lui a0, 0x1                         # 1106 0x02148
    addi a0, a0, 1536                   # 1107 0x0214c
    addi a1, zero, 384                  # 1108 0x02150
    lui a2, 0x1                         # 1109 0x02154
    addi a2, a2, 64                     # 1110 0x02158
    ecall                               # 1111 0x0215c
    jal ra, hout_nodem                  # 1112 0x02160
    addi s7, a0, 0                      # 1113 0x02164
    addi s8, a1, 0                      # 1114 0x02168
    addi s9, a2, 0                      # 1115 0x0216c
    ld s6, 0(s1)                        # 1116 0x02170
    addi s5, zero, 0                    # 1117 0x02174
hv_xmss_loop:
    add t0, s10, s5                     # 1118 0x02178
    slli t0, t0, 5                      # 1119 0x0217c
    lui t1, 0x2                         # 1120 0x02180
    add t1, t1, t0                      # 1121 0x02184
    ld t2, 0(t1)                        # 1122 0x02188
    ld t3, 8(t1)                        # 1123 0x0218c
    ld t4, 16(t1)                       # 1124 0x02190
    bne s5, zero, hv_no_splice          # 1125 0x02194
    or t2, t2, s4                       # 1126 0x02198
hv_no_splice:
    srl t5, s2, s5                      # 1127 0x0219c
    andi t6, t5, 1                      # 1128 0x021a0
    bne t6, zero, hv_xmss_swap          # 1129 0x021a4
    addi a2, s7, 0                      # 1130 0x021a8
    addi a3, s8, 0                      # 1131 0x021ac
    addi a4, s9, 0                      # 1132 0x021b0
    addi a5, t2, 0                      # 1133 0x021b4
    addi a6, t3, 0                      # 1134 0x021b8
    addi a7, t4, 0                      # 1135 0x021bc
    jal zero, hv_xmss_hash              # 1136 0x021c0
hv_xmss_swap:
    addi a2, t2, 0                      # 1137 0x021c4
    addi a3, t3, 0                      # 1138 0x021c8
    addi a4, t4, 0                      # 1139 0x021cc
    addi a5, s7, 0                      # 1140 0x021d0
    addi a6, s8, 0                      # 1141 0x021d4
    addi a7, s9, 0                      # 1142 0x021d8
hv_xmss_hash:
    addi t0, s5, 1                      # 1143 0x021dc
    srli t1, t5, 1                      # 1144 0x021e0
    slli a0, s0, 8                      # 1145 0x021e4
    ori a0, a0, 32                      # 1146 0x021e8
    slli t2, t0, 12                     # 1147 0x021ec
    or a0, a0, t2                       # 1148 0x021f0
    slli t2, t1, 16                     # 1149 0x021f4
    or a0, a0, t2                       # 1150 0x021f8
    addi a1, s3, 0                      # 1151 0x021fc
    jal ra, hash_merge_m                # 1152 0x02200
    addi s5, s5, 1                      # 1153 0x02204
    beq s5, s6, hv_xmss_done            # 1154 0x02208
    jal ra, hout_nodem                  # 1155 0x0220c
    addi s7, a0, 0                      # 1156 0x02210
    addi s8, a1, 0                      # 1157 0x02214
    addi s9, a2, 0                      # 1158 0x02218
    jal zero, hv_xmss_loop              # 1159 0x0221c
hv_xmss_done:
    addi t0, zero, 3                    # 1160 0x02220
    beq s0, t0, hv_check_pk             # 1161 0x02224
    lui t0, 0x1                         # 1162 0x02228
    addi t0, t0, 64                     # 1163 0x0222c
    lui t1, 0x1                         # 1164 0x02230
    addi t1, t1, 128                    # 1165 0x02234
    ld t2, 0(t0)                        # 1166 0x02238
    sd t2, 0(t1)                        # 1167 0x0223c
    ld t2, 8(t0)                        # 1168 0x02240
    sd t2, 8(t1)                        # 1169 0x02244
    ld t2, 16(t0)                       # 1170 0x02248
    sd t2, 16(t1)                       # 1171 0x0224c
    ld t2, 24(t0)                       # 1172 0x02250
    sd t2, 24(t1)                       # 1173 0x02254
    addi s0, s0, 1                      # 1174 0x02258
    jal zero, hv_layer_loop             # 1175 0x0225c
hv_check_pk:
    jal ra, hout_nodem                  # 1176 0x02260
    slli t0, a2, 58                     # 1177 0x02264
    or a1, a1, t0                       # 1178 0x02268
    ld t1, 32(zero)                     # 1179 0x0226c
    ld t2, 40(zero)                     # 1180 0x02270
    bne a0, t1, hv_fail                 # 1181 0x02274
    bne a1, t2, hv_fail                 # 1182 0x02278
    addi a0, zero, 0                    # 1183 0x0227c
    jal zero, hv_exit                   # 1184 0x02280
hv_fail:
    addi a0, zero, 1                    # 1185 0x02284
hv_exit:
    ld ra, 0(sp)                        # 1186 0x02288
    ld s0, 8(sp)                        # 1187 0x0228c
    ld s1, 16(sp)                       # 1188 0x02290
    ld s2, 24(sp)                       # 1189 0x02294
    ld s3, 32(sp)                       # 1190 0x02298
    ld s4, 40(sp)                       # 1191 0x0229c
    ld s5, 48(sp)                       # 1192 0x022a0
    ld s6, 56(sp)                       # 1193 0x022a4
    ld s7, 64(sp)                       # 1194 0x022a8
    ld s8, 72(sp)                       # 1195 0x022ac
    ld s9, 80(sp)                       # 1196 0x022b0
    ld s10, 88(sp)                      # 1197 0x022b4
    addi sp, sp, 112                    # 1198 0x022b8
    jalr zero, 0(ra)                    # 1199 0x022bc
gc_hook:
    lui t0, 0x1                         # 1200 0x022c0
    ld t1, 96(t0)                       # 1201 0x022c4
    srli t2, t1, 48                     # 1202 0x022c8
    slli t1, t1, 16                     # 1203 0x022cc
    srli t1, t1, 16                     # 1204 0x022d0
    sd t1, 96(t0)                       # 1205 0x022d4
    lui t3, 0x3                         # 1206 0x022d8
    ld t1, 1536(t3)                     # 1207 0x022dc
    or t1, t1, t2                       # 1208 0x022e0
    sd t1, 1536(t3)                     # 1209 0x022e4
    jal zero, check_hmsg                # 1210 0x022e8
