# verify: the 2,852-byte dense image's verifyCode: N's src/f5_verify.s with the dense patch (mk_src.py, from params.py);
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
    slli a1, a1, 2                      #   44 0x010b0
    srli a1, a1, 2                      #   45 0x010b4
    ld t1, 16(t0)                       #   46 0x010b8
    ld t2, 24(t0)                       #   47 0x010bc
    addi a2, zero, 5                    #   48 0x010c0
    remu t1, t1, a2                     #   49 0x010c4
    remu t2, t2, a2                     #   50 0x010c8
    add t1, t1, t2                      #   51 0x010cc
    remu a2, t1, a2                     #   52 0x010d0
    jalr zero, 0(ra)                    #   53 0x010d4
hout_nodem:
    lui t0, 0x1                         #   54 0x010d8
    addi t0, t0, 64                     #   55 0x010dc
    ld a0, 0(t0)                        #   56 0x010e0
    ld a1, 8(t0)                        #   57 0x010e4
    slli a1, a1, 3                      #   58 0x010e8
    srli a1, a1, 3                      #   59 0x010ec
    ld t1, 16(t0)                       #   60 0x010f0
    ld t2, 24(t0)                       #   61 0x010f4
    addi a2, zero, 5                    #   62 0x010f8
    remu t1, t1, a2                     #   63 0x010fc
    remu t2, t2, a2                     #   64 0x01100
    add t1, t1, t2                      #   65 0x01104
    remu a2, t1, a2                     #   66 0x01108
    jalr zero, 0(ra)                    #   67 0x0110c
hash_merge_c:
    lui t1, 0x1                         #   68 0x01110
    sd a0, 0(t1)                        #   69 0x01114
    sd a1, 8(t1)                        #   70 0x01118
    sd a2, 16(t1)                       #   71 0x0111c
    sd a3, 24(t1)                       #   72 0x01120
    sd a5, 32(t1)                       #   73 0x01124
    sd a6, 40(t1)                       #   74 0x01128
    sd a4, 48(t1)                       #   75 0x0112c
    sd a7, 56(t1)                       #   76 0x01130
    addi t0, zero, 0                    #   77 0x01134
    addi a0, t1, 0                      #   78 0x01138
    addi a1, zero, 64                   #   79 0x0113c
    lui a2, 0x1                         #   80 0x01140
    addi a2, a2, 64                     #   81 0x01144
    ecall                               #   82 0x01148
    jalr zero, 0(ra)                    #   83 0x0114c
hash_merge_m:
    lui t1, 0x1                         #   84 0x01150
    slli t2, a4, 61                     #   85 0x01154
    or t2, a3, t2                       #   86 0x01158
    slli t3, a7, 61                     #   87 0x0115c
    or t3, a6, t3                       #   88 0x01160
    sd a0, 0(t1)                        #   89 0x01164
    sd a1, 8(t1)                        #   90 0x01168
    sd a2, 16(t1)                       #   91 0x0116c
    sd t2, 24(t1)                       #   92 0x01170
    sd a5, 32(t1)                       #   93 0x01174
    sd t3, 40(t1)                       #   94 0x01178
    sd zero, 48(t1)                     #   95 0x0117c
    sd zero, 56(t1)                     #   96 0x01180
    addi t0, zero, 0                    #   97 0x01184
    addi a0, t1, 0                      #   98 0x01188
    addi a1, zero, 64                   #   99 0x0118c
    lui a2, 0x1                         #  100 0x01190
    addi a2, a2, 64                     #  101 0x01194
    ecall                               #  102 0x01198
    jalr zero, 0(ra)                    #  103 0x0119c
run_chain_c:
    beq a7, zero, run_chain_c_done      #  104 0x011a0
    addi t3, a0, 0                      #  105 0x011a4
    addi t4, a1, 0                      #  106 0x011a8
    addi t5, a2, 0                      #  107 0x011ac
    lui t6, 0x1                         #  108 0x011b0
    sd a4, 8(t6)                        #  109 0x011b4
    sd zero, 32(t6)                     #  110 0x011b8
    sd zero, 40(t6)                     #  111 0x011bc
    sd zero, 56(t6)                     #  112 0x011c0
run_chain_c_loop:
    sll t1, a6, a5                      #  113 0x011c4
    or t1, t1, a3                       #  114 0x011c8
    sd t1, 0(t6)                        #  115 0x011cc
    sd t3, 16(t6)                       #  116 0x011d0
    sd t4, 24(t6)                       #  117 0x011d4
    sd t5, 48(t6)                       #  118 0x011d8
    addi t0, zero, 0                    #  119 0x011dc
    addi a0, t6, 0                      #  120 0x011e0
    addi a1, zero, 64                   #  121 0x011e4
    lui a2, 0x1                         #  122 0x011e8
    addi a2, a2, 64                     #  123 0x011ec
    ecall                               #  124 0x011f0
    ld t3, 0(a2)                        #  125 0x011f4
    ld t4, 8(a2)                        #  126 0x011f8
    slli t4, t4, 2                      #  127 0x011fc
    srli t4, t4, 2                      #  128 0x01200
    ld t1, 16(a2)                       #  129 0x01204
    ld t2, 24(a2)                       #  130 0x01208
    addi t5, zero, 5                    #  131 0x0120c
    remu t1, t1, t5                     #  132 0x01210
    remu t2, t2, t5                     #  133 0x01214
    add t1, t1, t2                      #  134 0x01218
    remu t5, t1, t5                     #  135 0x0121c
    addi a6, a6, 1                      #  136 0x01220
    addi a7, a7, -1                     #  137 0x01224
    bne a7, zero, run_chain_c_loop      #  138 0x01228
    addi a0, t3, 0                      #  139 0x0122c
    addi a1, t4, 0                      #  140 0x01230
    addi a2, t5, 0                      #  141 0x01234
run_chain_c_done:
    jalr zero, 0(ra)                    #  142 0x01238
unrank_shape:
    lui t0, 0x1000                      #  143 0x0123c
    addi t0, t0, -304                   #  144 0x01240
    slli t1, a0, 3                      #  145 0x01244
    add t0, t0, t1                      #  146 0x01248
    lbu a3, 5(t0)                       #  147 0x0124c
    lbu a4, 6(t0)                       #  148 0x01250
    lbu t1, 7(t0)                       #  149 0x01254
    slli t1, t1, 4                      #  150 0x01258
    lui a5, 0x1000                      #  151 0x0125c
    addi a5, a5, -272                   #  152 0x01260
    add a5, a5, t1                      #  153 0x01264
    addi a6, zero, 0                    #  154 0x01268
unrank_k_loop:
    add t1, t0, a6                      #  155 0x0126c
    lbu t2, 0(t1)                       #  156 0x01270
    bltu t2, a4, unrank_hi_ok           #  157 0x01274
    addi t2, a4, 0                      #  158 0x01278
unrank_hi_ok:
    addi t3, zero, 0                    #  159 0x0127c
    beq t2, zero, unrank_pick_done      #  160 0x01280
unrank_d_loop:
    sub t4, a4, t3                      #  161 0x01284
    add t4, a5, t4                      #  162 0x01288
    lbu t5, 0(t4)                       #  163 0x0128c
    bltu a1, t5, unrank_pick_done       #  164 0x01290
    sub a1, a1, t5                      #  165 0x01294
    addi t3, t3, 1                      #  166 0x01298
    bltu t3, t2, unrank_d_loop          #  167 0x0129c
unrank_pick_done:
    slli t4, a6, 3                      #  168 0x012a0
    add t4, a2, t4                      #  169 0x012a4
    sd t3, 0(t4)                        #  170 0x012a8
    sub a4, a4, t3                      #  171 0x012ac
    addi a5, a5, 16                     #  172 0x012b0
    addi a6, a6, 1                      #  173 0x012b4
    bltu a6, a3, unrank_k_loop          #  174 0x012b8
    jalr zero, 0(ra)                    #  175 0x012bc
check_hmsg:
    lui t0, 0x1                         #  176 0x012c0
    addi t0, t0, 96                     #  177 0x012c4
    lui t1, 0x1000                      #  178 0x012c8
    addi t1, t1, -336                   #  179 0x012cc
    ld t2, 0(t0)                        #  180 0x012d0
    srli t2, t2, 37                     #  181 0x012d4
    addi t3, zero, 1919                 #  182 0x012d8
    bgeu t2, t3, check_hmsg_fail        #  183 0x012dc
    ld t2, 16(t0)                       #  184 0x012e0
    ld t3, 0(t1)                        #  185 0x012e4
    bgeu t2, t3, check_hmsg_fail        #  186 0x012e8
    ld t2, 24(t0)                       #  187 0x012ec
    ld t3, 16(t1)                       #  188 0x012f0
    bgeu t2, t3, check_hmsg_fail        #  189 0x012f4
    addi a0, zero, 1                    #  190 0x012f8
    jalr zero, 0(ra)                    #  191 0x012fc
check_hmsg_fail:
    addi a0, zero, 0                    #  192 0x01300
    jalr zero, 0(ra)                    #  193 0x01304
decode_hmsg:
    addi sp, sp, -64                    #  194 0x01308
    sd ra, 0(sp)                        #  195 0x0130c
    sd s0, 8(sp)                        #  196 0x01310
    sd s1, 16(sp)                       #  197 0x01314
    sd s2, 24(sp)                       #  198 0x01318
    sd s3, 32(sp)                       #  199 0x0131c
    sd s4, 40(sp)                       #  200 0x01320
    lui t0, 0x1                         #  201 0x01324
    addi t0, t0, 96                     #  202 0x01328
    ld t1, 0(t0)                        #  203 0x0132c
    slli t1, t1, 27                     #  204 0x01330
    srli t1, t1, 27                     #  205 0x01334
    lui t2, 0x1                         #  206 0x01338
    addi t2, t2, 256                    #  207 0x0133c
    sd t1, 0(t2)                        #  208 0x01340
    ld t1, 8(t0)                        #  209 0x01344
    srli t3, t1, 47                     #  210 0x01348
    andi t3, t3, 63                     #  211 0x0134c
    sd t3, 8(t2)                        #  212 0x01350
    lui t4, 0x1                         #  213 0x01354
    addi t4, t4, 272                    #  214 0x01358
    lui t5, 0x1                         #  215 0x0135c
    addi t5, t5, 368                    #  216 0x01360
    sd t3, 0(t5)                        #  217 0x01364
    addi t6, zero, 0                    #  218 0x01368
    addi a0, zero, 11                   #  219 0x0136c
dec_edges_loop:
    andi a1, t1, 15                     #  220 0x01370
    slli a2, t6, 3                      #  221 0x01374
    add a3, t4, a2                      #  222 0x01378
    sd a1, 0(a3)                        #  223 0x0137c
    andi t3, t3, 15                     #  224 0x01380
    slli t3, t3, 4                      #  225 0x01384
    or t3, t3, a1                       #  226 0x01388
    add a3, t5, a2                      #  227 0x0138c
    sd t3, 8(a3)                        #  228 0x01390
    srli t1, t1, 4                      #  229 0x01394
    addi t6, t6, 1                      #  230 0x01398
    bltu t6, a0, dec_edges_loop         #  231 0x0139c
    andi a1, t1, 7                      #  232 0x013a0
    sd a1, 88(t4)                       #  233 0x013a4
    lui t1, 0x1000                      #  234 0x013a8
    addi t1, t1, -336                   #  235 0x013ac
    ld s0, 16(t0)                       #  236 0x013b0
    ld t2, 8(t1)                        #  237 0x013b4
    remu s0, s0, t2                     #  238 0x013b8
    addi t2, zero, 262                  #  239 0x013bc
    remu a1, s0, t2                     #  240 0x013c0
    divu s0, s0, t2                     #  241 0x013c4
    addi a0, zero, 0                    #  242 0x013c8
    lui a2, 0x1                         #  243 0x013cc
    addi a2, a2, 512                    #  244 0x013d0
    jal ra, unrank_shape                #  245 0x013d4
    addi s1, zero, 1                    #  246 0x013d8
    addi s2, zero, 5                    #  247 0x013dc
dec_gl_hi_loop:
    addi t2, zero, 145                  #  248 0x013e0
    remu a1, s0, t2                     #  249 0x013e4
    divu s0, s0, t2                     #  250 0x013e8
    addi a0, zero, 1                    #  251 0x013ec
    slli a2, s1, 6                      #  252 0x013f0
    lui t3, 0x1                         #  253 0x013f4
    addi t3, t3, 512                    #  254 0x013f8
    add a2, a2, t3                      #  255 0x013fc
    jal ra, unrank_shape                #  256 0x01400
    addi s1, s1, 1                      #  257 0x01404
    bltu s1, s2, dec_gl_hi_loop         #  258 0x01408
    addi s1, zero, 6                    #  259 0x0140c
    addi s2, zero, 8                    #  260 0x01410
dec_gl_mid_loop:
    addi t2, zero, 145                  #  261 0x01414
    remu a1, s0, t2                     #  262 0x01418
    divu s0, s0, t2                     #  263 0x0141c
    addi a0, zero, 1                    #  264 0x01420
    slli a2, s1, 6                      #  265 0x01424
    lui t3, 0x1                         #  266 0x01428
    addi t3, t3, 512                    #  267 0x0142c
    add a2, a2, t3                      #  268 0x01430
    jal ra, unrank_shape                #  269 0x01434
    addi s1, s1, 1                      #  270 0x01438
    bltu s1, s2, dec_gl_mid_loop        #  271 0x0143c
    lui t0, 0x1                         #  272 0x01440
    addi t0, t0, 96                     #  273 0x01444
    lui t1, 0x1000                      #  274 0x01448
    addi t1, t1, -336                   #  275 0x0144c
    ld s0, 24(t0)                       #  276 0x01450
    ld t2, 24(t1)                       #  277 0x01454
    remu s0, s0, t2                     #  278 0x01458
    addi s1, zero, 8                    #  279 0x0145c
    addi s2, zero, 11                   #  280 0x01460
dec_gl_lo_loop:
    addi t2, zero, 145                  #  281 0x01464
    remu a1, s0, t2                     #  282 0x01468
    divu s0, s0, t2                     #  283 0x0146c
    addi a0, zero, 1                    #  284 0x01470
    slli a2, s1, 6                      #  285 0x01474
    lui t3, 0x1                         #  286 0x01478
    addi t3, t3, 512                    #  287 0x0147c
    add a2, a2, t3                      #  288 0x01480
    jal ra, unrank_shape                #  289 0x01484
    addi s1, s1, 1                      #  290 0x01488
    bltu s1, s2, dec_gl_lo_loop         #  291 0x0148c
    addi t2, zero, 1003                 #  292 0x01490
    remu a1, s0, t2                     #  293 0x01494
    divu s0, s0, t2                     #  294 0x01498
    addi a0, zero, 2                    #  295 0x0149c
    lui a2, 0x1                         #  296 0x014a0
    addi a2, a2, 832                    #  297 0x014a4
    jal ra, unrank_shape                #  298 0x014a8
    addi t2, zero, 431                  #  299 0x014ac
    remu a1, s0, t2                     #  300 0x014b0
    addi a0, zero, 3                    #  301 0x014b4
    lui a2, 0x1                         #  302 0x014b8
    addi a2, a2, 1216                   #  303 0x014bc
    jal ra, unrank_shape                #  304 0x014c0
    ld ra, 0(sp)                        #  305 0x014c4
    ld s0, 8(sp)                        #  306 0x014c8
    ld s1, 16(sp)                       #  307 0x014cc
    ld s2, 24(sp)                       #  308 0x014d0
    ld s3, 32(sp)                       #  309 0x014d4
    ld s4, 40(sp)                       #  310 0x014d8
    addi sp, sp, 64                     #  311 0x014dc
    jalr zero, 0(ra)                    #  312 0x014e0
wots_eval_digest:
    jal zero, dense_eval                #  313 0x014e4  PATCH: wots_eval_digest -> the dense decoder (appended); the old body is dead or shims (was `lui t0, 0x1`)
vf_entry_shim:
    lui sp, 0x1000                      #  314 0x014e8  PATCH: entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first (was `addi t0, t0, 64`)
    addi sp, sp, -848                   #  315 0x014ec  PATCH: entry shim: the data now starts below 0xfffcb0 (LAYOUT.md); set sp = 0xfffcb0 (N's initial sp) first (was `ld t3, 0(t0)`)
    jal zero, unpack_sig                #  316 0x014f0  PATCH: entry shim: tail-jump to unpack_sig (returns to 0x1004) (was `ld t4, 8(t0)`)
us_c3_shim:
    lui t6, 0x2                         #  317 0x014f4  PATCH: unpack ctr3 shim: limb 7 holds top bit 224 (was `slli t4, t4, 3`)
    ld t6, -1736(t6)                    #  318 0x014f8  PATCH: unpack ctr3 shim: limb 7 (0 or 1 after the range check) (was `srli t4, t4, 3`)
    slli t6, t6, 21                     #  319 0x014fc  PATCH: unpack ctr3 shim (was `ld t1, 16(t0)`)
    or t5, t5, t6                       #  320 0x01500  PATCH: unpack ctr3 shim (was `ld t2, 24(t0)`)
    jal zero, 0x1868                    #  321 0x01504  PATCH: unpack ctr3 shim: back to the store of ctr3 (was `addi t5, zero, 5`)
    remu t1, t1, t5                     #  322 0x01508
    remu t2, t2, t5                     #  323 0x0150c
    add t1, t1, t2                      #  324 0x01510
    remu t1, t1, t5                     #  325 0x01514
    slli t1, t1, 61                     #  326 0x01518
    or t4, t4, t1                       #  327 0x0151c
    lui t0, 0x1000                      #  328 0x01520
    addi t0, t0, -848                   #  329 0x01524
    slli t1, a0, 7                      #  330 0x01528
    add t0, t0, t1                      #  331 0x0152c
    ld t1, 48(t0)                       #  332 0x01530
    divu t5, t3, t1                     #  333 0x01534
    remu t3, t3, t1                     #  334 0x01538
    ld t2, 64(t0)                       #  335 0x0153c
    bgeu t5, t2, wed_fail               #  336 0x01540
    ld t1, 56(t0)                       #  337 0x01544
    divu t6, t4, t1                     #  338 0x01548
    remu t4, t4, t1                     #  339 0x0154c
    ld a3, 72(t0)                       #  340 0x01550
    bgeu t6, a3, wed_fail               #  341 0x01554
    mul a4, t2, t6                      #  342 0x01558
    add a4, a4, t5                      #  343 0x0155c
    beq a1, zero, wed_extract           #  344 0x01560
    bne a4, a2, wed_fail                #  345 0x01564
wed_extract:
    ld a5, 24(t0)                       #  346 0x01568
    ld a6, 32(t0)                       #  347 0x0156c
    ld a7, 40(t0)                       #  348 0x01570
    lui t5, 0x1                         #  349 0x01574
    addi t5, t5, 1280                   #  350 0x01578
    addi t6, zero, 0                    #  351 0x0157c
    addi a3, zero, 0                    #  352 0x01580
wed_lo_loop:
    remu t1, t3, a5                     #  353 0x01584
    divu t3, t3, a5                     #  354 0x01588
    sd t1, 0(t5)                        #  355 0x0158c
    add t6, t6, t1                      #  356 0x01590
    addi t5, t5, 8                      #  357 0x01594
    addi a3, a3, 1                      #  358 0x01598
    bltu a3, a6, wed_lo_loop            #  359 0x0159c
    addi a3, zero, 0                    #  360 0x015a0
wed_hi_loop:
    remu t1, t4, a5                     #  361 0x015a4
    divu t4, t4, a5                     #  362 0x015a8
    sd t1, 0(t5)                        #  363 0x015ac
    add t6, t6, t1                      #  364 0x015b0
    addi t5, t5, 8                      #  365 0x015b4
    addi a3, a3, 1                      #  366 0x015b8
    bltu a3, a7, wed_hi_loop            #  367 0x015bc
    ld t1, 80(t0)                       #  368 0x015c0
    bltu t1, t6, wed_fail               #  369 0x015c4
    sub t2, t1, t6                      #  370 0x015c8
    bgeu t2, a5, wed_fail               #  371 0x015cc
    sd t2, 0(t5)                        #  372 0x015d0
    addi a0, zero, 1                    #  373 0x015d4
    addi a1, a4, 0                      #  374 0x015d8
    jalr zero, 0(ra)                    #  375 0x015dc
wed_fail:
    addi a0, zero, 0                    #  376 0x015e0
    addi a1, zero, 0                    #  377 0x015e4
    jalr zero, 0(ra)                    #  378 0x015e8
divmod_u32:
    lui t0, 0x2                         #  379 0x015ec
    addi t0, t0, -1640                  #  380 0x015f0
    lui t1, 0x2                         #  381 0x015f4
    addi t1, t1, -1792                  #  382 0x015f8
    addi t2, zero, 0                    #  383 0x015fc
divmod_loop:
    ld t3, 0(t0)                        #  384 0x01600
    slli t4, t2, 32                     #  385 0x01604
    or t4, t4, t3                       #  386 0x01608
    divu t5, t4, a0                     #  387 0x0160c
    remu t2, t4, a0                     #  388 0x01610
    sd t5, 0(t0)                        #  389 0x01614
    addi t0, t0, -8                     #  390 0x01618
    bgeu t0, t1, divmod_loop            #  391 0x0161c
    addi a0, t2, 0                      #  392 0x01620
    jalr zero, 0(ra)                    #  393 0x01624
bit_get:
    srli t0, a0, 3                      #  394 0x01628
    andi t1, a0, 7                      #  395 0x0162c
    lui t2, 0x2                         #  396 0x01630
    addi t2, t2, -2048                  #  397 0x01634
    add t2, t2, t0                      #  398 0x01638
    lbu t3, 0(t2)                       #  399 0x0163c
    lbu t4, 1(t2)                       #  400 0x01640
    slli t4, t4, 8                      #  401 0x01644
    or t3, t3, t4                       #  402 0x01648
    lbu t4, 2(t2)                       #  403 0x0164c
    slli t4, t4, 16                     #  404 0x01650
    or t3, t3, t4                       #  405 0x01654
    lbu t4, 3(t2)                       #  406 0x01658
    slli t4, t4, 24                     #  407 0x0165c
    or t3, t3, t4                       #  408 0x01660
    srl t3, t3, t1                      #  409 0x01664
    addi t4, zero, 1                    #  410 0x01668
    sll t4, t4, a1                      #  411 0x0166c
    addi t4, t4, -1                     #  412 0x01670
    and a0, t3, t4                      #  413 0x01674
    jalr zero, 0(ra)                    #  414 0x01678
load_le_bytes:
    addi t0, a0, 0                      #  415 0x0167c
    addi a0, zero, 0                    #  416 0x01680
    addi t1, zero, 0                    #  417 0x01684
    addi t2, zero, 0                    #  418 0x01688
load_le_loop:
    add t3, t0, t2                      #  419 0x0168c
    lbu t4, 0(t3)                       #  420 0x01690
    sll t4, t4, t1                      #  421 0x01694
    or a0, a0, t4                       #  422 0x01698
    addi t1, t1, 8                      #  423 0x0169c
    addi t2, t2, 1                      #  424 0x016a0
    bltu t2, a1, load_le_loop           #  425 0x016a4
    jalr zero, 0(ra)                    #  426 0x016a8
unpack_sig:
    addi sp, sp, -64                    #  427 0x016ac
    sd ra, 0(sp)                        #  428 0x016b0
    sd s0, 8(sp)                        #  429 0x016b4
    sd s1, 16(sp)                       #  430 0x016b8
    sd s2, 24(sp)                       #  431 0x016bc
    sd s3, 32(sp)                       #  432 0x016c0
    sd s4, 40(sp)                       #  433 0x016c4
    sd s5, 48(sp)                       #  434 0x016c8
    lui s0, 0x1                         #  435 0x016cc
    addi s0, s0, -1244                  #  436 0x016d0  PATCH: tail at wire byte 2772 (was `addi s0, s0, -1242`)
    lui s1, 0x2                         #  437 0x016d4
    addi s1, s1, -1792                  #  438 0x016d8
    addi s2, zero, 0                    #  439 0x016dc
    addi s3, zero, 20                   #  440 0x016e0
us_tail_load:
    addi a0, s0, 0                      #  441 0x016e4
    addi a1, zero, 4                    #  442 0x016e8
    jal ra, load_le_bytes               #  443 0x016ec
    sd a0, 0(s1)                        #  444 0x016f0
    addi s0, s0, 4                      #  445 0x016f4
    addi s1, s1, 8                      #  446 0x016f8
    addi s2, s2, 1                      #  447 0x016fc
    bltu s2, s3, us_tail_load           #  448 0x01700
    addi s0, zero, 0                    #  449 0x01704
    addi s1, zero, 13                   #  450 0x01708
    lui s2, 0x2                         #  451 0x0170c
us_q13_grp:
    lui a0, 0x48c27                     #  452 0x01710
    addi a0, a0, 917                    #  453 0x01714
    jal ra, divmod_u32                  #  454 0x01718
    addi t0, zero, 0                    #  455 0x0171c
    addi t1, zero, 13                   #  456 0x01720
    addi t2, zero, 5                    #  457 0x01724
us_q13_inner:
    remu t3, a0, t2                     #  458 0x01728
    divu a0, a0, t2                     #  459 0x0172c
    sd t3, 16(s2)                       #  460 0x01730
    addi s2, s2, 32                     #  461 0x01734
    addi t0, t0, 1                      #  462 0x01738
    bltu t0, t1, us_q13_inner           #  463 0x0173c
    addi s0, s0, 1                      #  464 0x01740
    bltu s0, s1, us_q13_grp             #  465 0x01744
    lui a0, 0x1dd                       #  466 0x01748
    addi a0, a0, -667                   #  467 0x0174c
    jal ra, divmod_u32                  #  468 0x01750
    addi t0, zero, 0                    #  469 0x01754
    addi t1, zero, 8                    #  470 0x01758
    addi t2, zero, 5                    #  471 0x0175c
us_q10_inner:
    remu t3, a0, t2                     #  472 0x01760
    divu a0, a0, t2                     #  473 0x01764
    sd t3, 16(s2)                       #  474 0x01768
    addi s2, s2, 32                     #  475 0x0176c
    addi t0, t0, 1                      #  476 0x01770
    bltu t0, t1, us_q10_inner           #  477 0x01774
    remu s4, a0, t2                     #  478 0x01778
    lui t0, 0x2                         #  479 0x0177c
    addi t0, t0, -1728                  #  480 0x01780  PATCH: range check: the OR loop from limb 8 (was `addi t0, t0, -1736`)
    addi t1, t0, 96                     #  481 0x01784  PATCH: range check: to limb 19 (was `addi t1, t0, 104`)
    ld t2, -8(t0)                       #  482 0x01788
    srli t2, t2, 1                      #  483 0x0178c  PATCH: range check: top < 2^225 (limb 7 above bit 0) (was `srli t2, t2, 28`)
us_chk_top:
    ld t3, 0(t0)                        #  484 0x01790
    or t2, t2, t3                       #  485 0x01794
    addi t0, t0, 8                      #  486 0x01798
    bltu t0, t1, us_chk_top             #  487 0x0179c
    bne t2, zero, us_invalid            #  488 0x017a0
    lui t0, 0x2                         #  489 0x017a4
    addi t0, t0, -1792                  #  490 0x017a8
    ld t1, 0(t0)                        #  491 0x017ac
    ld t2, 8(t0)                        #  492 0x017b0
    slli t2, t2, 32                     #  493 0x017b4
    or t1, t1, t2                       #  494 0x017b8
    ld t2, 16(t0)                       #  495 0x017bc
    ld t3, 24(t0)                       #  496 0x017c0
    slli t3, t3, 32                     #  497 0x017c4
    or t2, t2, t3                       #  498 0x017c8
    ld t3, 32(t0)                       #  499 0x017cc
    ld t4, 40(t0)                       #  500 0x017d0
    slli t4, t4, 32                     #  501 0x017d4
    or t3, t3, t4                       #  502 0x017d8
    ld t4, 48(t0)                       #  503 0x017dc
    andi s5, t1, 255                    #  504 0x017e0  PATCH: remMid 8 bits (was `andi s5, t1, 7`)
    srli t5, t1, 8                      #  505 0x017e4  PATCH: salt at top bit 8 (was `srli t5, t1, 3`)
    slli t6, t2, 56                     #  506 0x017e8  PATCH: salt at top bit 8 (was `slli t6, t2, 61`)
    or t5, t5, t6                       #  507 0x017ec
    lui t0, 0x1                         #  508 0x017f0
    addi t0, t0, 160                    #  509 0x017f4
    sd t5, 0(t0)                        #  510 0x017f8
    srli t5, t2, 8                      #  511 0x017fc  PATCH: salt at top bit 8 (was `srli t5, t2, 3`)
    slli t6, t3, 56                     #  512 0x01800  PATCH: salt at top bit 8 (was `slli t6, t3, 61`)
    or t5, t5, t6                       #  513 0x01804
    sd t5, 8(t0)                        #  514 0x01808
    srli t5, t3, 8                      #  515 0x0180c  PATCH: salt bit 128 at top bit 136 (was `srli t5, t3, 3`)
    andi t5, t5, 1                      #  516 0x01810
    sd t5, 16(t0)                       #  517 0x01814
    lui t0, 0x1                         #  518 0x01818
    addi t0, t0, 192                    #  519 0x0181c
    srli t5, t3, 9                      #  520 0x01820  PATCH: ctr0 at top bit 137 (was `srli t5, t3, 4`)
    slli t5, t5, 41                     #  521 0x01824
    srli t5, t5, 41                     #  522 0x01828
    sd t5, 0(t0)                        #  523 0x0182c
    srli t5, t3, 32                     #  524 0x01830  PATCH: ctr1 at top bit 160 (was `srli t5, t3, 27`)
    slli t5, t5, 41                     #  525 0x01834
    srli t5, t5, 41                     #  526 0x01838
    sd t5, 8(t0)                        #  527 0x0183c
    srli t5, t3, 55                     #  528 0x01840  PATCH: ctr2Lo at top bit 183 (was `srli t5, t3, 50`)
    andi t6, t4, 2047                   #  529 0x01844  PATCH: ctr2Lo: its bits in limb 6 (was `andi t6, t4, 63`)
    slli t6, t6, 9                      #  530 0x01848  PATCH: ctr2Lo: after its bits in the third word (was `slli t6, t6, 14`)
    or t5, t5, t6                       #  531 0x0184c
    slli s4, s4, 20                     #  532 0x01850
    or t5, t5, s4                       #  533 0x01854
    sd t5, 16(t0)                       #  534 0x01858
    srli t5, t4, 11                     #  535 0x0185c  PATCH: ctr3 at top bit 203: 21 bits from limb 6 (was `srli t5, t4, 6`)
    jal zero, us_c3_shim                #  536 0x01860  PATCH: ctr3: its last bit from limb 7 (shim) (was `slli t5, t5, 42`)
    srli t5, t5, 42                     #  537 0x01864
    sd t5, 24(t0)                       #  538 0x01868
    lui t0, 0x2                         #  539 0x0186c
    addi t0, t0, -2048                  #  540 0x01870
    lui t1, 0x2                         #  541 0x01874
    addi t1, t1, -1856                  #  542 0x01878
us_mid_zero:
    sd zero, 0(t0)                      #  543 0x0187c
    addi t0, t0, 8                      #  544 0x01880
    bltu t0, t1, us_mid_zero            #  545 0x01884
    lui t0, 0x1                         #  546 0x01888
    addi t0, t0, -1413                  #  547 0x0188c
    lui t1, 0x2                         #  548 0x01890
    addi t1, t1, -2048                  #  549 0x01894
    addi t2, zero, 0                    #  550 0x01898
    addi t3, zero, 169                  #  551 0x0189c  PATCH: 169 middle bytes (was `addi t3, zero, 171`)
us_mid_copy:
    add t4, t0, t2                      #  552 0x018a0
    lbu t5, 0(t4)                       #  553 0x018a4
    add t4, t1, t2                      #  554 0x018a8
    sb t5, 0(t4)                        #  555 0x018ac
    addi t2, t2, 1                      #  556 0x018b0
    bltu t2, t3, us_mid_copy            #  557 0x018b4
    sb s5, 169(t1)                      #  558 0x018b8  PATCH: remMid = MIDBUF byte 169 (was `sb s5, 171(t1)`)
    addi s0, zero, 80                   #  559 0x018bc
    lui s1, 0x2                         #  560 0x018c0
    addi s2, zero, 0                    #  561 0x018c4
    addi s3, zero, 135                  #  562 0x018c8
    addi s4, zero, 0                    #  563 0x018cc
us_chain_loop:
    addi a0, s0, 0                      #  564 0x018d0
    addi a1, zero, 8                    #  565 0x018d4
    jal ra, load_le_bytes               #  566 0x018d8
    sd a0, 0(s1)                        #  567 0x018dc
    addi a0, s0, 8                      #  568 0x018e0
    addi a1, zero, 7                    #  569 0x018e4
    jal ra, load_le_bytes               #  570 0x018e8
    addi s5, a0, 0                      #  571 0x018ec
    addi a0, s4, 0                      #  572 0x018f0
    addi a1, zero, 6                    #  573 0x018f4
    jal ra, bit_get                     #  574 0x018f8
    slli a0, a0, 56                     #  575 0x018fc
    or s5, s5, a0                       #  576 0x01900
    sd s5, 8(s1)                        #  577 0x01904
    addi s0, s0, 15                     #  578 0x01908
    addi s1, s1, 32                     #  579 0x0190c
    addi s4, s4, 6                      #  580 0x01910
    addi s2, s2, 1                      #  581 0x01914
    bltu s2, s3, us_chain_loop          #  582 0x01918
    addi s2, zero, 0                    #  583 0x0191c
    addi s3, zero, 42                   #  584 0x01920
us_merkle_loop:
    addi s5, zero, 0                    #  585 0x01924
    addi t0, zero, 5                    #  586 0x01928
    bne s2, t0, us_chk15                #  587 0x0192c
    addi s5, zero, 15                   #  588 0x01930  PATCH: carried slot 5: P (was `addi s5, zero, 13`)
    jal zero, us_m_carried              #  589 0x01934
us_chk15:
    addi t0, zero, 15                   #  590 0x01938
    bne s2, t0, us_chk25                #  591 0x0193c
    addi s5, zero, 15                   #  592 0x01940  PATCH: carried slot 15: P (was `addi s5, zero, 13`)
    jal zero, us_m_carried              #  593 0x01944
us_chk25:
    addi t0, zero, 25                   #  594 0x01948
    bne s2, t0, us_chk34                #  595 0x0194c
    addi s5, zero, 15                   #  596 0x01950  PATCH: carried slot 25: P (was `addi s5, zero, 12`)
    jal zero, us_m_carried              #  597 0x01954
us_chk34:
    addi t0, zero, 34                   #  598 0x01958
    bne s2, t0, gc_cstub                #  599 0x0195c
    addi s5, zero, 15                   #  600 0x01960  PATCH: carried slot 34: P (was `addi s5, zero, 11`)
    jal zero, us_m_carried              #  601 0x01964
us_m_uncarried:
    addi a0, s0, 0                      #  602 0x01968
    addi a1, zero, 8                    #  603 0x0196c
    jal ra, load_le_bytes               #  604 0x01970
    sd a0, 0(s1)                        #  605 0x01974
    addi a0, s0, 8                      #  606 0x01978
    addi a1, zero, 6                    #  607 0x0197c
    jal ra, load_le_bytes               #  608 0x01980
    addi s5, a0, 0                      #  609 0x01984
    addi a0, s4, 0                      #  610 0x01988
    addi a1, zero, 13                   #  611 0x0198c
    jal ra, bit_get                     #  612 0x01990
    slli a0, a0, 48                     #  613 0x01994
    or s5, s5, a0                       #  614 0x01998
    sd s5, 8(s1)                        #  615 0x0199c
    addi s0, s0, 14                     #  616 0x019a0
    addi s4, s4, 13                     #  617 0x019a4
    jal zero, us_m_next                 #  618 0x019a8
us_m_carried:
    addi a0, s0, 0                      #  619 0x019ac
    addi a1, zero, 8                    #  620 0x019b0
    jal ra, load_le_bytes               #  621 0x019b4
    sd a0, 56(sp)                       #  622 0x019b8
    addi a0, s0, 8                      #  623 0x019bc
    addi a1, zero, 4                    #  624 0x019c0
    jal ra, load_le_bytes               #  625 0x019c4
    addi t6, a0, 0                      #  626 0x019c8
    sd t6, 24(s1)                       #  627 0x019cc
    addi a0, s4, 0                      #  628 0x019d0
    addi t0, zero, 29                   #  629 0x019d4
    sub a1, t0, s5                      #  630 0x019d8
    jal ra, bit_get                     #  631 0x019dc
    ld t1, 56(sp)                       #  632 0x019e0
    ld t2, 24(s1)                       #  633 0x019e4
    sd zero, 24(s1)                     #  634 0x019e8
    slli a0, a0, 32                     #  635 0x019ec
    or t2, t2, a0                       #  636 0x019f0
    sll t3, t1, s5                      #  637 0x019f4
    sd t3, 0(s1)                        #  638 0x019f8
    addi t4, zero, 64                   #  639 0x019fc
    sub t4, t4, s5                      #  640 0x01a00
    srl t5, t1, t4                      #  641 0x01a04
    sll t6, t2, s5                      #  642 0x01a08
    or t5, t5, t6                       #  643 0x01a0c
    sd t5, 8(s1)                        #  644 0x01a10
    addi s0, s0, 12                     #  645 0x01a14
    addi t0, zero, 29                   #  646 0x01a18
    sub t0, t0, s5                      #  647 0x01a1c
    add s4, s4, t0                      #  648 0x01a20
us_m_next:
    addi s1, s1, 32                     #  649 0x01a24
    addi s2, s2, 1                      #  650 0x01a28
    bltu s2, s3, us_merkle_loop         #  651 0x01a2c
    addi a0, zero, 0                    #  652 0x01a30
    jal zero, us_exit                   #  653 0x01a34
us_invalid:
    addi a0, zero, 1                    #  654 0x01a38
us_exit:
    ld ra, 0(sp)                        #  655 0x01a3c
    ld s0, 8(sp)                        #  656 0x01a40
    ld s1, 16(sp)                       #  657 0x01a44
    ld s2, 24(sp)                       #  658 0x01a48
    ld s3, 32(sp)                       #  659 0x01a4c
    ld s4, 40(sp)                       #  660 0x01a50
    ld s5, 48(sp)                       #  661 0x01a54
    addi sp, sp, 64                     #  662 0x01a58
    jalr zero, 0(ra)                    #  663 0x01a5c
bgs_verify:
    addi sp, sp, -112                   #  664 0x01a60
    sd ra, 0(sp)                        #  665 0x01a64
    sd s0, 8(sp)                        #  666 0x01a68
    sd s1, 16(sp)                       #  667 0x01a6c
    sd s2, 24(sp)                       #  668 0x01a70
    sd s3, 32(sp)                       #  669 0x01a74
    sd s4, 40(sp)                       #  670 0x01a78
    sd s5, 48(sp)                       #  671 0x01a7c
    sd s6, 56(sp)                       #  672 0x01a80
    sd s7, 64(sp)                       #  673 0x01a84
    sd s8, 72(sp)                       #  674 0x01a88
    sd s9, 80(sp)                       #  675 0x01a8c
    sd s10, 88(sp)                      #  676 0x01a90
    sd s11, 96(sp)                      #  677 0x01a94
    lui t0, 0x1                         #  678 0x01a98
    addi t0, t0, 256                    #  679 0x01a9c
    ld s4, 0(t0)                        #  680 0x01aa0
    addi s1, zero, 0                    #  681 0x01aa4
    addi s2, zero, 0                    #  682 0x01aa8
    addi s3, zero, 0                    #  683 0x01aac
    addi s0, zero, 11                   #  684 0x01ab0
bv_round_loop:
    slli t0, s0, 3                      #  685 0x01ab4
    lui t1, 0x1                         #  686 0x01ab8
    addi t1, t1, 368                    #  687 0x01abc
    add t1, t1, t0                      #  688 0x01ac0
    ld s5, 0(t1)                        #  689 0x01ac4
    lui t1, 0x1                         #  690 0x01ac8
    addi t1, t1, 272                    #  691 0x01acc
    add t1, t1, t0                      #  692 0x01ad0
    ld s6, 0(t1)                        #  693 0x01ad4
    addi s7, zero, 4                    #  694 0x01ad8
    addi s8, zero, 1                    #  695 0x01adc
    addi t6, zero, 0                    #  696 0x01ae0
    bne s0, zero, bv_chk5               #  697 0x01ae4
    addi s8, zero, 0                    #  698 0x01ae8
    addi s9, zero, 0                    #  699 0x01aec
    jal zero, bv_shape_done             #  700 0x01af0
bv_chk5:
    addi t0, zero, 5                    #  701 0x01af4
    bne s0, t0, bv_chk11                #  702 0x01af8
    addi s8, zero, 2                    #  703 0x01afc
    addi s9, zero, 21                   #  704 0x01b00
    addi t6, zero, 1                    #  705 0x01b04
    jal zero, bv_shape_done             #  706 0x01b08
bv_chk11:
    addi t0, zero, 11                   #  707 0x01b0c
    bne s0, t0, bv_is_gl                #  708 0x01b10
    addi s7, zero, 3                    #  709 0x01b14
    addi s8, zero, 3                    #  710 0x01b18
    addi s9, zero, 46                   #  711 0x01b1c
    addi t6, zero, 1                    #  712 0x01b20
    jal zero, bv_shape_done             #  713 0x01b24
bv_is_gl:
    slli s9, s0, 2                      #  714 0x01b28
    addi t0, zero, 5                    #  715 0x01b2c
    bltu s0, t0, bv_shape_done          #  716 0x01b30
    addi s9, s9, 1                      #  717 0x01b34
bv_shape_done:
    beq t6, zero, bv_no_guard           #  718 0x01b38
    addi t0, s9, -1                     #  719 0x01b3c
    slli t0, t0, 5                      #  720 0x01b40
    lui t1, 0x2                         #  721 0x01b44
    add t1, t1, t0                      #  722 0x01b48
    ld a0, 0(t1)                        #  723 0x01b4c
    ld a1, 8(t1)                        #  724 0x01b50
    ld a2, 16(t1)                       #  725 0x01b54
    lui t0, 0x1000                      #  726 0x01b58
    addi t0, t0, -304                   #  727 0x01b5c
    slli t1, s8, 3                      #  728 0x01b60
    add t0, t0, t1                      #  729 0x01b64
    add t0, t0, s7                      #  730 0x01b68
    lbu t2, 0(t0)                       #  731 0x01b6c
    slli t0, s0, 6                      #  732 0x01b70
    slli t1, s7, 3                      #  733 0x01b74
    add t0, t0, t1                      #  734 0x01b78
    lui t1, 0x1                         #  735 0x01b7c
    addi t1, t1, 512                    #  736 0x01b80
    add t0, t0, t1                      #  737 0x01b84
    ld a7, 0(t0)                        #  738 0x01b88
    sub a6, t2, a7                      #  739 0x01b8c
    slli a3, s0, 8                      #  740 0x01b90
    ori a3, a3, 4                       #  741 0x01b94
    slli t0, s5, 12                     #  742 0x01b98
    or a3, a3, t0                       #  743 0x01b9c
    slli t0, s6, 20                     #  744 0x01ba0
    or a3, a3, t0                       #  745 0x01ba4
    addi a4, s4, 0                      #  746 0x01ba8
    addi a5, zero, 24                   #  747 0x01bac
    jal ra, run_chain_c                 #  748 0x01bb0
    addi a4, a2, 0                      #  749 0x01bb4
    addi a3, a1, 0                      #  750 0x01bb8
    addi a2, a0, 0                      #  751 0x01bbc
    jal zero, bv_do_leaf                #  752 0x01bc0
bv_no_guard:
    addi a2, zero, 0                    #  753 0x01bc4
    addi a3, zero, 0                    #  754 0x01bc8
    addi a4, zero, 0                    #  755 0x01bcc
bv_do_leaf:
    slli a0, s0, 8                      #  756 0x01bd0
    ori a0, a0, 8                       #  757 0x01bd4
    slli t0, s5, 12                     #  758 0x01bd8
    or a0, a0, t0                       #  759 0x01bdc
    slli t0, s6, 20                     #  760 0x01be0
    or a0, a0, t0                       #  761 0x01be4
    addi a1, s4, 0                      #  762 0x01be8
    addi a5, s1, 0                      #  763 0x01bec
    addi a6, s2, 0                      #  764 0x01bf0
    addi a7, s3, 0                      #  765 0x01bf4
    jal ra, hash_merge_c                #  766 0x01bf8
    jal ra, hout_nodec                  #  767 0x01bfc
    addi s1, a0, 0                      #  768 0x01c00
    addi s2, a1, 0                      #  769 0x01c04
    addi s3, a2, 0                      #  770 0x01c08
    addi s10, zero, 0                   #  771 0x01c0c
bv_climb_loop:
    addi s11, s7, -1                    #  772 0x01c10
    sub s11, s11, s10                   #  773 0x01c14
    srl t0, s6, s10                     #  774 0x01c18
    lui t1, 0x1000                      #  775 0x01c1c
    addi t1, t1, -304                   #  776 0x01c20
    slli t2, s8, 3                      #  777 0x01c24
    add t1, t1, t2                      #  778 0x01c28
    add t1, t1, s11                     #  779 0x01c2c
    lbu a7, 0(t1)                       #  780 0x01c30
    slli a3, s0, 8                      #  781 0x01c34
    ori a3, a3, 12                      #  782 0x01c38
    slli t1, s5, 12                     #  783 0x01c3c
    or a3, a3, t1                       #  784 0x01c40
    slli t1, s11, 20                    #  785 0x01c44
    or a3, a3, t1                       #  786 0x01c48
    slli t1, t0, 23                     #  787 0x01c4c
    or a3, a3, t1                       #  788 0x01c50
    addi a0, s1, 0                      #  789 0x01c54
    addi a1, s2, 0                      #  790 0x01c58
    addi a2, s3, 0                      #  791 0x01c5c
    addi a4, s4, 0                      #  792 0x01c60
    addi a5, zero, 28                   #  793 0x01c64
    addi a6, zero, 0                    #  794 0x01c68
    jal ra, run_chain_c                 #  795 0x01c6c
    addi s1, a0, 0                      #  796 0x01c70
    addi s2, a1, 0                      #  797 0x01c74
    addi s3, a2, 0                      #  798 0x01c78
    add t0, s9, s11                     #  799 0x01c7c
    slli t0, t0, 5                      #  800 0x01c80
    lui t1, 0x2                         #  801 0x01c84
    add t1, t1, t0                      #  802 0x01c88
    ld a0, 0(t1)                        #  803 0x01c8c
    ld a1, 8(t1)                        #  804 0x01c90
    ld a2, 16(t1)                       #  805 0x01c94
    lui t1, 0x1000                      #  806 0x01c98
    addi t1, t1, -304                   #  807 0x01c9c
    slli t2, s8, 3                      #  808 0x01ca0
    add t1, t1, t2                      #  809 0x01ca4
    add t1, t1, s11                     #  810 0x01ca8
    lbu t2, 0(t1)                       #  811 0x01cac
    slli t0, s0, 6                      #  812 0x01cb0
    slli t1, s11, 3                     #  813 0x01cb4
    add t0, t0, t1                      #  814 0x01cb8
    lui t1, 0x1                         #  815 0x01cbc
    addi t1, t1, 512                    #  816 0x01cc0
    add t0, t0, t1                      #  817 0x01cc4
    ld a7, 0(t0)                        #  818 0x01cc8
    sub a6, t2, a7                      #  819 0x01ccc
    srl t0, s6, s10                     #  820 0x01cd0
    xori t0, t0, 1                      #  821 0x01cd4
    slli a3, s0, 8                      #  822 0x01cd8
    ori a3, a3, 12                      #  823 0x01cdc
    slli t1, s5, 12                     #  824 0x01ce0
    or a3, a3, t1                       #  825 0x01ce4
    slli t1, s11, 20                    #  826 0x01ce8
    or a3, a3, t1                       #  827 0x01cec
    slli t1, t0, 23                     #  828 0x01cf0
    or a3, a3, t1                       #  829 0x01cf4
    addi a4, s4, 0                      #  830 0x01cf8
    addi a5, zero, 28                   #  831 0x01cfc
    jal ra, run_chain_c                 #  832 0x01d00
    srl t0, s6, s10                     #  833 0x01d04
    andi t1, t0, 1                      #  834 0x01d08
    bne t1, zero, bv_sib_left           #  835 0x01d0c
    addi a5, a0, 0                      #  836 0x01d10
    addi a6, a1, 0                      #  837 0x01d14
    addi a7, a2, 0                      #  838 0x01d18
    addi a2, s1, 0                      #  839 0x01d1c
    addi a3, s2, 0                      #  840 0x01d20
    addi a4, s3, 0                      #  841 0x01d24
    jal zero, bv_do_merge               #  842 0x01d28
bv_sib_left:
    addi a4, a2, 0                      #  843 0x01d2c
    addi a3, a1, 0                      #  844 0x01d30
    addi a2, a0, 0                      #  845 0x01d34
    addi a5, s1, 0                      #  846 0x01d38
    addi a6, s2, 0                      #  847 0x01d3c
    addi a7, s3, 0                      #  848 0x01d40
bv_do_merge:
    srli t0, t0, 1                      #  849 0x01d44
    slli a0, s0, 8                      #  850 0x01d48
    ori a0, a0, 16                      #  851 0x01d4c
    slli t1, s5, 12                     #  852 0x01d50
    or a0, a0, t1                       #  853 0x01d54
    slli t1, s11, 20                    #  854 0x01d58
    or a0, a0, t1                       #  855 0x01d5c
    slli t1, t0, 23                     #  856 0x01d60
    or a0, a0, t1                       #  857 0x01d64
    addi a1, s4, 0                      #  858 0x01d68
    jal ra, hash_merge_c                #  859 0x01d6c
    jal ra, hout_nodec                  #  860 0x01d70
    addi s1, a0, 0                      #  861 0x01d74
    addi s2, a1, 0                      #  862 0x01d78
    addi s3, a2, 0                      #  863 0x01d7c
    addi s10, s10, 1                    #  864 0x01d80
    bltu s10, s7, bv_climb_loop         #  865 0x01d84
    addi s0, s0, -1                     #  866 0x01d88
    bge s0, zero, bv_round_loop         #  867 0x01d8c
    lui t0, 0x1                         #  868 0x01d90
    addi t0, t0, 264                    #  869 0x01d94
    ld s5, 0(t0)                        #  870 0x01d98
    lui t1, 0x3                         #  871 0x01d9c
    addi t1, t1, 192                    #  872 0x01da0
    ld t2, 0(t1)                        #  873 0x01da4
    ld t3, 8(t1)                        #  874 0x01da8
    ld t4, 16(t1)                       #  875 0x01dac
    andi t5, s5, 1                      #  876 0x01db0
    bne t5, zero, bv_top5_swap          #  877 0x01db4
    addi a2, s1, 0                      #  878 0x01db8
    addi a3, s2, 0                      #  879 0x01dbc
    addi a4, s3, 0                      #  880 0x01dc0
    addi a5, t2, 0                      #  881 0x01dc4
    addi a6, t3, 0                      #  882 0x01dc8
    addi a7, t4, 0                      #  883 0x01dcc
    jal zero, bv_top5_hash              #  884 0x01dd0
bv_top5_swap:
    addi a2, t2, 0                      #  885 0x01dd4
    addi a3, t3, 0                      #  886 0x01dd8
    addi a4, t4, 0                      #  887 0x01ddc
    addi a5, s1, 0                      #  888 0x01de0
    addi a6, s2, 0                      #  889 0x01de4
    addi a7, s3, 0                      #  890 0x01de8
bv_top5_hash:
    srli s5, s5, 1                      #  891 0x01dec
    slli a0, s5, 12                     #  892 0x01df0
    ori a0, a0, 1300                    #  893 0x01df4
    addi a1, s4, 0                      #  894 0x01df8
    jal ra, hash_merge_c                #  895 0x01dfc
    jal ra, hout_nodem                  #  896 0x01e00
    addi s1, a0, 0                      #  897 0x01e04
    addi s2, a1, 0                      #  898 0x01e08
    addi s3, a2, 0                      #  899 0x01e0c
    addi s0, zero, 0                    #  900 0x01e10
    addi s6, zero, 5                    #  901 0x01e14
bv_top_loop:
    addi t0, s0, 135                    #  902 0x01e18
    slli t0, t0, 5                      #  903 0x01e1c
    lui t1, 0x2                         #  904 0x01e20
    add t1, t1, t0                      #  905 0x01e24
    ld t2, 0(t1)                        #  906 0x01e28
    ld t3, 8(t1)                        #  907 0x01e2c
    ld t4, 16(t1)                       #  908 0x01e30
    andi t5, s5, 1                      #  909 0x01e34
    bne t5, zero, bv_top_swap           #  910 0x01e38
    addi a2, s1, 0                      #  911 0x01e3c
    addi a3, s2, 0                      #  912 0x01e40
    addi a4, s3, 0                      #  913 0x01e44
    addi a5, t2, 0                      #  914 0x01e48
    addi a6, t3, 0                      #  915 0x01e4c
    addi a7, t4, 0                      #  916 0x01e50
    jal zero, bv_top_hash               #  917 0x01e54
bv_top_swap:
    addi a2, t2, 0                      #  918 0x01e58
    addi a3, t3, 0                      #  919 0x01e5c
    addi a4, t4, 0                      #  920 0x01e60
    addi a5, s1, 0                      #  921 0x01e64
    addi a6, s2, 0                      #  922 0x01e68
    addi a7, s3, 0                      #  923 0x01e6c
bv_top_hash:
    srli s5, s5, 1                      #  924 0x01e70
    addi t0, zero, 4                    #  925 0x01e74
    sub t0, t0, s0                      #  926 0x01e78
    slli a0, t0, 8                      #  927 0x01e7c
    ori a0, a0, 20                      #  928 0x01e80
    slli t1, s5, 12                     #  929 0x01e84
    or a0, a0, t1                       #  930 0x01e88
    addi a1, s4, 0                      #  931 0x01e8c
    jal ra, hash_merge_m                #  932 0x01e90
    addi t0, zero, 4                    #  933 0x01e94
    beq s0, t0, bv_top_done             #  934 0x01e98
    jal ra, hout_nodem                  #  935 0x01e9c
    addi s1, a0, 0                      #  936 0x01ea0
    addi s2, a1, 0                      #  937 0x01ea4
    addi s3, a2, 0                      #  938 0x01ea8
    addi s0, s0, 1                      #  939 0x01eac
    bltu s0, s6, bv_top_loop            #  940 0x01eb0
bv_top_done:
    lui t0, 0x1                         #  941 0x01eb4
    addi t0, t0, 64                     #  942 0x01eb8
    lui t1, 0x1                         #  943 0x01ebc
    addi t1, t1, 128                    #  944 0x01ec0
    ld t2, 0(t0)                        #  945 0x01ec4
    sd t2, 0(t1)                        #  946 0x01ec8
    ld t2, 8(t0)                        #  947 0x01ecc
    sd t2, 8(t1)                        #  948 0x01ed0
    ld t2, 16(t0)                       #  949 0x01ed4
    sd t2, 16(t1)                       #  950 0x01ed8
    ld t2, 24(t0)                       #  951 0x01edc
    sd t2, 24(t1)                       #  952 0x01ee0
    ld ra, 0(sp)                        #  953 0x01ee4
    ld s0, 8(sp)                        #  954 0x01ee8
    ld s1, 16(sp)                       #  955 0x01eec
    ld s2, 24(sp)                       #  956 0x01ef0
    ld s3, 32(sp)                       #  957 0x01ef4
    ld s4, 40(sp)                       #  958 0x01ef8
    ld s5, 48(sp)                       #  959 0x01efc
    ld s6, 56(sp)                       #  960 0x01f00
    ld s7, 64(sp)                       #  961 0x01f04
    ld s8, 72(sp)                       #  962 0x01f08
    ld s9, 80(sp)                       #  963 0x01f0c
    ld s10, 88(sp)                      #  964 0x01f10
    ld s11, 96(sp)                      #  965 0x01f14
    addi sp, sp, 112                    #  966 0x01f18
    jalr zero, 0(ra)                    #  967 0x01f1c
ht_verify:
    addi sp, sp, -112                   #  968 0x01f20
    sd ra, 0(sp)                        #  969 0x01f24
    sd s0, 8(sp)                        #  970 0x01f28
    sd s1, 16(sp)                       #  971 0x01f2c
    sd s2, 24(sp)                       #  972 0x01f30
    sd s3, 32(sp)                       #  973 0x01f34
    sd s4, 40(sp)                       #  974 0x01f38
    sd s5, 48(sp)                       #  975 0x01f3c
    sd s6, 56(sp)                       #  976 0x01f40
    sd s7, 64(sp)                       #  977 0x01f44
    sd s8, 72(sp)                       #  978 0x01f48
    sd s9, 80(sp)                       #  979 0x01f4c
    sd s10, 88(sp)                      #  980 0x01f50
    addi s0, zero, 0                    #  981 0x01f54
hv_layer_loop:
    lui s1, 0x1000                      #  982 0x01f58
    addi s1, s1, -848                   #  983 0x01f5c
    slli t0, s0, 7                      #  984 0x01f60
    add s1, s1, t0                      #  985 0x01f64
    ld t0, 96(s1)                       #  986 0x01f68
    ld t1, 0(s1)                        #  987 0x01f6c
    lui t2, 0x1                         #  988 0x01f70
    addi t2, t2, 256                    #  989 0x01f74
    ld t3, 0(t2)                        #  990 0x01f78
    srl t4, t3, t0                      #  991 0x01f7c
    addi t5, zero, 1                    #  992 0x01f80
    sll t5, t5, t1                      #  993 0x01f84
    addi t5, t5, -1                     #  994 0x01f88
    and s2, t4, t5                      #  995 0x01f8c
    add t0, t0, t1                      #  996 0x01f90
    srl s3, t3, t0                      #  997 0x01f94
    lui t0, 0x1                         #  998 0x01f98
    addi t0, t0, 192                    #  999 0x01f9c
    slli t1, s0, 3                      # 1000 0x01fa0
    add t0, t0, t1                      # 1001 0x01fa4
    ld t2, 0(t0)                        # 1002 0x01fa8
    slli t3, s0, 8                      # 1003 0x01fac
    ori t3, t3, 36                      # 1004 0x01fb0
    slli t4, s2, 12                     # 1005 0x01fb4
    or t3, t3, t4                       # 1006 0x01fb8
    slli t4, t2, 24                     # 1007 0x01fbc
    or t3, t3, t4                       # 1008 0x01fc0
    lui t0, 0x1                         # 1009 0x01fc4
    sd t3, 0(t0)                        # 1010 0x01fc8
    sd s3, 8(t0)                        # 1011 0x01fcc
    lui t1, 0x1                         # 1012 0x01fd0
    addi t1, t1, 128                    # 1013 0x01fd4
    ld t2, 0(t1)                        # 1014 0x01fd8
    sd t2, 16(t0)                       # 1015 0x01fdc
    ld t2, 8(t1)                        # 1016 0x01fe0
    sd t2, 24(t0)                       # 1017 0x01fe4
    ld t2, 16(t1)                       # 1018 0x01fe8
    sd t2, 32(t0)                       # 1019 0x01fec
    ld t2, 24(t1)                       # 1020 0x01ff0
    sd t2, 40(t0)                       # 1021 0x01ff4
    sd zero, 48(t0)                     # 1022 0x01ff8
    sd zero, 56(t0)                     # 1023 0x01ffc
    addi t0, zero, 0                    # 1024 0x02000
    lui a0, 0x1                         # 1025 0x02004
    addi a1, zero, 64                   # 1026 0x02008
    lui a2, 0x1                         # 1027 0x0200c
    addi a2, a2, 64                     # 1028 0x02010
    ecall                               # 1029 0x02014
    addi a0, s0, 0                      # 1030 0x02018
    addi a1, zero, 0                    # 1031 0x0201c
    addi a2, zero, 0                    # 1032 0x02020
    jal ra, wots_eval_digest            # 1033 0x02024
    beq a0, zero, hv_fail               # 1034 0x02028
    addi s4, a1, 0                      # 1035 0x0202c
    lui t0, 0x1                         # 1036 0x02030
    addi t0, t0, 1536                   # 1037 0x02034
    lui t1, 0x1                         # 1038 0x02038
    addi t1, t1, 1920                   # 1039 0x0203c
hv_wbuf_zero:
    sd zero, 0(t0)                      # 1040 0x02040
    addi t0, t0, 8                      # 1041 0x02044
    bltu t0, t1, hv_wbuf_zero           # 1042 0x02048
    slli t0, s0, 8                      # 1043 0x0204c
    ori t0, t0, 28                      # 1044 0x02050
    slli t1, s2, 12                     # 1045 0x02054
    or t0, t0, t1                       # 1046 0x02058
    slli t1, s3, 24                     # 1047 0x0205c
    or t0, t0, t1                       # 1048 0x02060
    lui t1, 0x1                         # 1049 0x02064
    addi t1, t1, 1536                   # 1050 0x02068
    sd t0, 0(t1)                        # 1051 0x0206c
    ld s6, 16(s1)                       # 1052 0x02070
    ld s7, 24(s1)                       # 1053 0x02074
    ld s9, 112(s1)                      # 1054 0x02078
    ld s10, 120(s1)                     # 1055 0x0207c
    addi s8, zero, 0                    # 1056 0x02080
    addi s5, zero, 0                    # 1057 0x02084
hv_wots_loop:
    add t0, s9, s5                      # 1058 0x02088
    slli t0, t0, 5                      # 1059 0x0208c
    lui t1, 0x2                         # 1060 0x02090
    add t1, t1, t0                      # 1061 0x02094
    ld a0, 0(t1)                        # 1062 0x02098
    ld a1, 8(t1)                        # 1063 0x0209c
    ld a2, 16(t1)                       # 1064 0x020a0
    slli t0, s5, 3                      # 1065 0x020a4
    lui t1, 0x1                         # 1066 0x020a8
    addi t1, t1, 1280                   # 1067 0x020ac
    add t1, t1, t0                      # 1068 0x020b0
    ld a6, 0(t1)                        # 1069 0x020b4
    addi t2, s7, -1                     # 1070 0x020b8
    sub a7, t2, a6                      # 1071 0x020bc
    slli a3, s0, 8                      # 1072 0x020c0
    ori a3, a3, 24                      # 1073 0x020c4
    slli t0, s2, 12                     # 1074 0x020c8
    or a3, a3, t0                       # 1075 0x020cc
    slli t0, s5, 24                     # 1076 0x020d0
    or a3, a3, t0                       # 1077 0x020d4
    addi a4, s3, 0                      # 1078 0x020d8
    addi a5, zero, 32                   # 1079 0x020dc
    jal ra, run_chain_c                 # 1080 0x020e0
    slli t0, s5, 4                      # 1081 0x020e4
    lui t1, 0x1                         # 1082 0x020e8
    addi t1, t1, 1544                   # 1083 0x020ec
    add t1, t1, t0                      # 1084 0x020f0
    sd a0, 0(t1)                        # 1085 0x020f4
    andi t2, a2, 3                      # 1086 0x020f8
    slli t2, t2, 62                     # 1087 0x020fc
    or t2, a1, t2                       # 1088 0x02100
    sd t2, 8(t1)                        # 1089 0x02104
    srli t2, a2, 2                      # 1090 0x02108
    sll t2, t2, s5                      # 1091 0x0210c
    or s8, s8, t2                       # 1092 0x02110
    addi s5, s5, 1                      # 1093 0x02114
    bltu s5, s6, hv_wots_loop           # 1094 0x02118
    lui t0, 0x1                         # 1095 0x0211c
    addi t0, t0, 1536                   # 1096 0x02120
    sd s8, 376(t0)                      # 1097 0x02124
    addi t0, zero, 0                    # 1098 0x02128
    lui a0, 0x1                         # 1099 0x0212c
    addi a0, a0, 1536                   # 1100 0x02130
    addi a1, zero, 384                  # 1101 0x02134
    lui a2, 0x1                         # 1102 0x02138
    addi a2, a2, 64                     # 1103 0x0213c
    ecall                               # 1104 0x02140
    jal ra, hout_nodem                  # 1105 0x02144
    addi s7, a0, 0                      # 1106 0x02148
    addi s8, a1, 0                      # 1107 0x0214c
    addi s9, a2, 0                      # 1108 0x02150
    ld s6, 0(s1)                        # 1109 0x02154
    addi s5, zero, 0                    # 1110 0x02158
hv_xmss_loop:
    add t0, s10, s5                     # 1111 0x0215c
    slli t0, t0, 5                      # 1112 0x02160
    lui t1, 0x2                         # 1113 0x02164
    add t1, t1, t0                      # 1114 0x02168
    ld t2, 0(t1)                        # 1115 0x0216c
    ld t3, 8(t1)                        # 1116 0x02170
    ld t4, 16(t1)                       # 1117 0x02174
    bne s5, zero, hv_no_splice          # 1118 0x02178
    or t2, t2, s4                       # 1119 0x0217c
hv_no_splice:
    srl t5, s2, s5                      # 1120 0x02180
    andi t6, t5, 1                      # 1121 0x02184
    bne t6, zero, hv_xmss_swap          # 1122 0x02188
    addi a2, s7, 0                      # 1123 0x0218c
    addi a3, s8, 0                      # 1124 0x02190
    addi a4, s9, 0                      # 1125 0x02194
    addi a5, t2, 0                      # 1126 0x02198
    addi a6, t3, 0                      # 1127 0x0219c
    addi a7, t4, 0                      # 1128 0x021a0
    jal zero, hv_xmss_hash              # 1129 0x021a4
hv_xmss_swap:
    addi a2, t2, 0                      # 1130 0x021a8
    addi a3, t3, 0                      # 1131 0x021ac
    addi a4, t4, 0                      # 1132 0x021b0
    addi a5, s7, 0                      # 1133 0x021b4
    addi a6, s8, 0                      # 1134 0x021b8
    addi a7, s9, 0                      # 1135 0x021bc
hv_xmss_hash:
    addi t0, s5, 1                      # 1136 0x021c0
    srli t1, t5, 1                      # 1137 0x021c4
    slli a0, s0, 8                      # 1138 0x021c8
    ori a0, a0, 32                      # 1139 0x021cc
    slli t2, t0, 12                     # 1140 0x021d0
    or a0, a0, t2                       # 1141 0x021d4
    slli t2, t1, 16                     # 1142 0x021d8
    or a0, a0, t2                       # 1143 0x021dc
    addi a1, s3, 0                      # 1144 0x021e0
    jal ra, hash_merge_m                # 1145 0x021e4
    addi s5, s5, 1                      # 1146 0x021e8
    beq s5, s6, hv_xmss_done            # 1147 0x021ec
    jal ra, hout_nodem                  # 1148 0x021f0
    addi s7, a0, 0                      # 1149 0x021f4
    addi s8, a1, 0                      # 1150 0x021f8
    addi s9, a2, 0                      # 1151 0x021fc
    jal zero, hv_xmss_loop              # 1152 0x02200
hv_xmss_done:
    addi t0, zero, 3                    # 1153 0x02204
    beq s0, t0, hv_check_pk             # 1154 0x02208
    lui t0, 0x1                         # 1155 0x0220c
    addi t0, t0, 64                     # 1156 0x02210
    lui t1, 0x1                         # 1157 0x02214
    addi t1, t1, 128                    # 1158 0x02218
    ld t2, 0(t0)                        # 1159 0x0221c
    sd t2, 0(t1)                        # 1160 0x02220
    ld t2, 8(t0)                        # 1161 0x02224
    sd t2, 8(t1)                        # 1162 0x02228
    ld t2, 16(t0)                       # 1163 0x0222c
    sd t2, 16(t1)                       # 1164 0x02230
    ld t2, 24(t0)                       # 1165 0x02234
    sd t2, 24(t1)                       # 1166 0x02238
    addi s0, s0, 1                      # 1167 0x0223c
    jal zero, hv_layer_loop             # 1168 0x02240
hv_check_pk:
    jal ra, hout_nodem                  # 1169 0x02244
    slli t0, a2, 61                     # 1170 0x02248
    or a1, a1, t0                       # 1171 0x0224c
    ld t1, 32(zero)                     # 1172 0x02250
    ld t2, 40(zero)                     # 1173 0x02254
    bne a0, t1, hv_fail                 # 1174 0x02258
    bne a1, t2, hv_fail                 # 1175 0x0225c
    addi a0, zero, 0                    # 1176 0x02260
    jal zero, hv_exit                   # 1177 0x02264
hv_fail:
    addi a0, zero, 1                    # 1178 0x02268
hv_exit:
    ld ra, 0(sp)                        # 1179 0x0226c
    ld s0, 8(sp)                        # 1180 0x02270
    ld s1, 16(sp)                       # 1181 0x02274
    ld s2, 24(sp)                       # 1182 0x02278
    ld s3, 32(sp)                       # 1183 0x0227c
    ld s4, 40(sp)                       # 1184 0x02280
    ld s5, 48(sp)                       # 1185 0x02284
    ld s6, 56(sp)                       # 1186 0x02288
    ld s7, 64(sp)                       # 1187 0x0228c
    ld s8, 72(sp)                       # 1188 0x02290
    ld s9, 80(sp)                       # 1189 0x02294
    ld s10, 88(sp)                      # 1190 0x02298
    addi sp, sp, 112                    # 1191 0x0229c
    jalr zero, 0(ra)                    # 1192 0x022a0
gc_hook:
    lui t0, 0x1                         # 1193 0x022a4
    ld t1, 96(t0)                       # 1194 0x022a8
    srli t2, t1, 48                     # 1195 0x022ac
    slli t1, t1, 16                     # 1196 0x022b0
    srli t1, t1, 16                     # 1197 0x022b4
    sd t1, 96(t0)                       # 1198 0x022b8
    lui t3, 0x3                         # 1199 0x022bc
    ld t1, 1536(t3)                     # 1200 0x022c0
    or t1, t1, t2                       # 1201 0x022c4
    sd t1, 1536(t3)                     # 1202 0x022c8
    jal zero, check_hmsg                # 1203 0x022cc
gc_cstub:
    addi t0, zero, 41                   # 1204 0x022d0
    bne s2, t0, us_m_uncarried          # 1205 0x022d4
    addi s5, zero, 16                   # 1206 0x022d8
    jal zero, us_m_carried              # 1207 0x022dc
