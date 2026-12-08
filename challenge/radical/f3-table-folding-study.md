**1. Ranked reductions**

**CHECKED.** The baseline is exactly **227,936 bytes: 200,000 of counts and 27,936 of split prefixes**. The proposed layout is the **79,488-byte** design. It removes **148,448 table bytes** and changes just two existing instructions, both loads. The smallest design checked here is **46,408 bytes**, but it needs three separate proof changes: folded addressing, subword loads, and a different split search.

**CHECKED.** The ranking below is by table bytes, including descriptors, row padding, and stored prefixes. Each row is a complete layout. The cycle column is the maximum **additional cycles on the same accepted input**, in layer order 0–3, for the instruction sequences specified below. Rejection adds zero cycles in every design. These are counts in the contest machine model, not hardware timing measurements. **ESTIMATE.** The last column estimates lines edited or added in `DenseAt.lean` / `DenseEvalProof.lean`; it excludes generated files, `Base.lean`, `WotsEvalProof.lean`, and new mathematical lemmas.

| Rank | Layout | Bytes by layer, 0–3: CHECKED | Total: CHECKED | Extra cycles by layer: CHECKED | Lean lines: ESTIMATE |
|---:|---|---|---:|---|---|
| 1 | Folded rows, 32-bit low rows, split checkpoint every 8 | 10,112 / 10,328 / 12,440 / 13,528 | **46,408** | 5,577 / 6,073 / 7,109 / 9,891 | 200–310 / 420–650 |
| 2 | Folded rows, 32-bit low rows | 15,152 / 16,040 / 18,920 / 20,712 | **70,824** | 5,131 / 5,642 / 6,671 / 9,449 | 155–235 / 200–320 |
| 3 | **Folded rows, all loads 64-bit** | 17,120 / 17,768 / 21,032 / 23,568 | **79,488** | 3,744 / 4,120 / 4,864 / 6,928 | 105–165 / 145–235 |
| 4 | Triangular rows with a row descriptor and a zero check | 27,872 / 28,440 / 34,056 / 38,368 | **128,736** | 2,808 / 3,090 / 3,648 / 5,196 | 85–140 / 115–190 |
| 5 | Store exactly the column intervals the old routine reads | 30,160 / 31,272 / 36,960 / 40,808 | **139,200** | 1,874 / 2,062 / 2,434 / 3,466 | 80–130 / 100–175 |
| 6 | Rectangular rows, 32-bit low rows | 34,496 / 35,544 / 42,768 / 46,448 | **159,256** | 3,261 / 3,584 / 4,241 / 5,987 | 110–180 / 145–235 |
| 7 | Overlap unused columns with a shorter constant stride | 40,792 / 42,864 / 48,840 / 50,664 | **183,160** | **0 / 0 / 0 / 0** | 65–115 / 60–115 |
| 8 | Drop rows 0 and 1; compute row 1 | 42,800 / 42,696 / 51,480 / 57,248 | **194,224** | 2,012 / 2,224 / 2,632 / 3,736 | 55–100 / 75–140 |
| 9 | Original counts; split checkpoint every 8 | 44,488 / 44,208 / 53,808 / 60,952 | **203,456** | 423 / 428 / 425 / 423 | 45–90 / 240–400 |
| 10 | Drop only row 0 and the last prefix | 46,160 / 46,304 / 55,880 / 62,688 | **211,032** | **0 / 0 / 0 / 0** | 30–65 / 20–55 |
| 11 | Drop only the last prefix | 49,528 / 49,920 / 60,288 / 68,136 | **227,872** | **0 / 0 / 0 / 0** | 15–35 / 2–12 |

**CHECKED: what the routine actually reads.** Write \(h=w-1\), and let \(k=u-u_0\). The relevant instructions are the binary search and predecessor load, divisor load, and digit loop.

| Layer | \(a,b\) | \(U\) | \(u_0..u_1\); logical \(m\) | Divisor columns in row \(b\) |
|---:|---|---:|---|---|
| 0 | 11, 12 | 420 | 26..385; 360 | 61..420 |
| 1 | 11, 11 | 451 | 43..451; 409 | 43..451 |
| 2 | 10, 11 | 550 | 38..500; 463 | 88..550 |
| 3 | 10, 10 | 680 | 167..680; 514 | 167..680 |

- **CHECKED.** Rejection reads neither lookup table. On acceptance, binary search loads `H[mid].high`, and loads `.low` only on a high-word tie. Since `lo < hi` when it probes, `mid < hi ≤ m-1`. After search it reads both words of `H[k-1]` only if `k>0`. **No path loads `H[m-1]`.** Keep `m` logical for the ordinary search; shortening the stored list does not mean decrementing the field at `+76`.
- **CHECKED.** The only row-\(b\) count load is `n(b,s-u)`. At a half of length \(n\) and starting sum \(T\), the digit loop visits rows \(i=n-1,n-2,\ldots,1\). The left half uses \((n,T)=(a,u)\); the right uses \((b,s-u)\). At a position with remaining sum \(t\) and selected digit \(d_*\), the loads are exactly \(j=t,t-1,\ldots,t-d_*\), inclusive. The last digit is stored directly. **Row 0 is never loaded; row 1 is.**
- **CHECKED.** For fixed \(n,T,i\), the union over ranks of those columns is the inclusive interval
  \[
  [\,\max(0,T-(n-i)h),\ \min(T,(i+1)h)\,].
  \]
  The lower endpoint is what can remain after the preceding digits and the selected digit; the upper endpoint is the largest sum before trying digit zero. All intervening sums are attainable because bounded digits realize every sum up to their total capacity. Across both halves and all splits in these four layers, row \(1\le i\le b\) therefore needs
  \[
  J_i=[\,\max(0,s-(L-i)h),\ \min(U,(i+1)h)\,],
  \]
  with row \(b\) supplied by the divisor load. In particular, storing only \(j\le ih\) **without changing the reader is wrong**: it can probe as far as \(ih+h\).

**CHECKED: exact implementations costed in the ranking.** All ordinary split layouts below omit the terminal prefix. For the descriptor designs, `CB` is field `+48`, `D` is field `+64`, and \(V_i=CB+Di\). At the digit load, the existing code already has `t1=V_i`, `t4=V_i+8*j`. At the divisor load it has `t1=V_b+8*j`, `a6=j`. These are useful *virtual* pointers: an existing multiply, add, or `addi t4,t4,-8` can stay exactly where it is.

- **CHECKED: #3, folding.** Use a 32-byte descriptor and store only \(0\le j\le\lfloor ih/2\rfloor\) for each \(1\le i\le b\). Test \(j>ih\) first; otherwise read column \(\min(j,ih-j)\). Complementing every digit, \(x\mapsto h-x\), proves the two counts equal. The full assembly is in part 2. The divisor costs 8 extra cycles; a supported digit probe costs 8 extra and an above-support probe costs 4 extra.
- **CHECKED: #4, triangle only.** Use `D=16`. At `V_i-16` store `V_i+8*i*h`; at `V_i-8` store `R_i-V_i`, where `R_i` is the physical beginning of row \(i\). Store \(ih+1\) words: \(U=bh\) on all four layers, so the bound `min(U,i*h)` never clips. Replace the probe load by `jal zero,P`. At `P` execute `ld t6,-16(t1); bltu t6,t4,Z; ld t6,-8(t1); add t6,t6,t4; ld t6,0(t6); jal zero,dn_test`. `Z` is `addi t6,zero,0; jal zero,dn_test`. Replace the divisor load by `jal zero,B`; `B` is `slli t6,a6,3; sub t6,t1,t6; ld t5,-8(t6); add t5,t5,t1; ld t5,0(t5); jal zero,dn_counted`. The extra costs are 6 at the divisor and 6/4 per supported/unsupported probe.
- **CHECKED: #5, read intervals.** Use `D=8`; the word at `V_i-8` is `R_i-V_i-8*min(J_i)`, where `R_i` addresses the first stored column. Emit every value in \(J_i\), **including the zeros**. Use the two readers for #4 but remove its first `ld; bltu` and the zero path. That costs 6 extra at the divisor and 4 per probe. The extra proof obligation is the lower endpoint of \(J_i\), not just `j ≤ denseU l`.
- **CHECKED: #2 and #6, narrow rows.** The existing count bound is stronger than the suggested \(w^i\): `cnt w (i+1) j ≤ w^i`. The strict inequality `cnt < w^i` is false at `(i,j)=(0,0)`. Using the stronger lemma, rows `1..c` can use `lwu`, with \(c=(7,6,6,6)\). Round **each** physical row up to eight bytes. For #2 use #3's directory; for #6 use `D=8`, a single forward bias, and all `U+1` columns in rows `1..b`. For a narrow row put \(2^{63}+2R_i\) in place of \(R_i\) when forming either address bias. The resulting address register `t6` is tagged. Replace the final probe `ld; jal` on each data path by `blt t6,zero,N; ld t6,0(t6); jal zero,dn_test`; `N` is `slli t6,t6,1; srli t6,t6,2; lwu t6,0(t6); jal zero,dn_test`. This produces `R_i+4*j` after removing the tag, or the corresponding reflected address. The divisor is always wide. This adds 1 cycle per wide data load and 3 per narrow one over the corresponding untagged reader.
- **CHECKED: #7, the zero-instruction alternative.** Here \(m=Lh-s+1\). Set stride to `8*m` and field `+48` to `B-8*m`, where `B` is the first physical count byte. Emit a flat buffer of `(b-1)*m+U+1` words. Put each needed `(i,j)` at word `(i-1)*m+j`; fill unclaimed words with zero. This works even when `j ≥ m`: \(\max J_i < m+\min J_{i+1}\), so no two required intervals overlap. **Do not** generate this by truncating each row at `m` columns. The assembly and its cycle bounds are identical to the original.
- **CHECKED: #8 and #10, dropping rows.** For #10 set `+48` one original stride before physical row 1. No instruction changes. For #8 keep the original stride `ST`; put one header word just before physical row 2 and set `CB=row2-2*ST`. The header contains `CB+ST+8*w`. Only the probe load changes, to `jal zero,P`. The reader is `addi t6,a5,-1; beq t6,zero,One; ld t6,0(t4); jal zero,dn_test`. `One` is `add t6,t1,t2; ld t6,-8(t6); sltu t6,t4,t6; jal zero,dn_test`. It returns exactly `[j<w]`. The original divisor load stays in place. This costs 4 extra per ordinary probe, 6 per row-1 probe.
- **CHECKED: #11.** Emit `sh.H[:-1]`; change no address calculation, instruction, or logical search length. This saves exactly 64 bytes across the four layers.

**CHECKED: #9, sparse prefixes.** Raw 8-byte differences do **not** work. The largest consecutive increments have bit lengths **106, 105, 105, 106**. An increment is the *product* `n(a,u)*n(b,s-u)`, as splitPrefix_eq_add states. A workable sparse version stores `H[7], H[15], …` through the penultimate group end. Put `G=ceil(m/8)` in the search-length field **for this version**. The logical last group end is `C=layerCount`. The four physical split tables are **704, 816, 912, 1,024 bytes**.

**CHECKED.** Here is the precise instruction accounting for that option. Run the old binary search and predecessor subtraction on groups; at `dn_split` insert `slli a4,a4,3` before adding `u0`. Starting there, test successive bins against the residual rank. For each bin, use old assembly lines 97–101 for the right count in `t5`. The left lookup is `mul t6,a5,t2; add t6,t0,t6; slli a0,a4,3; add t6,t6,a0; ld t6,0(t6)`. The cycle count uses only `mul`, whose four-cycle charge is explicit in WotsEvalProof.lean:61. This is the exact product sequence, with `x=t6`, `y=t5`, `A=a3`, `B=a0`, `C=t1`; `lo d,s` expands to `slli d,s,32; srli d,d,32`:

```text
lo A,x; srli x,x,32; lo B,y; srli y,y,32
mul C,A,B; mul A,A,y; mul B,B,x; mul x,x,y
srli y,C,32; add A,A,B; add A,A,y; srli B,A,32; add x,x,B
slli A,A,32; lo C,C; or C,C,A
```

**CHECKED.** The product is now `t6:t1`. Execute `bltu t4,t6,found; bne t4,t6,skip; bltu t3,t1,found`. At `skip`: `sltu t5,t3,t1; sub t3,t3,t1; sub t4,t4,t6; sub t4,t4,t5; addi a4,a4,1; addi a6,a6,-1; jal zero,scan`. At `found`, repeat the right lookup to recover the divisor and continue at the original division counter. The bracket guarantees a hit within eight bins, including the short final group.

**CHECKED: #1, combining the reductions.** Use #2's half reader and #9's group search. Both rows read in the group scan, \(a\) and \(b\), are wide, and both sums are supported. Replace **each** rectangular scan lookup, including the divisor reload, by this ten-cycle lookup. `I,J,Y` are `a7,a6,t5` for the right and `a5,a4,t6` for the left; use distinct local labels per expansion:

```text
slli t1,I,5; add t1,t0,t1; slli Y,J,3; add Y,t1,Y
ld a0,-24(t1); bltu a0,Y,mirror
ld a0,-16(t1); add Y,a0,Y; jal zero,load
mirror: ld a0,-8(t1); sub Y,a0,Y; jal zero,load
load:   ld Y,0(Y)
```

**CHECKED: derivation of the maxima.** There are \(L-2\) probed positions. On a particular tuple the number of probes is \(L-2+s-\text{lastLeft}-\text{lastRight}\). Both last digits can be zero; that attains the maximum and makes every probe supported. For the narrow cases, at most \(2c+\min(s,2ch)\) probes fall in narrow rows, also attainable with both last digits zero. The sparse-search calculation splits the rank range at each prefix and at the high-word comparison boundaries of the prefixes and the residual products. It counts both search paths on each interval. For #1 it also maximizes the digit-loop cost over the ranks in each interval by fixed-sum digit DP; simply adding the independent maxima would overstate the result.

**ESTIMATE: which Lean changes the line estimates cover.** The estimates cover the following definitions and proofs:

| Designs | `DenseAt.lean` | `DenseEvalProof.lean` |
|---|---|---|
| All that omit the terminal prefix | `DenseAt`, `denseSplit_end`, `splitAddr_bounds`, `denseLayer_facts`, `denseSplitBlock_window`, split half of `denseAt_writeBytesAsWords_denseData` | `denseSplitBase_props`, the load hypotheses in `dn_bs_loop` and `dn_back`. Ordinary `dn_S2`, `dn_S4`, `dn_B7` still implement the same loads. |
| All that change counts | `denseCount_end`, `countAddr_bounds`, count half of `DenseAt.of_getMem_eq`, `denseCountBlock_window`, count half of `denseAt_writeBytesAsWords_denseData`. For a biased base (#7, #8, #10), separate the physical start used by `denseLayerOff` and `denseCountBase_ge` from the machine field. | Count-address instances in `dn_probe_loop`, `dn_pos_loop`, `dn_half`, `dn_mid`; `rowF_8` where the stride changes. The generic instruction lemmas `dn_H0`, `dn_P2`, `dn_Q2`, `dn_T` can stay for the descriptor designs. |
| #1–#6 with a directory | Add descriptor bounds/window lemmas; for variable-length rows add a prefix-length counterpart to `DenseList.flatMap_range_window`. #1, #2, #6 also need an aligned lemma for the containing word and its subword. | Reblock `dnSymQ1`/`dnIndepQ1` and the divisor reader `dnSymB8b`/`dnIndepB8b`; replace `dn_Q1`, `dn_B8b`. Update `dnCode`, `ret_align`, the loop costs, `dn_mid`, `dn_back`, `DnPost`, `dn_main`. For folding, add one count-symmetry lemma using `cnt_eq_card`. |
| #5, #7 | State the count window only on \(J_i\). | Strengthen `dn_pos_loop`/`dn_probe_loop` with the residual lower bound; seed it in `dn_mid`/`dn_half`. #7 needs no new instruction-block proof. |
| #8, #10 | Separate the physical row number from `i`; #8 also needs the header word. | #8 replaces `dn_Q1` and uses `cnt_one`; its divisor block is unchanged. #10 keeps both load blocks and the old costs. |
| #1, #9, sparse search | Change `denseSplitBlock_window` to group-end prefixes, including the strict bound on the last stored group. | `rowF_9`, `dn_bs_loop`, `dn_back`, `dn_mid`, and new scan/product blocks and scan invariant. The generic midpoint comparison and 128-bit predecessor subtraction can be reused. Inline insertion requires updating subsequent `dnBlk` indices. |

**2. Folded 64-bit layout**

**ESTIMATE.** The proposed layout is **#3: folded 64-bit rows, no row 0, no terminal prefix**. The reason to stop there is specific: the next 8,664 bytes saved by #2 require proving which half of an aligned memory word `lwu` returns. The next large split saving requires a new search invariant. #3 keeps the existing binary search, division, probe decrement, digit stores, and **every old instruction index**. The build time has not been measured on this export.

**CHECKED.** The layout is **51,616 count bytes plus 27,872 split bytes**. The routine grows from 131 to 157 RV64IM instructions, or 104 bytes. The net saving in raw code plus tables is **148,344 bytes**. With the same 4,096-byte stack room and the 1,200 legacy bytes used by `Base.lean`, the new table range is `[0xfeb4d0,0xffeb50)` with zero pad. The additional four-call cycle budget is **19,656**, leaving about **26,344** of the stated 46,000 slack. The updated accepted bounds including the entry jump are **7,473 / 8,125 / 9,421 / 13,039**; the reject bound stays 47.

**CHECKED: table specification.** Within each layer, write `b` consecutive 32-byte descriptors, then the payload rows `1..b`, then the first `m-1` split prefixes in the original format. All words are little-endian. For row \(i\), put \(z=i(w-1)\), \(f_i=1+\lfloor z/2\rfloor\), \(V=CB+32i\), and \(R=CB+32b+8\sum_{k=1}^{i-1}f_k\). Its descriptor is:

| Address | 64-bit value | Purpose |
|---|---|---|
| `V-32` | `V+8*z` | Last supported virtual pointer |
| `V-24` | `V+8*(z//2)` | Last virtual pointer on the direct side |
| `V-16` | `R-V` | Add to the virtual pointer for a direct load |
| `V-8` | `R+V+8*z` | Subtract the virtual pointer for a reflected load |

**CHECKED.** At `R+8*j`, store `n(i,j)` for `0 ≤ j < f_i`. Field `+48` points to the first descriptor, `+64` contains **32**, and `+56` points to the first split prefix. The four `(count_base,split_base)` pairs are `(0xfeb4d0,0xfee140)`, `(0xfef7b0,0xff2398)`, `(0xff3d18,0xff7260)`, `(0xff8f40,0xffcb40)`.

**CHECKED: replacement routine.** The interpreter checked this instruction sequence against the original in **3,512** comparisons, including both sides of every internal split boundary, rejection, and tuples attaining the cycle maxima. A separate check covered all **22,895** `(layer,i,j)` with `1 ≤ i ≤ b`, `0 ≤ j ≤ U` through the descriptor reader. These were in-memory checks, not a Lean compilation.

```asm
dense_eval:
    lui   t0, 0x1
    ld    t3, 64(t0)
    ld    t4, 72(t0)
    slli  t4, t4, 6
    srli  t4, t4, 6
    ld    t1, 80(t0)
    ld    t2, 88(t0)
    addi  t5, zero, 35
    remu  t1, t1, t5
    remu  t2, t2, t5
    slli  t2, t2, 4
    add   t1, t1, t2
    remu  t1, t1, t5
    slli  t1, t1, 58
    or    t4, t4, t1
    sltiu t1, t3, 1
    addi  t3, t3, -1
    sub   t4, t4, t1
    lui   t0, 0x1000
    addi  t0, t0, -1200
    slli  t1, a0, 7
    add   t0, t0, t1
    ld    t1, 40(t0)
    bltu  t4, t1, dn_inrange
    bne   t4, t1, dn_fail
    ld    t2, 32(t0)
    bgeu  t3, t2, dn_fail
dn_inrange:
    ld    t5, 88(t0)
    addi  t6, zero, 1
    sll   t6, t6, t5
    addi  t6, t6, -1
    and   t6, t3, t6
    beq   a1, zero, dn_rank
    bne   t6, a2, dn_fail
dn_rank:
    addi  a1, t6, 0
    srl   t3, t3, t5
    addi  t1, zero, 64
    sub   t1, t1, t5
    sll   t2, t4, t1
    or    t3, t3, t2
    srl   t4, t4, t5
    ld    a3, 56(t0)
    lwu   a5, 76(t0)
    addi  a4, zero, 0
    addi  a5, a5, -1
dn_bs:
    bgeu  a4, a5, dn_bs_done
    add   t1, a4, a5
    srli  t1, t1, 1
    slli  t2, t1, 4
    add   t2, a3, t2
    ld    t5, 8(t2)
    bltu  t4, t5, dn_bs_lt
    bne   t4, t5, dn_bs_ge
    ld    t5, 0(t2)
    bltu  t3, t5, dn_bs_lt
dn_bs_ge:
    addi  a4, t1, 1
    jal   zero, dn_bs
dn_bs_lt:
    addi  a5, t1, 0
    jal   zero, dn_bs
dn_bs_done:
    beq   a4, zero, dn_split
    slli  t2, a4, 4
    add   t2, a3, t2
    ld    t5, -16(t2)
    ld    t6, -8(t2)
    sltu  t1, t3, t5
    sub   t3, t3, t5
    sub   t4, t4, t6
    sub   t4, t4, t1
dn_split:
    lwu   t1, 72(t0)
    add   a4, a4, t1
    ld    a6, 80(t0)
    sub   a6, a6, a4
    ld    a7, 16(t0)
    srli  a5, a7, 1
    sub   a7, a7, a5
    ld    t2, 64(t0)           # descriptor stride = 32
    ld    t0, 48(t0)           # CB
    mul   t1, a7, t2
    add   t1, t0, t1
    slli  t5, a6, 3
    add   t1, t1, t5           # V_b + 8*(s-u)
    jal   zero, dn_bcount      # replaces the divisor ld, word 81
dn_counted:
    addi  t1, zero, 64
dn_div:
    srli  t6, t3, 63
    slli  t3, t3, 1
    slli  t4, t4, 1
    or    t4, t4, t6
    bltu  t4, t5, dn_div_next
    sub   t4, t4, t5
    ori   t3, t3, 1
dn_div_next:
    addi  t1, t1, -1
    bne   t1, zero, dn_div
    slli  a0, a7, 32
    or    a0, a0, a6
    addi  a6, t4, 0
    addi  a3, t3, 0
    lui   a7, 0x1
    addi  a7, a7, 1280
    jal   t3, dn_half
    addi  a3, a6, 0
    slli  a4, a0, 32
    srli  a4, a4, 32
    srli  a5, a0, 32
    jal   t3, dn_half
    addi  a0, zero, 1
    jalr  zero, 0(ra)
dn_fail:
    addi  a0, zero, 0
    addi  a1, zero, 0
    jalr  zero, 0(ra)
dn_half:
    addi  a5, a5, -1
    mul   t1, a5, t2
    add   t1, t0, t1           # V_i
dn_pos:
    beq   a5, zero, dn_last
    slli  t4, a4, 3
    add   t4, t1, t4
    addi  t5, zero, 0
dn_probe:
    jal   zero, dn_pcount      # replaces the probe ld, word 116
dn_test:
    bltu  a3, t6, dn_take
    sub   a3, a3, t6
    addi  t5, t5, 1
    addi  t4, t4, -8
    jal   zero, dn_probe
dn_take:
    sd    t5, 0(a7)
    addi  a7, a7, 8
    sub   a4, a4, t5
    sub   t1, t1, t2
    addi  a5, a5, -1
    jal   zero, dn_pos
dn_last:
    sd    a4, 0(a7)
    addi  a7, a7, 8
    jalr  zero, 0(t3)

# Divisor: its input column is already known to be supported.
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
```

**CHECKED: functional patch to tables.py.** Descriptor values contain absolute addresses, so the generator must determine layer sizes **before** emitting descriptors. The check evaluated the patched `layout()` in memory with independently computed layer objects. `cols` below remains the logical column bound plus one; it is not a physical row length.

```diff
--- a/asm/tables.py
+++ b/asm/tables.py
@@ -30,26 +30,39 @@
 
 
-def layer_tables(sh):
-    counts = b"".join(sh.n(i, j).to_bytes(8, "little") for i in range(sh.b + 1) for j in range(sh.U + 1))
-    splits = b"".join(h.to_bytes(16, "little") for h in sh.H)
-    return counts, splits
+def layer_tables(sh, cb):
+    desc, body = bytearray(), bytearray()
+    for i in range(1, sh.b + 1):
+        z = i * (sh.w - 1)
+        v = cb + 32 * i
+        r = cb + 32 * sh.b + len(body)
+        for x in (v + 8*z, v + 8*(z//2), r - v, r + v + 8*z):
+            desc.extend(x.to_bytes(8, "little"))
+        for j in range(z//2 + 1):
+            body.extend(sh.n(i, j).to_bytes(8, "little"))
+    return bytes(desc + body), b"".join(x.to_bytes(16, "little") for x in sh.H[:-1])
 
 
 def layout():
-    blocks, tables = [], b""
+    blocks, size = [], 0
     for l, sh in enumerate(D.LAYERS):
-        c, s = layer_tables(sh)
-        blocks.append(dict(layer=l, count_off=len(tables), count_bytes=len(c), split_off=len(tables) + len(c),
-                           split_bytes=len(s), rows=sh.b + 1, cols=sh.U + 1, stride=8 * (sh.U + 1), u0=sh.u0,
+        nc = 32*sh.b + 8*sum(i*(sh.w-1)//2 + 1 for i in range(1, sh.b+1))
+        ns = 16*(sh.m-1)
+        blocks.append(dict(layer=l, count_off=size, count_bytes=nc, split_off=size + nc,
+                           split_bytes=ns, rows=sh.b, cols=sh.U + 1, stride=32, u0=sh.u0,
                            u1=sh.u1, m=sh.m, a=sh.a, b=sh.b, L=sh.L, w=sh.w, s=sh.s, P=sh.P, TC=sh.T * sh.C))
-        tables += c + s
-    PAD = (-(len(tables) + STACK_ROOM + LEGACY_BYTES)) % 16      # keeps the data a multiple of 16 bytes
-    total = len(tables) + PAD + STACK_ROOM + LEGACY_BYTES
+        size += nc + ns
+    PAD = (-(size + STACK_ROOM + LEGACY_BYTES)) % 16
+    total = size + PAD + STACK_ROOM + LEGACY_BYTES
     assert total % 16 == 0, total
     base = 16 * ((MEM - total) // 16)
-    assert base + total == MEM and base + len(tables) + PAD + STACK_ROOM == LEGACY_BASE
-    for b in blocks:
+    assert base + total == MEM and base + size + PAD + STACK_ROOM == LEGACY_BASE
+    parts = []
+    for b, sh in zip(blocks, D.LAYERS):
         b["count_base"] = base + b["count_off"]
         b["split_base"] = base + b["split_off"]
+        c, s = layer_tables(sh, b["count_base"])
+        assert (len(c), len(s)) == (b["count_bytes"], b["split_bytes"])
+        parts.extend((c, s))
+    tables = b"".join(parts)
     lay = dict(pad=PAD, data_base=base, data_bytes=total, tables_lo=base, tables_hi=base + len(tables), tables_bytes=len(tables),
                pad_lo=base + len(tables), stack_lo=base + len(tables) + PAD, stack_hi=LEGACY_BASE,
@@ -60,5 +73,5 @@
 # legacy layer row fields (dword index in the 128-byte row) taken over by the dense decoder
 ROW_FIELDS = {4: "T*C low word", 5: "T*C high word", 6: "count table base address", 7: "split table base address",
-              8: "count row stride (bytes)", 9: "u0 (low 32 bits) | m << 32", 10: "S (target sum)",
+              8: "count descriptor stride (bytes)", 9: "u0 (low 32 bits) | m << 32", 10: "S (target sum)",
               11: "P (dense label width)"}
 
@@ -106,6 +119,6 @@
           f"{lay['stack_hi']:#x}), legacy [{LEGACY_BASE:#x}, {MEM:#x})")
     for b in lay["layers"]:
-        print(f"layer {b['layer']}: counts {b['rows']} x {b['cols']} at {b['count_base']:#x} (stride {b['stride']}), "
-              f"splits u = {b['u0']}..{b['u1']} ({b['m']}) at {b['split_base']:#x}; {b['count_bytes'] + b['split_bytes']} B")
+        print(f"layer {b['layer']}: {b['count_bytes']} count bytes at {b['count_base']:#x}, "
+              f"{b['m']-1} stored prefixes at {b['split_base']:#x}")
     print(f"{len(changes)} legacy dwords patched")
     print("TABLES DONE")
```

**CHECKED layout; ESTIMATE uncompiled Lean source: replacement memory predicate.** Keep the public name `DenseAt` so callers and frame lemmas retain their interfaces. The predicate asserts only physical reads. It makes no claim about memory at the virtual probe pointer.

```lean
def foldCols (l : Fin 4) (i : Nat) : Nat :=
  i * (htW l - 1) / 2 + 1

def foldRowAddr (l : Fin 4) (i : Nat) : Nat :=
  denseCountBase l + 32 * denseB l +
    8 * (((List.range (i - 1)).map (fun k => foldCols l (k + 1))).sum)

def denseWordAt (s : MachineState) (p v : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 v

def DenseAt (s : MachineState) : Prop :=
  ∀ l : Fin 4,
    (∀ i : Nat, 1 ≤ i → i ≤ denseB l →
      let z := i * (htW l - 1)
      let v := denseCountBase l + 32 * i
      let r := foldRowAddr l i
      denseWordAt s (v - 32) (v + 8 * z) ∧
      denseWordAt s (v - 24) (v + 8 * (z / 2)) ∧
      denseWordAt s (v - 16) (r - v) ∧
      denseWordAt s (v - 8)  (r + v + 8 * z) ∧
      (∀ j : Nat, j < foldCols l i →
        denseWordAt s (r + 8 * j) (cnt (htW l) i j))) ∧
    (∀ u : Nat, splitLo l ≤ u → u < splitHi l →
      let p := denseSplitBase l + 16 * (u - splitLo l)
      denseWordAt s p (splitPrefix l u) ∧
      denseWordAt s (p + 8) (splitPrefix l u / 2 ^ 64))
```

**3. Risks**

- **CHECKED: the loader is the main layout dependency.** DenseAt.lean:212 assumes every `flatMap` piece has the same length; line 332 uses that assumption twice. Keep the fixed-length lemma for descriptor records and individual words. Add one variable-row lemma whose offset is the **sum of preceding row lengths**. Preserve the variable-list boundary at line 354. The file records 54–130 seconds per theorem when a decision procedure sees a closed table length at line 277.
- **CHECKED: the current probe proof asserts a physical load.** DenseEvalProof.lean:610 requires `getMem A = N`; line 1024 fixes both the rectangular pointer and the exact cost. Give the replacement `dn_Q1` the descriptor pointer in `x6` and `1 ≤ i`. Prove its zero case with `cnt_eq_zero_of_lt`, and its reflected case by the digit-complement bijection on `cnt_eq_card`. The useful replacement probe bound is `st ≤ 14*(dd-d)+10`. The failed-probe decrement at line 640 can stay as written.
- **CHECKED: do not rewrite the divider.** The rectangular divisor address is assembled at DenseEvalProof.lean:1734 and treated as physical at line 2052. Keep generic `dn_B8a`, instantiate its stride with 32, and replace `dn_B8b`. `hDv0` at line 2031 already rules out an unsupported divisor column. The new reader also clobbers `x31`; it must appear in that block's clobber set. The divide-loop invariant itself is unchanged.
- **CHECKED: distinguish logical bounds from physical bounds.** DenseEvalProof.lean:827 already proves `mid < hi`. Line 2190 obtains the terminal bracket from `splitPrefix_hi`, not memory. Line 2249 loads the predecessor. Those are the three facts needed to remove the terminal word pair without changing search behavior.
- **CHECKED: the generated artifacts and cost theorem must agree.** The length `131` is embedded at DenseEvalProof.lean:115 and line 1985. The old lower address is literal at Base.lean:1476, and field 8 is defined as the rectangular stride at Base.lean:2430. Regenerate both images' code and labels, the Lean `Images` table definitions and block lengths, and the patched legacy fields. Update WotsEvalProof.lean:73 to `701 + 12*denseSearchDepth l + 20*(htL l-2) + 14*htTargetSum l` for accepted cycles.
- **CHECKED: verification limit.** This export lacks the imported `Images`/`AutoLayout` sources, `dense_ref.py`, `params.py`, and the Lean project build files. The generator docstring also still says 230,264 table bytes and 848 legacy bytes; Base.lean:1442 and the four computed rectangles identify the layout actually under review. No replacement proof was compiled.
