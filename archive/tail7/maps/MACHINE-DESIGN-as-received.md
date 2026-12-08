# M0: Tail7 machine design

Produced by Opus 5.5; kept as produced, not compiled in Lean.

`M` = `PARENT/submission/ShrincsGolfCandidate/Bgs4/Machine`, `B` = `.../Bgs4`. Tags: **[F]** fact with location, **[J]** judgment.

## 1 · Toolchain

- [F] An image is `code : List (BitVec 32)` fetched from `0x1000`, plus `data` at the top of memory, where `sp` starts (`ShrincsGolf/Riscv.lean:20-27,155-160`; `Programs.lean:46-53`). The images are literal word lists with no assembler DSL (`M/Images.lean:20,69,350`), produced by an external assembler that is not in the tree (`BuildTreeDefs.lean:7-9`). Routines are slices `(signCode.drop n).take k`, labelled in the generated `M/AutoLayout.lean` (e.g. `:477-481`).
- [F] `CodeAt image pc code` means `code` is a prefix of `image.code` at `pc` (`M/Rv.lean:797-799`). Its witnesses are `CodeAt.of_take … rfl` (`M/Base.lean:395-400`). Admission, `image_sizes` and `algorithm_bytes` are proved by `decide +kernel` (`M/Images.lean:596-611`).
- [F] A spec is a `SimRun image s ideal maxSteps Post`: a CPS query-lockstep relation (`Base.lean:235-243`). It is composed with `of_steps/of_hash/bind/steps_then/then_steps` (`:256-366`) and closed into `ExecSim` by `SimRun.halt` (`:369-389`). Blocks use kernel-checked symbolic execution (`shrincs_block`, `RvTactic.lean:103`). Frames are `RegsPreserved` (`Base.lean:1571`), `MemEqOutside` (`:1631`) and `HighMemEqOutside` (`BuildTreeDefs.lean:441`).
- [F] "Relocatable" means this: `symRun` runs once on the slice at `0x1000`, and `symRun_reloc` moves the result to any base with `CodeAt`, provided every word is `pcIndep` (no AUIPC, JALR, ECALL, or JAL with rd ≠ x0) (`Base.lean:446-456,620-644`). ECALL, call and return each have a one-step lemma: `SimRun.of_hash` (`:276`), `Steps.of_ret` (`:677`), `Steps.of_jal_ra_code` (`BgsTree.lean:259`).
- [F] The model spec (`Base.lean:2217-2230`), quoted in full:
```
theorem houtRed_merkle_spec {image : Image} {base : Word}
    (hcode : CodeAt image base houtRedCode) (s : MachineState) (hpc : s.pc = base) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 56#64) :
    ∃ t : MachineState, Steps image s 15 18 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a)) ∧
      RegsPreserved houtRedClob s t ∧ (∀ a, t.getMem a = s.getMem a)
```
- [F] Reuse across images:
  - Leaf routines quantify over the image through `CodeAt`: `hout_red`, `read_sig_node`, `write_sig_node`, `run_chain` in Base, and CodebookHelpers, UnrankWots, GammaSelect and SigMem.
  - `ht_build_tree` and its parts quantify over the bundle `HtBuildTreeLayout image base rcBase wsnBase hrBase cs` (`BuildTreeDefs.lean:79-122`). That bundle carries the 13-word cache hook when `cs = 13`, and the call and branch words as `Steps` facts.
  - Every composite and `_start` proof is stated for the concrete `signImage`/`verifyImage`. For example, `htBuildL3Cache_spec` is `SimRun signImage …` (`BuildL3Cache.lean:818-833`) and `htVerTree_spec` is `SimRun verifyImage …` (`VerTree.lean:2709`).
- [J] No cheap transfer lemma exists: `SimRun` quantifies the image inside its continuation, so it does not move to an image that differs in one word. Files stated for `signImage`/`verifyImage` must be re-elaborated; that is mechanical when no PC moves (§5).

## 2 · The top-tree cache in the signer

- [F] The cache lives at `ADDR_L3_CACHE = 0x80000` (`Images.lean:642`). Slot `(h, idx)` sits at `0x80000 + 32·(2^(9−h) + idx)`, where `h` is the height above the leaves (`BuildL3Cache.lean:36-37`). Each slot holds three dwords: `nodeLo0`, `nodeLo1`, `nodeHiBit` (`BuildTreeSub.lean:255-258`).
- [F] Each slot holds the reduced node `merkleNodeOf ans`, not the raw answer. The invariant is `SubtreeCacheAt`/`L3CacheAt` (`BuildL3Cache.lean:157-167`), and a `.leaf` above height 0 is `False`.
- [F] The builder is `ht_build_tree` with `cs = 13`. Its hook writes the slot when a subtree completes (`hbtCacheWrite_spec`, `BuildTreeSub.lean:271-286`). The top spec is `htBuildL3Cache_spec` (`BuildL3Cache.lean:818-844`): it simulates `buildL3CacheM`, and its Post includes `L3CacheAt t tr`, `t.getReg .x2 = s.getReg .x2`, return to `ra`, and `HighMemEqOutside (htBuildL3CacheMem sp)`.
- [F] Readers: `L3CacheAt.leftChild/rightChild` (`:201-219`) and `authPath_slot` (`:281-284`). `start_spec` reads `0x80068`/`0x80048` (the `lo1` words of slots (8,1) and (8,0)) into `ADDR_TC0/TC1` (`SignStart.lean:688-746`). The root slot (9,0) is never read.
- [F] The `wireH` height field is `h−1` (`Scheme.lean:537-541`), which places the SPEC's nodes at these slots:

| node | slot | lo0 / lo1 |
|---|---|---|
| kl / kr (read) | (5,14) / (5,15) | `0x803C0/8`, `0x803E0/8` |
| s6 (read) | (6,6) | `0x801C0/8` |
| s7 (read) | (7,2) | `0x800C0/8` |
| xL (read) | (8,0) | `0x80040/8` |
| handle p (write) | (6,7) | `0x801E0/8` |
| parent q (write) | (7,3) | `0x800E0/8` |
| xR (write) | (8,1) | `0x80060/8` |

- [J] The hi dword never needs a write: `merkleNodeOf a < 2^128` (pattern of `SignStart.lean:292-302`), so `nodeHiBit` is 0 before and after.

## 3 · Node hash and reduction

- [F] No standalone node-hash routine exists. The merge in `ht_build_tree` and the auth level in `ht_ver_tree` are embedded in their loops. The tree word is taken from register `s2` (`VerTree.lean:47-70`, rel 112-113).
- [F] `wireH L t i h l r` is a single block (`Wire.lean:221-233`): `w0 = packHdr0 0 2 L i (h%32) 0 hiMask` (`:123-130`), `w1 = t`, `w2..5 = lo0/lo1` of the left and right child, and `w6,w7 = 0`.
- [F] Reduction is `hout_red` with `a0 = 56` (spec above), or inline using the register form `merkleNodeOf_regs` (`Base.lean:2093-2097`): `lo0 = w0`, `lo1 = ((w1≪8)≫8) | ((w2 % 132)≪56)`.
- [J] Search headers (hiMask is 0): F1 `0x50073200`, F2 `0x60033200`, F3 `0x70013200` (`lui`+`addi`); root `0x80003200` (bit 31 set: build with shifts). Three persistent buffers at `0x1000/0x1040/0x1080` sit inside the scratch `start_spec` already allows (`SignStart.lean:748-750`); per frame only `w1` (F1) or `w4,w5` (F2, F3) change.
- [J] Inline the reduction rather than call `hout_red`: the call clashes with HASH's `a0`, and its pc-relative offset differs between sign and keygen. Inline, `match_search` is relocatable and shared.
- [J] The test needs no `remu`: bits 99..105 of `merkleNodeOf y` are bits 35..41 of `y.w1`.

## 4 · The search routine `match_search` (94 words)

Inputs: L3 cache in memory. Out: `a0 = 0` found, with the three slots written; `a0 = 1` at the cap. Clobbers `t0-t6`, `a0-a7`; preserves `sp`, `ra`, `s*`. Memory written: `[0x1000,0x10C0)`, HOUT, and the three slots.
```
 0 lui t0,0x80; lui a7,1                      # cache base; B1=0x1000 (B2=+64, B3=+128)
 2 ld t1..t4 ← 0x3c0,0x3c8,0x3e0,0x3e8(t0); sd → 16,24,32,40(a7)         # kl,kr → B1 w2..5
10 ld/sd s6 → 80,88(a7); 14 ld/sd s7 → 144,152(a7); 18 ld a6,0x48(t0)    # xL.lo1
19 sd zero → 48,56,72,112,120,136,176,184(a7)                             # w6,w7; w1 of B2,B3
27 lui/addi/sd H1→0(a7); H2→64(a7); H3→128(a7)
36 li a3,0; lui a4,3 (cap 12288); li a5,132; li t0,0; li a1,64; addi a2,a7,0x200
42 loop: sd a3,8(a7); mv a0,a7; ecall                 # a = H(wireH 3 c 7 5 kl kr)
45 ld t1,0(a2); ld t2,8(a2); ld t5,16(a2); remu t5,t5,a5; slli/srli t2,8; slli t5,56; or t2,t2,t5
53 sd t1,96(a7); sd t2,104(a7); addi a0,a7,64; ecall  # b = H(wireH 3 0 3 6 s6 p)
57 (same reduction → t3,t4); sd 160,168(a7); addi a0,a7,128; ecall   # y = H(wireH 3 0 1 7 s7 q)
69 ld t5,8(a2); xor t6,t5,a6; srli t6,35; andi t6,127; beqz t6,found
74 addi a3,a3,1; bltu a3,a4,loop; li a0,1; ret
78 found: ld t6,16(a2); remu; slli/srli t5,8; slli t6,56; or t5,t5,t6; ld t6,0(a2)
85 lui a0,0x80; sd t1,0x1e0; sd t2,0x1e8; sd t3,0xe0; sd t4,0xe8; sd t6,0x60; sd t5,0x68 (a0)
92 li a0,0; ret
```
- [J] Each trial is 34 instructions and about 427 cycles (3 × 130 HASH + 2 `remu`). The worst case is about 418k steps and 5.3M cycles, negligible against `2^36` (`sign_steps_lt`/`sign_cycles_lt`, `SignProof.lean:249-251`, have to be re-decided).
- [J] Loop invariant, in words: at `loop` with counter `c` and `n = 12288 − c` trials left,
  - the buffers hold their constant words (headers; B1 `w2..5 = kl,kr`; B2 `w2,3 = s6`; B3 `w2,3 = s7`; `w6,w7 = 0`; `w1` of B2 and B3 = 0);
  - `a6 = nodeLo1 xL`; `a4,a5,a1,a2,t0,a7` hold their constants;
  - `L3CacheAt s tr`;
  - memory equals the entry state outside the written ranges.
- [J] Spec, generic like `houtRed_merkle_spec`:
```
matchSearch_spec {image base} (hcode : CodeAt image base matchSearchCode) tr s (hpc) (hc : L3CacheAt s tr) :
  SimRun image s (matchSearch tr) SEARCH_MAX
    (fun t r c => t.pc = s.getReg .x1 &&& ~~~1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside searchMem s t ∧ c.steps ≤ … ∧ c.cycles ≤ … ∧
      match r with | none => t.getReg .x10 = 1 ∧ L3CacheAt t tr
                   | some tr' => t.getReg .x10 = 0 ∧ L3CacheAt t tr')
```
  The inner theorem is by induction on `n` against `matchLoop … n c`, using `hashInput_eq_mkQuery` (`Base.lean:1348`) plus the 8-word `mkQuery_congr` pattern (`SignStart.lean:562-575`) for each frame.
- [J] Effort: 1,100–1,900 lines (ratio 12-20 lines per instruction for loops with HASH), plus 300–500 for slot accessors, the update lemma, and the f7/hiMask/xor lemmas.

## 5 · Signer

- [F] The place: sign word 44 at `0x10b0` is `jal ra, ht_build_tree` (`0x63c010ef`). It is the only cache-build call; the other call to `ht_build_tree`, at `0x1560`, is a merged layer. It returns to `0x10b4` (postL3), which reads the cache's (8,0)/(8,1) slots (`SignStart.lean:626-746`). After the build, the start Post needs only `x2` from the registers (`SignStart.lean:842-865`).
- [J] Trampoline, with no existing word moved. Word 44 becomes `jal ra, W`, with `W = 0x32a8` (end of code, `SG_PC_gs_ret = 0x32a4`):
  `W: jal ra,ht_build_tree; jal ra,match_search; bnez a0,+8; jal x0,0x10b4; jal x0,sign_fail(0x1180)`.
  On failure it reuses `signFail_spec` (`SignHMsg.lean:339-341`): 2 steps to an ECALL with `x10 = 1`. A re-layout would move every PC literal in about 20k lines of proof.
- [J] Proof plan:
  - **Re-elaborated unchanged** against `signImage7` (scripted copy and rename, about 20.3k lines): `codeAt_*_sign` (`Base.lean:730-851`), `htBuildTreeLayout_sign` (`BuildTreeDefs.lean:340-412`), BgsTree, BgsOwner*, BgsMerkleReduce, BuildOneLeaf, BuildL3Leaf, SigPack and every Sign* file except SignStart and SignProof. Only `codeAt_c44` (`SignStart.lean:284`) sees the changed word.
  - **Generalized once**: `BuildL3Cache.lean`, with `signImage → image`, `htBuildTreeLayout_sign → L`, `SG_PC_ht_build_tree → base` (≈25 sites: `:317-334,360-553`). The result serves both sign and keygen.
  - **Re-proved**:
    - `start_spec` (`SignStart.lean:365`), with `signStartIdeal7 = PRF; buildL3CacheM; matchSearch` and two exits;
    - `sign_execSim_fuel` (`SignProof.lean:104`), adding the `none` exit before `loop_core`;
    - `sign_eval_fuel` / `sign_output_of` and the four Certificate theorems (`:214-351`).
  - **Untouched**: every generic routine in §1. `loop_core` and `ht_spec` take any `l3Cache` (`SignProof.lean:105`).
- [F] Size: `SignRel`, `FinalGen` and `sign_eval_fuel` use `readBuffer … 80 S_BYTES` with `S_BYTES = 2888` (`SignProof.lean:72-99,214-251`; `Params.lean:30`). The packer writes 2,888 bytes (`SigPack.lean:1853-1995`). `readOutput` reads `sizes.signature` bytes (`Programs.lean:58`).
- [J] Keep the 2,888-byte relation internally, and add one lemma: `readBuffer s 80 2887` is the low `8·2887` bits of `readBuffer s 80 2888` (via `readBuffer_getLsbD`, `Base.lean:1291`).

## 6 · Keygen

- [F] The transitive set for the cache builder: `ht_build_tree` cs=13 (253 words, `AutoLayout.lean:477`), `run_chain` (40), `hout_red` (15), `write_sig_node` (7), `hbt_pad_leaf` (40+1, `BuildTreeDefs.lean:68,117-122`). Total 356 words. All their specs are layout- or `CodeAt`-generic. The parent's Bgs4 keygen sets the same arguments (`Images.lean:21-22`: x9=3, x18=0, x19=9, x20=−1, x26=22, x27=42, `HT_PARAMS[3].N = 416` at `0x2dd0`).
- [J] **K1 (recommended).** A new image: glue (46 words) + the 356 words above + `match_search` (94) = 496 words, about **1,984 B**.
  - Glue: prelude, `jal ht_build_tree`, `jal match_search`, `bnez a0,fail`, root frame from (8,0)/(8,1) in HBUF, HASH, copy `HOUT[0..16)` to `32`, halt (`a0 = 0`). `fail`: halt with `a0 = 1`.
  - Proof: a layout instance (~80 lines, copied from `:340-412`), the generalized BuildL3Cache (shared), and glue plus output/comp/calls/termination modelled on `BuildTree.lean:363-587`. Total 600–1,100 lines.
- [J] **K2.** Call the compact keygen's recursion (`CompactKeygenBgs4/Refinement.lean:1414`, image-concrete, at `0x1030`) for the five subtrees, then the build's four top merges (the ideal charges them before the `c = 0` trial), the search and the root. About 340 words (~620 B smaller), but it costs a copy of Refinement (1,806 lines), a decomposition of `buildL3CacheM`, and 1,300–2,000 new lines. A only breaks ties, so defer it.
- [J] Expected A ≈ 1,984 + 11,463 (sign + 99 words) + 8,963 (verify + 55) ≈ **22,410 B**.

## 7 · Verifier

- [F] `ht_ver_tree` climbs `x19 = height` levels. `vtHashed 3 h = h`; merged layers stop at `h−1` (`VerTree.lean:2636-2642`; loop rel 72-125). `htVerTree_spec` is generic in `height` (1 ≤ height < 32) and takes `auth.length = height` (`:2682-2721`).
- [J] Therefore a call with `x19 = 8` and the first 8 siblings returns the on-path height-8 child in HOUT, and none of the loop proofs inside VerTree change.
- [F] The place: verify word 352 at `0x1580` is the only `jal ra, ht_ver_tree` (`0x57d000ef`). `gp = l`, `s0 = ab`, `s2 = tree`, `s4 = leaf` are preserved by the routine (`VerHtLoop.lean:127`; `VerTree.lean:108-109`). Words 353..356 then loop over the layers, and TP 357 needs `HoutAt t topRoot` (`VerHtLoop.lean:130-136`).
- [J] Word 352 becomes `jal ra, VW`, with `VW = 0x2994`, 55 words:
```
li t0,3; beq gp,t0,top; jal x0,ht_ver_tree               # layers 0..2: tail call, ra = TP353
top: addi s3,s3,-1; jal ra,ht_ver_tree                    # 8 levels
addi a0,s0,8; jal ra,read_sig_node; mv a3,a4; mv t5,a5; mv t6,a6   # sib = NARR[ab+8]
li a0,56; jal ra,hout_red                                 # cur = merkleNodeOf child
li t1,127; slli t1,35; and t2,a5,t1; not t1; and t5,t5,t1; or t5,t5,t2   # copy7 on lo1 bits 35..41
lui t1,1; srli t0,s4,8; andi t2,t0,1; order cur/sib' into w2..5; hiMask   # as rel 86-101
nodeIdx=(leaf>>9)<<16 | 0x3200 | 8<<28 | hiMask<<40; sd w0; sd s2,8; sd zero,48/56
li t0,0; mv a0,t1; li a1,64; addi a2,t1,0x200; ecall; jal x0,0x1584
```
- [F] Bits 99..105 of a node sit in `nodeLo1` bits 35..41 (`Node = BitVec 129`, `Params.lean:476-482`).
- [J] Cycles: the top layer saves one bound level of 197 (`VerTree.lean:131-132`) and adds about 202; the three merged layers add +3 each. Net about +14 against `VERIFY_CYCLES_MAX = 569,000` (`VerifyProof.lean:1419`). Raise the bound by ≤ 100 only if the composed bound overflows; there is 8,300 left to 577,400.
- [J] Blocks are unchanged (still 9 hashes on layer 3), so the count stays 2,367 ≤ ⌊4121·2887/5024⌋ = 2,368.
- [J] Proof plan:
  - **Replay** VerTree, SigUnpack, BgsVerify, VerHtLoopPre and the verify witnesses (≈12.9k lines). `codeAt_verifyTop` (`VerTree.lean:3008`) covers word 352, so it must be split into `[0,352)` and `[353,370)`; every `CodeAt.sub codeAt_verifyTop k n` uses one side.
  - **New**: `vwTail_spec` (30–60 lines), `vwTop_spec` (400–800).
  - **Re-proved**: `verHtLoop_spec` / `verHt_spec` / `htLoopMax_four` (`VerHtLoop.lean:120,712,716`, +250–500 lines).
- [F] Places that assume 2,888 input bytes: `initialState_verify_eq/_sel/_wotsZero/_pc/_sp/_sigBytes/_pk/_msg` (`VerifyProof.lean:277-423`, `Bytes S_BYTES` inputs), `SigBytesAt` (`SigCodec.lean:46`), and the top theorems over `Images.submission` (`VerifyProof.lean:1570-1653`).
- [J] How 2,887 bytes plus a zero byte is established: `inputBuffers` writes the signature last (`Programs.lean:40-42`). `writeBytesAsWords` writes 8-byte chunks (`riscv/.../Basic.lean:365-370`), and the last chunk has 7 bytes, so `bytesToWordLE` pads byte 7 with 0 (`Word.lean:218-226`). Hence `SigBytesAt s0 (zeroExtend s)` holds for 2,888 bytes, and the pad-bit check passes. Keep every downstream lemma at 2,888 and swap only the initial-state lemmas (+250–500 lines).

## 8 · Images and assembly

- [J] New `Tail7.Images` (three literal code lists, `sizes7 := ⟨2887⟩`, same layout, `submission7`, `signature_bytes`, `image_sizes`, `algorithm_bytes`, `admission` by `decide +kernel`); `AutoLayout7` (labels and `CodeAt` for `W`, `match_search`, `VW` and the keygen layout); `claim.json` `{"S":2887,"C":577400,"A":≈22410}`; `Solution.lean` modelled on the parent's (`submission/Solution.lean:8-34`).
- [F] Places where the size is baked in and must be generalized:
  - `bgs4Sizes` (`Params.lean:38`);
  - `verify_blocks_le` / `verify_cycles_limit` (`:469-472`, `S_BYTES`, `C_LIMIT`);
  - `signIdeal`/`verifyIdeal`/`idealProgram` (`Scheme.lean:713,762,781`);
  - `OutputRefines`/`CompRefines` over `submission` (`BudgetsInfra.lean:53-63`);
  - the `submission`-level theorems in SignProof, VerifyProof and BuildTree.
- [J] Keep `S_BYTES = 2888` as the wire length.
- [J] Assembly: hand-encode the four fragments (≈200 words) and check them with the decoder (`Riscv.decodeInstruction`), with `CH/rv/listing.py` as a second check.

## 9 · Packages (hand-written lines; replay is scripted)

| # | Package | Lines | Needs |
|---|---|---|---|
| 1 | M-asm: freeze 4 fragments + image lists | 150–300 | P0 frame constants |
| 2 | M-search (§4) | 1,400–2,400 | 1, P0 |
| 3 | M-cache: BuildL3Cache generalized + sign/keygen layouts | 250–450 (+943 copied) | 1 |
| 4 | M-sign: replay + `start_spec7` + SignProof7 | 600–1,200 (+20.3k copied) | 1-3 |
| 5 | M-keygen K1 | 600–1,100 | 2, 3 |
| 6 | M-verify: replay + VW specs + VerHtLoop7 + VerifyProof7 | 1,000–2,000 (+12.9k copied) | 1 |
| 7 | M-images/M-final: Images7, refines wrappers, cycles/blocks/termination, Solution | 400–900 | all |

Total hand-written: **4,400–8,350 lines**; about 34k lines are re-elaborated mechanically.

The machine proof requires the following properties of P0:
- `signIdeal7`: PRF, then `buildL3CacheM`, then `matchSearch`; failure returns `none`; the output is `encodeSig` truncated to 2,887 bytes.
- The updated tree keeps the build's (stale) root answer, so slot (9,0) stays valid without a query.
- `matchLoop` issues F1, F2, F3 per trial, with the children as `merkleNodeOf` of the raw answers.
- `verifyHtLoop7`'s top branch is `authClimbM` over `auth.take 8`, then one step on `[copy7 auth[8] (merkleNodeOf top8)]`; the rest is the parent's flow on `zeroExtend s`.

**Risks.**
1. A mismatch between the ideal and machine query orders requires a new proof for package 2.
2. Replay at scale: about 34k lines re-checked on the VM. Slices crossing sign word 44 or verify word 352 must be redirected, and the copies risk name clashes. The replay depends on comparing the generated copies with the parent.
3. The `match_search` induction and the cache-update lemma (`L3CacheAt` for the tree with three answers replaced along the (8,1)→(7,3)→(6,7) path). This is the only new loop proof with HASH; most of the estimate's spread is here.
