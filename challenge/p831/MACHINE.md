# 2,831-byte pilot: RV64IM images and proof interfaces

**S = 2,831; A = 19,976 bytes.** The verifier's full path uses **2,322 compressions**. The component cycle bound to prove is **549,263**, leaving **16,937** below 566,200. The images exist; the cycle and refinement statements below are proof obligations, not certificates or measured contest profiles.

| Image | Accepted words | Words added | Pilot code bytes | Data bytes | Ranked bytes |
|---|---:|---:|---:|---:|---:|
| Keygen | 429 | 51 | 1,920 | 0 | 1,920 |
| Sign | 2,350 | 49 | 9,596 | 1,040 | 10,636 |
| Verify | 1,580 | 15 | 6,380 | 1,040 | 7,420 |
| Total | 4,359 | 115 | 17,896 | 2,080 | **19,976** |

The extra 460 bytes are all instructions. Fifteen old words are replaced (1 KG, 2 SG, 12 VF). No old instruction moves. Only four old routine bodies differ: `kg_start`, `sg_start`, `vf_start`, `ht_verify`. The additions are limited by using the existing top heap in both producers, retaining the Wide codec in both consumers of its layout, and reusing the verifier's now-vacant early multiplication block for the late product.

**Program images.** PilotImages.lean provides the three runnable images and `PilotImages.submission`; PilotLayout.lean contains the four replacement whole-routine lists and slices of the new blocks. [pilot.lst](machine/pilot.lst) pairs every changed or appended assembly instruction with its **PC and encoded word**, including both relocations of the shared search and the old words at replacement sites. [routines.lst](machine/routines.lst) gives **all** instructions of each affected routine, including the unchanged multiply, join, return and HALT paths; branch operands there are destination PCs. The assembly sources are [keygen.S](machine/keygen.S), [sign.S](machine/sign.S), [search.S](machine/search.S), [commit.S](machine/commit.S) and [verify.S](machine/verify.S).

From the workspace root:

```sh
python3 work/machine/build.py --check
PYTHONDONTWRITEBYTECODE=1 python3 work/machine/check.py --sha-sign
```

`build.py` regenerates the two Lean modules and the listings without a cross toolchain; `--bin-dir DIR` also writes the three little-endian code streams and the single RODATA payload. The builder pins the accepted words **and data by digest** and reads the old symbols from the layout files. Nothing under `M167_2832`, in `Solution.lean`, or in the accepted claim needs to be overwritten to use these artifacts.

## Reading the accepted machine

In Machine/, `ImagesData.lean` concatenates private literal lists of `BitVec 32` for keygen and verify, and lists of `Byte` for RODATA; `ImagesSign.lean` does the same for sign code. Some chunks are themselves concatenations. `Images.lean` attributes the images to `build_m167_2832.py`; that producer and an original assembly source are **not in this checkout**. This file pairs code/data as `Riscv.Image`, dispatches by program, declares layout/sizes, and proves the old byte sizes, data bases and admission. The accepted sizes are 1,716 / 10,440 / 7,360 bytes in KG/SG/VF order, total 19,516. Ranked size is `4 * code.length + data.length` per image, even when the same words or data occur in two images.

`LayoutKeygen.lean` declares common data addresses, KG PCs, and shared `CODE_*` word lists. `LayoutVerify.lean` and `LayoutSign.lean` declare their own entry/loop PCs, add their unique lists and certify their copies of shared ones. `AutoLayout.lean` imports these tables. These are the checked-in boundaries, not symbols resolved by the VM. Changing a layout list alone does not change the executable image; there is no separate layout generator in the checkout. In `Rv.CodeAt`, `pc ≥ 0x1000`, `pc % 4 = 0`, the end does not wrap, and the list is a prefix of `image.code.drop ((pc-0x1000)/4)`. The layout witnesses use kernel decisions on `drop/take`. `RvPath`, `RvTactic`, and `Base` turn such slices into ordinary `Steps`, then compose `SimRun` at oracle calls. No ELF header, symbol table, alignment gap or proof metadata is ranked. Code fetch is separate from data memory: a store to data address 0x1000 does not modify the entry instruction.

**ABI.** The machine starts at PC 0x1000 with zero registers except `sp=x2=dataBase`; fresh zero memory is overlaid with data and the program's typed inputs. `ra=x1`, `jal ra` sets it to PC+4, and `ret` jumps to `ra & ~1`. The accepted `MemPreds.callerClob` is ra, t0–t6 (x5–7, x28–31), a0–a7 (x10–17); sp and s0–s11 (x8–9, x18–27) are preserved by ordinary ABI subroutines. The three entry programs terminate with ECALL, rather than returning to a caller. `t0=0` requests HASH with (a0=input, a1=byte count, a2=output); pointers must be 8-aligned and the positive count a multiple of 64. It returns 32 bytes in memory, preserving all registers. `t0=1` requests HALT: a0=0 succeeds, otherwise fails. Internal boolean/status conventions differ, particularly verify helpers' **1 for success**, 0 for failure. A one-block HASH costs 130 cycles, an ordinary instruction or HALT one, RV64M multiply/divide/remainder four. Count calls separately from 64-byte blocks.

**Data layout.** Addresses are hex, intervals half open. Multiword values are little endian. `MemEqOutside` speaks about `getMem` word addresses; for byte loops give the exact byte effect as well as the enclosing aligned word range.

| Data | Users and meaning |
|---|---|
| 0000–0020, 0020–0030, 0030–0050 | SK (PRF half first, seed at 0010), PK (two raw u64), message. KG receives SK, SG receives SK/message, VF receives PK/message/signature. |
| 0050–0b5f; scratch byte 0b5f | 2,831-byte external signature. Wide view [0050,0b60). This one extra byte is normal private RAM below 1000. No input length register; wrong-length byte strings are excluded at the typed boundary, not padded by the VM. |
| 1000–1040; 1040–1060; 1600–1780 | One-block frame, raw digest, six-block WOTS-leaf workspace. The merge and projection routines below need only the first two. |
| 1060–1070; 1070–1090; 1090–10e0 | R97 in two words, four HT counters (8-byte stride), then five two-limb quotients (16-byte stride): top at 1090/1098; auth0 for layers 0..3 at 10a0, 10b0, 10c0, 10d0. The quotient in SG is full; the top quotient unpacked by VF is zero-holed. |
| 10e0–1240 | Decoded message fields: POS, four leaf indices, **message residue r at 1108 = POS+40**; UINIT at 1110, leaves 1120, component-tree indices 1180, BGS ranks 11e0. The accepted decoder already saves r (`DigestInMem.carry`). It is distinct from the signature's R97 and all WOTS carries. |
| 1240, 1260, 1320; 1340–1358; 1360–1378 | BGS digits, WOTS digits, MID128 scratch. AUTH_TOP is three words for the opposite half (written only on a successful late range check in pilot VF); AUTH0 is the bottom sibling for the current layer. |
| 1380–13b0; 13c0 | SG target table: remainders for L,Y at +0,+8; their quotient pairs at +16,+24 and +32,+40. Then sign-state scratch at 13c0. |
| 1800–1960; 1a00–1fa8; 2000–3560 | Wide codec: 44 u32 limbs in u64 slots, 181 mixed-radix digits, 171 node slots (32-byte stride). Slots 0..4 step1, 5..133 normal chains, 134..170 Merkle. HT Merkle starts by layer at slots 138,147,156,164. SG `ParsedSigInMem` describes the values; VF `SigInMem` also carries `Encodable`. |
| 10000, 28000, 40000 | DP0 A/B and cumulative tables. Pilot keeps the WOTS shapes, Barrett reciprocals, and all table setup/lookup code. |
| 50000–58000 | Entire L3 heap in **both** KG and SG. Not used by VF. |
| 58000,5a000,5c000,5c200,5c400,5c600,5c800; 60000,61000 | Accepted SG BGS rows/top/current/edge and auth/chain scratch, then two memo bitmaps. None is search workspace. No lower searches, 62000 cache or retry allocation in this pilot. |
| fffbf0–1000000 | SG/VF RODATA, 1,040 bytes each. `RodataAt` covers HT metadata (+000), HMSG constants (+200; T at +230), BGS (+240), shape tables (+260), SMALL head (+3c0). Their sp starts at fffbf0 and grows down. KG has no data segment; its initial sp is 1000000. |

The Wide encoding consists of 2,565 bytes of node low bits, 65 bytes of quotient low bits, 28 bytes of R/middle fields, and 174 bytes of SMALL. Byte 2565 is the **first** byte of the first quotient. SMALL begins at Wide offset 2658 and compact offset 2657. Unpacking must still reject SMALL ≥ the product of its radices.

## Ordinary heap, selected heap and final key

`build_l3_heap` is byte-identical in both old and new programs. KG calls it at 1548, SG at 1828. The accepted ABI is a0=1 (compute raw root) or 0 (heap only), seed at 0010, aligned sp with 100100 ≤ sp ≤ 1000000. It saves ra,s0–s5 in a 64-byte frame. s0 holds the flag; s1 is leaf index then height, s2 count, s3 live limit then parent index, s4 is 50000, s5 destination slot in the reduction. `L3HeapLeaves.bl3LeafLoop_spec` constructs slots 512..1023 (416 live, 96 pad), costing 392,128 blocks / 389,568 calls. `L3HeapLevels.bl3LvlLoop_spec` builds eight levels with 510 one-block joins. `L3HeapProof.buildL3Heap_spec` returns to ra with `L3HeapInMem hp ∧ L3HeapInMerkle hp`; with flag 1 it also places the **raw** final digest in HOUT. Its clobbers are `callerClob` and `bl3Range sp = [1000,1060), [1600,1780), [50000,58000), [sp−256,sp)`. No root lives in heap slot 1.

For height k=0..8 and index j the slot is `2^(9−k)+j`; its address is `50000 + 32*slot`. `NodeAt` consists of u64 at +0,+8,+16 (bit 128); +24 is not part of the node. All these Merkle labels are below M=167·2¹²⁰, so the third word is zero. Replacing low 15 bits by XOR cannot change the high base-2¹²⁰ digit.

| Height,index | Slot | Address | Role |
|---|---:|---:|---|
| 6,6 | 14 | 501c0 | unchanged first left operand |
| 6,7 | 15 | 501e0 | D, output label of [448,512); change only low u64 |
| 7,2 | 6 | 500c0 | unchanged second left operand |
| 7,3 | 7 | 500e0 | first candidate join P |
| 8,0 | 2 | 50040 | unchanged left half L |
| 8,1 | 3 | 50060 | right half Y, second candidate join |

Previously KG 1000 set a0=1, and 1004 called the builder. The root test at 1650 (SG 1930) skipped the final hash for a0-on-entry=0; otherwise the old KG block 1654..168c loaded both halves and called `hash_merge_m`. The original `keygen_execSim` proves unconditional success. There is **no old machine failure sentinel for a missing root**: `keygenIdeal` uses `pkOpt.getD 0`, proved unreachable with the true flag. The existing SG entry requests flag 0, where a missing root is *normal*. Do not conflate that with search exhaustion.

**New top-level dispatch.** Both 1004 sites jump without link to appended `build_search`. KG explicitly sets a0=0; SG already has 0. Both call the entire ordinary builder and return into `search`. No change to the builder's optional-root spec, its callers below the heap, or the `HtLeafCode` bundle. This avoids both doing a throwaway final query and interposing a different instruction into the shared, proved 91-word body.

**Search contract** (PCs are KG/SG). From `search` 16bc/34bc, given `L3HeapInMem s hp ∧ L3HeapInMerkle hp` for the just-built ordinary heap, simulate a stopped `Option (t × frozenHeap)` computation. A zero candidate is a **comparison of the two existing half-roots**: its two right-spine joins were already made by the ordinary builder. On a mismatch, try t=1..32767 in increasing order. For each, issue exactly:

```
P = merkleNodeOf (HASH (wireH 3 0 3 6 hp[14] (hp[15] XOR t)))
Y = merkleNodeOf (HASH (wireH 3 0 1 7 hp[6]  P))
```

Compare `Y & 255` with `L & 255`. The full node, not just its low byte, is retained on a hit. `hash_merge_m` at 105c/133c takes a0=packed header without the high-bit mask, a1=tree word, a2:a3:a4=left, a5:a6:a7=right. It adds the mask, writes the entire 64-byte frame (including zero padding) at HBUF, does ECALL, returns HOUT. `LeafHashSpecs.hashMergeM_spec`: 20 steps, 149 cycles, 1 block/1 call. `hout_nodem` at 1028/1308 takes the HOUT words, returns the reduced node in a0:a1:a2; `houtNodeM_spec`: 13 steps, 16 cycles, no memory write, no hash. Both preserve a5,a6,a7,t3–t6; both clobber only t0,t1,t2,a0,a1,a2 apart from the caller's JAL to ra. The first two headers are 0x60033200 and 0x70013200; a1=0, a4=a7=0. The accepted projection uses digest bits 0..119 and word 2 modulo 167, not a raw 128-bit truncation.

| Block | Entry → exit, registers and effect | Exact additional blocks/calls; cycles |
|---|---|---|
| `search` | t3=heap base, t6=L low byte; zero hit → `selected` with original heap. Otherwise t5=D.lo, t4=1 → `trial`. No write. | 0; 6 on zero hit, 8 to first nonzero trial |
| `trial` at 16dc/34dc | Invariant 1≤t4≤32767, all smaller t missed, heap still ordinary. P.lo/hi survive in a5/a6 across the second merge **and** projection; Y.lo/hi in a0/a1. Hit → `commit`; miss increments t4, loops iff t4 >> 15 = 0. | 2/2 each; hit 20 + 2(149+16) = 350, miss 23 + 2(149+16) = 353 |
| `commit` at 1740/353c | XOR t5 with t4. Five SDs write D.lo, P.lo/hi, Y.lo/hi. Return by fall-through to `selected` with `L3HeapInMem t frozen ∧ L3HeapInMerkle frozen`. All other slots, high-bit words and slot padding retain their old values. | 0; 6 |
| `exhausted` at 1738/3538 | t4=32768, t0=1, heap unchanged. KG sets a0=1 and jumps to existing ECALL 1024. SG jumps to 12bc (li t0,1; li a0,1; ECALL). | 0; 3 KG / 4 SG including HALT |
| KG `selected` at 1758 | t3=50000, a4=a7=0. Request raw `wireH 3 0 0 8 L Y` with the accepted `hash_merge_m`. Positive 64-bit header **0x0000000080003200** is built without RV64 LUI sign extension. Jump to 1008: original two LDs from HOUT, two SDs to 0020/0028, HALT 0. | 1/1; 10+149=159 to 1008, then 8 through HALT |
| SG `selected` at 3554 | Jump to 1008 with frozen heap; no raw root requested. | 0; 1 |

A proof-sized interface for the search itself (excluding both terminal continuations) is:

```text
SimRun image s (searchM hp) (8 + 89*32767 + 6) (fun u result c =>
  RegsPreserved callerClob s u ∧ c.blocks = 2*n ∧ c.calls = 2*n ∧
  match result with
  | none        => u.pc = exhausted ∧ L3HeapInMem u hp ∧ u.x5 = 1 ∧
                   n = 32767 ∧ c.cycles = 8 + 353*n
  | some (t,hf) => u.pc = selected ∧ L3HeapInMem u hf ∧ L3HeapInMerkle hf ∧
                   n = t ∧ c.cycles = (if t = 0 then 6 else 11 + 353*t))
```

Here n abbreviates the result-dependent trial count; include the word frame specified below, t3=heap base and a4=a7=0 on success in the formal postcondition. A nonzero miss takes 89 steps (23 local plus two 20+13-step call pairs); a nonzero hit including commit takes 92. The ideal first-winner computation supplies minimality. The ordinary build supplies the zero candidate from its own two observed answers; no assumption about a new answer at a repeated query is needed.

For subproofs stop *before* a terminal ECALL, then use the accepted `SimRun.halt` rule. The search/commit need no stack or new scratch. Register envelope is `callerClob`; the search can only write [1000,1060) plus word ranges [501e0,501e8), [500e0,500f0), [50060,50070) on a nonzero hit. Misses and exhaustion alter only hash scratch. The original SK, all saved registers, RODATA, DP/memo zero ranges, and heap padding survive. The selected ideal result can be expressed as outer `none` for exhaustion, or `some (hp, optionalRawRoot)`; the inner `none` means “not requested” in signing. On exhaustion the HALT sets `e.exit = .failure`; `Submission.run` returns `none` and does not read a key or signature. A *successful* raw hash of zero is a valid public key.

Write n for the number of **nonzero** trials executed (n=t on success, n=32767 on exhaustion), and b=1 for a successful KG final hash, else 0. The entire top work costs **392638+2n+b blocks, 390078+2n+b calls**; the failed run retains these charges. The worst KG success and exhaustion cost 458,173 and 458,172 blocks respectively. These are stopped exact counts, not claims about the moment bound.

## Signing and the byte splice

The existing SG setup at 1008..1054 uses `divmod_128_64` at 19f8 twice with (a0=low,a1=high,a2=83531); it returns quotient in a0/a1 and residue in a2. The inputs are heap slots 2 and 3 **after** the patch. In the trial loop s6/s7 hold the left/right residues: for lf3<256 the check at 1178 uses s7 and 1200 loads the right quotient; for lf3≥256 the check at 1180 uses s6 and 120c loads the left quotient. The selected quotient is copied to 1090/1098. At trial entry s0/s1 hold the 97-bit initial salt, s2 the draw index, s3 the cap, s4 the rejection count, s5 the table pointer. The setup cutpoint is `SignProof.sg_setup_mid` (1008→10d4, ≤130,000 ordinary cycles), whose result includes `TopTargetInMem` for its supplied heap. Ordinary H_msg salt, draw cap, memo gate, 20-attempt limit and WOTS work are unchanged.

`ht_sign` at 2d04 takes the BGS pair in a0..a5, seed/digest/DP and `L3HeapInMem`; `HtSignProof.htSign_spec` is quantified over the supplied heap. s4/s5/s6 are layer/tree/leaf in the layer loop. Top auth0 loads the leaf sibling at 2dac. On top WOTS success, 2fe0 calls `ht_leaf_skip` for the signing leaf's chains; 3000..3030 copies seven intermediate siblings to NARR starting at slot 164 (3480). At height k=1..7 their slots are `((512+lf3) >> k) XOR 1`. Thus a live leaf in 384..415 sees patched slot 15 at k=6, one in 256..383 sees patched slot 7 at k=7, and one in 0..255 gets patched slot 3 through the *opposite-half* quotient/residue. The layer-3 path does not rebuild the top tree through `ht_subtree`. `SgHtSignTail.hs_l3_auth_spec`, `htSignRange` (192-byte frame, up to 960 bytes including callees) and `SgLoopEnv` still apply. No lower-layer path, WOTS rank or authentication address changes.

The internal `pack_sig` at 3104 takes `ParsedSigInMem s p`, `RodataAt s` and its usual aligned sp (100080 ≤ sp ≤ RODATA_LO). It uses saved registers and an 80-byte frame; outgoing clobber is `callerClob`. Its `packSigRange sp` is [0050,0b60), [1800,1960), [1a00,1fa8), [sp−80,sp). `PackSigProof.packSig_spec_cond` costs ≤45,000 steps / ≤55,000 cycles with **zero** hashes even without an encodability hypothesis; for encodable p it writes exactly `encodeWide p`. Keep that unconditional termination property. Packer and unpacker both save ra,s0..s7. The pack proof splits 134 chain-like and 37 Merkle low fields in `SgPackSigR0`, the five quotient fields and R/middle in `SgPackSigFields`, and SMALL in `SgPackSigHorner` plus `PackSigProof.ps_store_limbs_spec`. `SgPackSigCommon` supplies the byte invariant and limb operations.

| New entry | Precondition / continuation | Postcondition and cost |
|---|---|---|
| SG 12c8 → `pack_compact` 3558 | Parsed success with the accepted packer preconditions. Non-linking hook; helper calls Wide pack, reaches `compact` 355c. | Falls through the accepted success path at 12cc, with `readBuffer t 80 2831 = delete2565 (encodeWide p)` if encodable. Same total memory/register envelope as `pack_sig`. From 3558 to 12cc: ≤46,069 steps, ≤56,069 cycles, 0 hashes; add 1 for the 12c8 hook and 3 for success/HALT. |
| `compact` 355c | [0050,0b60) contains W (any 2,832 bytes). t0 starts at 0a55, t1=end 0b5f. | 266 forward copies `[p] := [p+1]`, p=0a55..0b5e. Prefix intact, 0b5f is private and left alone. t0,t1,t2 only, no stack, 0 hashes, exactly 3+4·266+1=1,068 steps/cycles including jump to 12cc. |
| VF 1000 → `expand` 28b0 | Compact input C at 0050, ra=1004 (set by hook). No assumption about the extra byte at 0b5f. | 266 backward copies `[p] := [p−1]` for p=0b5f..0a56; then byte store 0 at 0a55. `readBuffer t 80 2832 = insertZero2565 C`. Clobbers t0,t1,t2; preserves ra/sp, RODATA, PK/message and DP zero ranges. No stack, 0 hashes, exactly 3+4·266+1+1=1,069 steps/cycles including tail jump to 1ccc. |
| Wide unpack 1ccc reached by tail jump | Original ra=1004, `readBuffer 80 2832` as above, `RodataAt`, sp aligned with 50000 ≤ sp ≤ RODATA_LO. Compose `VfUnpackSigProof.unpackSig_spec` unchanged. | Returns to 1004 with a0=0 iff Wide decode failed, else a0=1 and `SigInMem p`, with `p.authTopRem % 256 = 0`. Wide alone ≤34,000 steps / 49,000 cycles, 0 hashes. Its frame: [1060,10e0), [1800,3560), [sp−80,sp); `callerClob`. Hook+expand+Wide ≤35,070 steps / 50,070 cycles. |

The copy loops' word footprint is [0a50,0b60); their exact *byte* footprint starts at 0a55. A prefix/suffix induction on the copy direction suffices even at an unaligned hole: at each load the source is still the original byte. A shifted pointer would affect raw-field byte loads, the fixed start of SMALL and proofs of limb alignment and quotient offsets. Here every Wide loop keeps its PC, pointers and `readBuffer` theorem. On VF, `VfUnpackSigSmall` composes the limb/divmod loops and the terminal canonicality check, `R2` handles R/middle fields, `R0c` chain-like nodes, and `R0m1` Merkle/quotient fields. Their Wide bit offsets and `unpackSig_spec` are exactly the ones needed after expansion. Only 266 data bytes move; 267 positions are written by expansion including the hole. Signing temporarily writes a Wide object; the declared and returned object is exactly 2,831 bytes.

**Exact SG blocks by path.** On exhaustion only the top work is charged. After success add one salt PRF, one per actual message draw, and 573,470 per BGS attempt actually entered. For each visited layer add its accepted sibling cost (941,941,1130,0), one per WOTS draw, and on WOTS success its tree cost (933777,933777,577940,517). These are the accepted `BudgetsQueries.{BGS_SIGN_BLOCKS,htSibCost,htTreeCost}`, with **no** search inside the attempt loop. Add nothing for target division, packing or copying. An unreached signing *stage* costs zero in `Submission.honest`; a directly run signer that exhausts pays its full upfront cost.

## Verification: restore only when x exists

The VF entry calls the expander, then Wide unpack. On a successful parse, 1008..1060 builds and hashes the existing H_msg frame, 1064 checks it, 106c saves the accepted carry in s0, and 1074 calls `decode_hmsg_fields` (14a4), which writes r at 1108. The new **one-cycle, zero-hash** jump at 1078 goes straight to the accepted BGS call at 10d0. It does not range-check the zero-holed quotient. BGS at 2080 takes `SigInMem`, `DigestInMem`, RODATA and sp; returns its node pair in a0..a5. Its writes are [1000,1060), [1240,1260), [sp−144,sp). DP/cumulative setup saves the pair in s1..s6, then restores the six argument words. All these stages preserve the saved r and q0.

`ht_verify` at 2474 takes that pair, the unpacked signature, decoded digest and initialized tables. It saves ra,s0..s11 in a 160-byte frame, with pair slots at frame+104 and +128. In the climb: s0=layer, s1=its HT metadata pointer, s2=tree (0 at the top), s3=leaf, s4:s5:s6=current node, s7=climb length, s8=next NARR index, s9=shifting physical index, s10=child height. No early `NodeAt AUTH_TOP` is required. The `k=0` sibling and all lower/middle siblings still use the accepted branches. After the eighth join on layer 3, s4:s5:s6 is the **computed** half x, s9 is lf3/256 (0 or 1), and s10=8. Only this path executes 2760..2768. The two accepted pointer instructions set t0=1340; the changed jump takes it to 28d4. No index or child ordering is changed.

| Entry / extent | Requires | Ensures | Additional charges |
|---|---|---|---|
| `restore_byte` 28d4..28e8 | t0=1340, s4=x.lo; `DigestInMem.carry` gives 0≤r<83531 at 1108. | a1=r, t4=d=((99·(x−r)) mod 256), PC=107c. Clobber a1,t4,t5. | 6 steps / 9 cycles, 0 hashes |
| `restore_product` 107c..10cc | Above, `SigInMem.topRemLo/Hi` at 1090/1098, q0 mod 256=0, q0<132·2¹⁰⁴, `RodataAt.hmsgConsts`. | q=q0+d, y=Tq+r. If y<M, `NodeAt AUTH_TOP y`, PC=2788 with t0=AUTH_TOP. Otherwise PC=2870 (`hv_fail`) and **no store and no final hash**. Clobber t1..t6; t0,a1 and the current-node/index registers survive. | Good 20 steps / 29 cycles; bad 17 / 26; 0 hashes |
| Combined restore and last join | At 2768 the replaced instruction was already a one-cycle jump. On success 2788 decides parity of s9, reads the selected sibling, 27c4 shifts s9, 27e8 calls the accepted merge, 27ec the accepted projection. | Even joins (x,y); odd joins (y,x). HOUT still contains the **raw** digest after projection. 2868 sets a0=1; 2870 sets a0=0 on failure. Both use 2874 to unwind. | Increment over the accepted last full iteration ≤38 cycles, once; 1 block/1 call on the join, 0 on range failure. From `hv_mk_loop`, one top iteration ≤67+26 steps, ≤199+38 cycles including the restore. |
| `ht_verify` return / VF entry tail | Caller at 1134 tests the internal status. | Failure → 1164; success compares raw HOUT low 128 bits against [0020,0030), then HALT 0 iff equal. Returns from HT to ra with `callerClob` and restored sp. The program itself returns `some ()` only for acceptance. | No comparison/HALT hashes; ≤11 cycles for the accepted tail before the one-cycle terminal ECALL. |

There is **no extra stack** in either restore block. On success the exact new write range is [1340,1358); its words at +0,+8,+16 are y.lo,y.hi,0. `hvMkIterClob` must gain x28–31 for this one iteration; `hvClimbFinishClob` must include x30–31 as well. `hvLayerClob` already includes the temporaries. The full HT frame condition is the accepted [1000,1060), [1260,1318), [1360,1380), [1600,1780), [entrySp−272,entrySp), **plus** [1340,1358). This preserves `SigInMem` and `DigestInMem`, including the unmodified q0 and r. There is no need to restore the quotient in the signature or to overwrite its field in NARR/scratch.

**Arithmetic to formalize.** SUB and MUL wrap modulo 2⁶⁴, whose reduction mod 256 agrees with integer subtraction and multiplication; do not use truncated `Nat.sub` when x<r. Since 83531·99 ≡ 1 (mod 256), the added byte yields `y mod 256 = x mod 256`. The missing byte of q0 is zero, so OR with d is addition without carry into the next byte or limb. Since the exclusive bound 132·2¹⁰⁴ is itself a multiple of 256, q≤132·2¹⁰⁴−1 even for hostile encodable input. `authTopRem_fit` gives Tq+r<2¹²⁸. Instructions 1094..10ac use MUL, MULHU, MUL and unsigned addition carry:
`lo=qLo*T+r mod 2^64; hi=mulhu(qLo,T)+qHi*T+[lo<r]`.
The comparison `(hi >> 56) < 167` is therefore exactly y<M, **including rejection at equality**, before narrowing to a Merkle node. Use `VfCommonHelpers.u128_mul_add_merkle` with the restored quotient, and the arithmetic from `VfStartStages.authTopRem_fit`. The PC 10bc failure stub uses JAL x0 to the normal HT failure epilogue; an out-of-range short branch directly to 2870 would not fit RV's B immediate.

## Counts and termination ledger

* **KG.** `BL3_MAX_CYCLES = 512·(3120+(462+22·130)·42+17·130)+510·(62+130)+120+130 = 74,263,418`. It already bounds the false-flag call. Budget four entry/wrapper instructions, eight search setup, 353 per nonzero trial, six for commit, 159 for final hash/dispatch and eight for the accepted exit. **≤85,830,354 cycles** even with n=32767 (deliberately prices a hit like a miss). Exhaustion replaces commit/final/exit by three cycles. Steps ≤ cycles, hence fuel suffices.
* **SG.** The old residual bound is `130160 + SG_LOOP_MAX_CYCLES(2^26,0) + 55005`, with loop bound `250·2^26 + 20·1,680,000,000 = 50,377,216,000`. Add the ordinary heap bound above, ≤4 entry/call cycles, ≤8+353·32767+6+1 search/commit/dispatch, ≤1070 for the new pack dispatch/copy and 1 for HALT. **≤50,463,232,424 cycles < 2³⁶**. All new expensive work is upfront, once. The old residual already pays for Wide packing; early exhaustion needs none of it.
* **VF compressions.** Decode failure costs 0; bad H_msg costs 1. Otherwise pay 1 H_msg + 541 BGS. For *each reached HT layer* pay one WOTS message block; on WOTS decode or auth0 range failure stop there. On success add the chain sum V=(418,418,463,418), six blocks for its single leaf hash, and (9,9,8,8) ordinary climbs. Only layer 3 adds one more join iff y<M. Thus the full layer costs are **434,434,478,434**: total **2,322**, also on PK mismatch. A late range failure costs **2,321**. No search or extra digest is requested on any VF path. For calls replace each six-block leaf by one call. The contract inequality is 5,024·2,322 = 11,665,728 ≤ 11,666,551 = 4,121·2,831.
* **VF cycles.** Do not add to the loose exported 566,400. From `VerifyProof.vf_postHMsg_spec` take the 499,000 bound: post-BGS was at most 69,252 (DP) + 1 (call) + 337,000 (HT) + 11 (verdict) = 406,264; before that, 92,000 for BGS, ≤60 for check_hmsg, 362 for field decode, ≤35 for old authTop, and dispatch. These bounds cover a full path independently of the old early authTop verdict. Reuse their full-path sum for a malformed input which used to stop early. Keep all old allowances, charge 1 for the new skip and 38 for the late restore. Top HT now ≤92,026 steps / 337,038 cycles; for a top range miss use the stopped eight joins and the same failure epilogue, never more than the full envelope. The outer accepted envelope was 1 (unpack call) + 49,000 + 1 (parse branch) + 22 (H_msg setup) + 130 (HASH) + 499,000 + 1 (HALT) = 548,155. **548,155 + 1,069 + 1 + 38 = 549,263 ≤ 566,200**. This also covers compact parse failure, digest failure, each layer's WOTS/auth0 failures, bad high range, and both outcomes of the PK comparison. There is no optimistic credit for the saved last HASH on rejection.

Equivalently, the program-entry postconditions are `ExecSim execute pilotIdeal` with `output = ideal output`, `e.compressions = compBlocks`, the corresponding `hashCalls` equality, `e.cycles < CYCLE_LIMIT`, and the above verification bound. Only the keys/signatures on the success branch are read by `Submission.run`. Keep the random-oracle moment and security proof obligations separate from these deterministic bounds.

## Proof port: what actually changes

This is a source-file map for a proof checkout, not a claim that the accepted binary proofs now apply wholesale. The pilot modules sit beside the accepted namespace; no accepted file has been edited. For a minimal forward port, bind the four old layout-list names in the proof checkout to the corresponding lists in `PilotLayout`, and the three image names to `PilotImages`. Keep the accepted codec's **internal** `Sig/S_BYTES/encodeSig/decodeSig` meanings at 2,832 in Wide proofs (or import that namespace under those local names). Introduce separate external compact type/codec and sizes. Likewise keep `buildL3HeapM` as the ordinary builder used by `buildL3Heap_spec`; make its caller the pilot builder. This choice fixes the following list. Re-elaborate unchanged source that names a replaced list/image: an old `CodeAt image … CODE_sg_start` proof for the **whole old list** cannot certify the two patched words just because a particular sub-slice is unchanged.

| Accepted file (under Machine/) | Statement or witness to change in the proof checkout |
|---|---|
| `Images.lean` | Point the entry images/submission at the pilot. `signature_bytes=2831`, the three `*_byteSize` values above, `algorithm_bytes=19976`, recheck `admission`. Layout and both `dataBase` conclusions remain identical. The underlying raw tables in ImagesData/ImagesSign are deliberately retained. |
| `LayoutKeygen.lean` | Replace `CODE_kg_start` and the `codeAt_KG_kg_start` witness; add KG tail PCs/slices and their `CodeAt` witnesses. Shared `CODE_build_l3_heap`, `CODE_hash_merge_m`, `CODE_hout_nodem` unchanged. |
| `LayoutSign.lean` | Replace `CODE_sg_start`, `codeAt_SG_sg_start`; add SG tail sites. Recheck concrete witnesses against pilot image. No change to the CODE lists for pack, HT or BGS. |
| `LayoutVerify.lean` | Replace `CODE_vf_start/CODE_ht_verify` and their two `codeAt_VF_*` witnesses; add `expand`, `restore_byte`, `restore_product` sites. Old helper PCs and all other lists remain identical. |
| `SgIdealInv.lean` | Pilot `signIdealParsed` binds the outer optional search before salt generation. Adapt `signIdeal_eq_map_parsed` to compact encoding, and `idealInv_signIdealParsed` to cover exhaustion or encodability. The ordinary heap invariant still applies to the baseline; add a preservation lemma for the three overwritten labels. Keep `signTryLoopParsed/signAttemptParsedM` quantified over an arbitrary supplied heap. |
| `KeygenProof.lean` | `keygenIdeal_bounded` composes the stopped search. `keygen_execSim/keygen_output` now relate to an **Option PublicKey**; `keygen_compressions/keygen_calls/keygen_compBlocks` use the stopped ledger, not KEYGEN_COMPS/KEYGEN_CALLS or `some <$>`. `keygen_termination` becomes non-unfinished plus success iff the optional result is present; `keygen_cycles` retains its ultimate limit. |
| `SignProof.lean` | `sign_execSim_parsed` branches on the upfront result, calls ordinary `sg_setup_mid` with the frozen heap, binds the compact wrapper after a successful trial, and changes the readback to 2831. Propagate to `sign_execSim/sign_output/sign_compBlocks/sign_termination` and fuel/cycle arithmetic. Existing trial failure remains terminal or retry exactly as before; search exhaustion has no edge into that loop. |
| `VfCommonHelpers.lean` | `verify_init_mem`: raw input/readBuffer is compact 2831 while PK, message, RODATA and DP-zero conclusions stay the same. For the last partial input word use the byte loader's partial-word case. No need for the extra scratch byte initially to be zero. `SigInMem`, `DigestInMem` remain Wide/parsed predicates. |
| `VfHtVerifyClimbLoop.lean` | Split `hv_mk_iter_spec/hv_mk_loop_spec`: ordinary prefix through k<8 on top (other layers retain their old full iterations), then a guarded final iteration. Old hypothesis `k+rem+1 = htClimbN ly` and unconditional exit 228 do not describe stopping after eight: return to index 182 with s9/s10 intact. Factor the existing sibling-order/hash tail [197..227] for use after the new branch. Carry conditional result/PC 255 and exact 0/1 final blocks and the new clobbers/frame. |
| `VfHtVerifyClimb.lean` | `hv_climb_finish_spec`: lower pairs unchanged; top returns failure at 255 or raw hash at 253, with 8 or 9 blocks. Replace preloaded authTop by carry, quotient/hole and code-site hypotheses. Thread the conditional write to AUTH_TOP; budget at most 26 extra steps / 38 cycles. |
| `VfHtVerifyLayer.lean` | `hv_layer_spec`: compute the top sibling *after* the climb; pass r and the zero-hole invariant. `none` includes the late range failure. Keep lower bounds; top ≤18,326 steps / 76,638 cycles (old top ≤18,300 / 76,600). Include AUTH_TOP writes on the top case. The unchanged WOTS/hash/chain subproofs keep their interfaces. |
| `VfHtVerifyProof.lean` | `htVerifyIdealM/htVerify_spec`: thread carry and q0 rather than a ready-made authTop. Use `RodataAt`, `DigestInMem`, `SigInMem`, the hole and extra code sites. New footprint and ≤92,026 / 337,038 as above. On `none`, return a0=0 through the existing restored frame; on `some raw`, a0=1 and all four raw words in HOUT. |
| `VfStartStages.lean` | Replace the old **early** `vf_authTop_spec` by a one-step skip; move its wide-product/range reasoning to the late site. Re-slice the old `vfBlkAuthTop*` symbolic declarations: the span is no longer an early straight-line computation. `verifyHtLayerM_bounded/verifyIdeal_bounded/verifyIdeal_ht_eq` must model the stopped last join. Keep `authTopRem_fit` and `vf_dpAndCumA_spec/vf_tail_spec`. |
| `VerifyProof.lean` | Rework `postHMsgIdeal`, the authNone/authSome splits, `vf_postHMsg_spec/vf_postBgs_spec`: pass r,q0 onward; no failure before BGS for the top range. `verify_execSim` binds expansion + Wide unpack, returns the pilot verdict and exact charges. `verify_output/compressions_eq/compressions/hashCalls/bounded/cycles` refer to compact inputs/ideal; use the tighter component sum for cycles. |
| `Refines.lean` | `output_refines/comp_refines/calls_dom`: bind the optional key as is, account for every miss/failure, compact sign and late verify; `verification_cycles/certificate` can export C=566200 (or the stronger proved bound); keep universal `termination`. Outside Machine, `Solution.lean` and `claim.json` finally select S/C/A = 2831/566200/19976 in the complete proof. |

**New proof units and order.** The splice, first-winner and frozen lookup definitions support four proof units: (1) certify the pilot layout and add a `PilotHeapSearch` spec using `HtLeafCode` and the unchanged `buildL3Heap_spec false`; (2) `PilotSplice` with byte-copy loop invariants and wrapper compositions; (3) `PilotLastJoin` with the arithmetic and PC split above; (4) integrate the three entry proofs and `Refines`. Give generic HT specs an extra code bundle for both the appended helper (`base+0x460`) and the reused product (`base−0x13f8`), or specialize them to the VF image. The old `CodeAt … CODE_ht_verify` alone does **not** cover either target. Put the range arithmetic in a module below the climb proofs: `VfStartStages` already imports `VfHtVerifyProof`, so importing that file backwards would form a cycle. Use a local/pure copy or move the unchanged fit lemma to that lower dependency.

**Accepted Machine files whose source can stay byte-identical in this port** (all names below have suffix `.lean`). Their concrete image lemmas, where present, are checked again. In particular `SgTrialCommon.SignCode` uses the rebound entry list, while its consumers only fetch unchanged trial PCs; the same reasoning applies to `VfHtVerifyChains` and the core of the HT list. The Wide parse/pack witnesses are still specifications of **2,832**, even though the external object is 2,831.

```
ImagesData ImagesSign AutoLayout Base Rv RvPath RvTactic Rodata MemPreds
LeafByteSpecs LeafHashSpecs LeafMathSpecs HtLeafChain HtLeafPair HtLeafProof HtPadLeafProof
L3HeapLeaves L3HeapLevels L3HeapProof
BgsBuildOwnerProof BgsSignProof HtTreeSignProof HtSignProof
SgBgsCommon SgBgsOwnerClimb SgBgsOwnerEdge SgBgsOwnerGL SgBgsOwnerMerge
SgBgsOwnerR11 SgBgsSignMerkle SgBgsSignMid SgBgsSignR0 SgBgsSignR11
SgCheckHMsgProof SgHMsgProof SgHtLeafSkipProof SgHtSignAuth0 SgHtSignBody
SgHtSignGrind SgHtSignLayer SgHtSignTail SgHtSubtreeBase SgHtSubtreeRec
SgPackSigCommon SgPackSigFields SgPackSigHorner SgPackSigR0 PackSigProof
SgTrialCommon SgFastCheck SgAttemptStep SgTrialLoop SgUnrankCwProof
SgWotsCumAProof SgWotsDpMath SgWotsDpProof SgWotsSplitBsearch
SgWotsUnrankL SgWotsUnrankR SgWotsUnrankSplit SgWotsUnrankProof
VfBgsVerifyClimb VfBgsVerifyHelpers VfBgsVerifyProof VfBgsVerifyRounds
VfCheckHMsgProof VfCumAProof VfDecodeHMsgProof VfDivmodLimbsProof
VfHtVerifyHelpers VfHtVerifyChains
VfUnpackSigLoops VfUnpackSigSmall VfUnpackSigR2 VfUnpackSigR0c VfUnpackSigR0m1 VfUnpackSigProof
VfUnrankCwProof VfUnrankWotsBs VfUnrankWotsLeft VfUnrankWotsRight VfUnrankWotsSb
VfUnrankWotsProof VfWotsDpProof VfWotsMath
```

## Execution checks

[check.py](machine/check.py) runs the emitted words through a separate [integer instruction decoder](machine/run_words.c). Independent LLVM RV64 assembly and linking also reproduced all three code streams byte for byte. The harness checks the specified SHA-256 zero-key PK `5f23898342d62d291e24b12435a9d48e` and the counts for t=416. With zero key and message, SHA-256 signing and verification succeed; SHA-256 of the 2,831 signature bytes is `b4bee1ffcd055a622e2eeb8ff33a76f961ddbbfabaebc78f6b4244a40cb1718a`. The bytes also match the actual Wide packer's buffer with precisely byte 2565 deleted. With a constant-zero oracle the all-zero outputs and verdict match **392639 / 3415137 / 2322** blocks.

For all 416 live leaf indices the harness runs the signer's target check, quotient selection, auth0 load and seven-sibling copy on the selected SHA-256 heap. It independently hashes those openings back to the same half and raw PK. The slice fixtures check both KG and SG at zero, first nonzero, last hit, and exhaustion, including every complete query frame, the unchanged heap on misses and preserved padding on commit. A colliding pair of first answers makes two trials submit the identical second frame; both calls are observed and charged. Other cases exercise a nonuniform overlap copy with sentinels, both orientations of a nonzero last join, negative x−r, multi-limb carry and product, y=M−1/M/M+1, maximal cleared quotient, SMALL=P (0 hashes), a malformed high quotient (2,321 blocks), and bad PK (2,322). These are design checks, not Lean execution, admission or a proof of the universal estimates.
