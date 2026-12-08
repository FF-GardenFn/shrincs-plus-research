# Tail8 machine images and tests on parent #403

This folder is `../../tail7/asm/` ported to the organizer's master #403
(`8de4a048`, `S = 2,887`) and the constants of [SPEC](../SPEC.md):
agreed field node bits `88..95` (`lo1` bits `24..31`, 8 bits), cap `28,672 = 0x7000`, signature `2,886` bytes. It
produces the exact words of the four fragments and the three program images, tests them by emulation, and writes
the Lean side into `../lean/ShrincsGolfCandidate/`. Ideal programs: `../lean/ShrincsGolfCandidate/Tail7/Scheme.lean`.

## Files

| File | What it is |
|---|---|
| `rv.py` | RV64IM encoder (two passes, labels, one word per mnemonic) and an independent field decoder (unchanged) |
| `leanwords.py` | reads the parent's literal word lists and `d180GammaData` (2,208 bytes on #403) from the new parent; LLVM disassembler (Rust toolchain's `libLLVM`) |
| `fragments.py` | the four fragment sources with their register and memory contracts: `match_search`, `sign_tramp`, `verify_tail`, `keygen_glue` |
| `build.py` | finds the two call sites and every parent address by meaning (`find_call_sites`), builds the three images into `images/` and checks them |
| `emit_lean.py` | writes `Tail7/Machine/Code.lean` and fresh patched copies of #403's `Bgs4/Machine/Images.lean` and `AutoLayout.lean` |
| `t7run.c` | test interpreter: RV64IM + HASH/HALT, the contract's costs, SHA-256 as H, memory dumps, a stop pc, a HASH log, and (new) `--poison`, a dynamic read-before-write check |
| `test.py` | the emulation tests (below) |
| `images/` | `{keygen,sign,verify}.{code,data}`, listings `*.lst`, `layout.json` (labels, replaced and relinked words, sizes) |

Commands, from this folder (nothing leaves the machine; the emulator is compiled into the work directory):

    python3 -B build.py                      # images/ + checks; prints the call sites it found
    python3 -B test.py --keys 3 --msgs 3     # emulation tests; last line ALL TESTS PASSED (about 28 s)
    python3 -B emit_lean.py code|images|layout

`build.py` checks: the call sites and all parent addresses the fragments use, re-derived from the parent's labels
and decoded words, equal the constants of `fragments.py`; every emitted word decodes under `rv.decode` and under
LLVM with the same mnemonic; the sign and verify images differ from the parent's in exactly one word each (44, 352)
besides the appended code; `match_search` is the same 94 words in sign and keygen and has no AUIPC, no JAL and no
JALR other than `ret`.

## What #403 changed that the fragments see

- `merkleNodeOf`'s radix is 130 (was 132): `hi = ans[128..191] % 130`. `match_search` loads `li a5, 130`; the node
  is still below `2^128`, so its `hi` dword stays 0 and `lo1 = ((w1 <<< 8) >>> 8) ||| ((w2 % 130) <<< 56)`.
- `hout_red` moved to the end of each image (sign `0x32a8`, verify `0x2994`, the parent's keygen `0x15ac`); the
  old slot holds `run_chain`'s new step-1 tail and other out-of-line code of the parent. `run_chain` is 47 words (40 + the 7-word tail it
  branches to at rel 28 and that jumps back at rel 46).
- The images grew: sign 2,233 words (was 2,218), verify 1,660 (was 1,637), the parent's keygen 378 (was 363);
  `d180GammaData` is 2,208 bytes (was 2,195), `dataBase = SEL_BASE = 0xfff760` unchanged.
- Unchanged: both call sites and their words, `ht_build_tree` (but its two `jal ra, hout_red` words), `hbt_pad_leaf`,
  `write_sig_node`, `read_sig_node`, `ht_ver_tree` (but its two `hout_red` calls), `sign_fail`, the HT parameter
  table (`HT_PARAMS[3].N = 416` at `0x2dd0`), the verifier's layer loop around word 352.

## The two call sites (found by meaning)

| Image | Site | Index | Address | Parent word | New word |
|---|---|---|---|---|---|
| sign | the single `jal ra, ht_build_tree` after the layer-3 build arguments (`s1 = 3, s2 = 0, s3 = 9, s4 = -1, s10 = 22, s11 = 42`); the image's other call of `ht_build_tree`, word 344 at `0x1560`, is the signing loop's | 44 | `0x10b0` | `0x63c010ef` | `0x234020ef` (`jal ra, sign_tramp`) |
| verify | the single `jal ra, ht_ver_tree` | 352 | `0x1580` | `0x57d000ef` | `0x470010ef` (`jal ra, verify_tail`) |

The indices are the old ones, so `signWord44` and `verifyWord352` keep their names with their meaning.

## Addresses the fragments use

| Name | Value | Use |
|---|---|---|
| `SG_HT_BUILD_TREE` | `0x26ec` | `sign_tramp`'s call |
| `SG_POST_L3` | `0x10b4` | `sign_tramp`'s jump on success |
| `SG_SIGN_FAIL` | `0x1180` (`li t0, 1; li a0, 1; ecall`) | `sign_tramp`'s jump at the cap |
| `VR_HT_VER_TREE` | `0x22fc` | `verify_tail`'s tail call (layers 0..2) and call (layer 3) |
| `VR_HOUT_RED` | `0x2994` (was `0x2288`) | `verify_tail` on layer 3 |
| `VR_READ_SIG_NODE` | `0x22e0` | `verify_tail` on layer 3 (`auth[8] = NARR[ab + 8]`) |
| `VR_POST_TREE` | `0x1584` | `verify_tail`'s jump back on layer 3 |
| end of sign code | `0x32e4` | `sign_tramp` appended there, then `match_search` at `0x32f8` |
| end of verify code | `0x29f0` | `verify_tail` appended there |
| L3 cache, slots | `0x80000 + 32 * (2^(9-h) + idx)` | `match_search`, `keygen_glue` (unchanged) |
| HBUF, HOUT, HT_PARAMS[3].N | `0x1000`, `0x1200`, `0x2dd0` | unchanged |

## The code

| Image | Words | Bytes | Change against the parent #403 |
|---|---|---|---|
| keygen K1 | 494 | 1,976 | new: glue 37 + `run_chain` 47 + `hout_red` 15 + `write_sig_node` 7 + `ht_build_tree` 253 + `hbt_pad_leaf` 41 + `match_search` 94 |
| sign | 2,332 | 9,328 + 2,208 data = 11,536 | word 44 `0x63c010ef` -> `0x234020ef`; `sign_tramp` 5 + `match_search` 94 appended |
| verify | 1,710 | 6,840 + 2,208 data = 9,048 | word 352 `0x57d000ef` -> `0x470010ef`; `verify_tail` 50 appended |

A = 1,976 + 11,536 + 9,048 = **22,560** bytes (with K1). The parent's own A is 21,500 (with its 1,512-byte keygen).

Fragment changes against Tail7 (word counts unchanged; exact word diff of the two `Code.lean`): `match_search`
offset 37 `lui a4, 7` (cap 28,672), offset 38 `li a5, 130` (radix), offsets 71, 72 `srli t6, t6, 24;
andi t6, t6, 255` (the 8-bit field), nothing else (position independent); `verify_tail` offsets 12, 13
`li t1, 255; slli t1, t1, 24` (the copy mask) and the targets of its five jumps (offsets 2, 4, 6, 11, 49);
`sign_tramp` the targets of offsets 0, 3, 4; `keygen_glue` the targets of offsets 9, 10.

Labels: sign `sign_tramp 0x32e4`, `w_fail 0x32f4`, `match_search 0x32f8`, `ms_loop 0x33a0`, `ms_found 0x3430`;
verify `verify_tail 0x29f0`, `vw_top 0x29fc`, `vw_cur_right 0x2a64`, `vw_hdr 0x2a7c`; keygen `keygen_glue 0x1000`,
`kg_halt 0x108c`, `run_chain 0x1094`, `hout_red 0x1150`, `write_sig_node 0x118c`, `ht_build_tree 0x11a8`,
`hbt_pad_leaf 0x159c`, `match_search 0x1640`, `ms_loop 0x16e8`, `ms_found 0x1778` (inner labels of the copied
routines: `AutoLayout.KG7_PC_*`). K1 keeps the first version's order (run_chain, hout_red, write_sig_node, ...), so
it no longer mirrors the sign image's order. K1 copies the sign image's #403 routines: `run_chain` `0x21ac..0x2268`,
`hout_red` `0x32a8..0x32e4`, `write_sig_node` `0x2288..0x22a4`, `ht_build_tree` `0x26ec..0x2ae0`, `hbt_pad_leaf`
`0x2e68..0x2f0c`. The nine words that leave their routine were relinked, at the same places as before:
`ht_build_tree` rel 15 (`bgeu` to the pad leaf, `0x3a5b7c63`), 75, 93, 97 (`run_chain`: `0xdc1ff0ef`, `0xd79ff0ef`,
`0xd69ff0ef`), 83, 158 (`write_sig_node`: `0xe99ff0ef`, `0xd6dff0ef`), 145, 241 (`hout_red`: `0xd65ff0ef`,
`0xbe5ff0ef`), `hbt_pad_leaf` rel 40 (`j hbt_wl`, `0xd29ff06f`). `run_chain`'s branch into its tail stays inside the
copy and is not relinked.

## Emulation receipts (`test.py --keys 3 --msgs 3`, about 28 s)

Keys `sk_k = SHA-256("tail7 test key k")`, messages `SHA-256("tail7 test message k/j")`, k = 0..2, j = 0..2 (the
seeds of the first version).

| k | pk (keygen7) | trials | keygen blocks | sign blocks (j = 0, 1, 2) | verify7 cycles (j = 0, 1, 2) | last byte |
|---|---|---|---|---|---|---|
| 0 | `088b5d1ecec53301652bb338faa08be3` | 412 | 393,876 | 3,594,952 · 3,592,822 · 3,828,620 | 518,142 · 517,896 · 517,623 | `ad` |
| 1 | `f2d7f5506509772ee361e09a48259275` | 333 | 393,639 | 3,537,533 · 4,118,345 · 3,769,207 | 516,084 · 516,496 · 518,791 | `24` |
| 2 | `0a6465a6986f8a935033731f9d318248` | 496 | 394,128 | 3,728,562 · 3,601,835 · 3,575,784 | 516,792 · 517,992 · 518,654 | `a1` |

The last byte of the parent's 2,887-byte signature (the dropped byte) is the same for every message of a key: it is
`f7 xL = f7 xR`, fixed by the search at key generation.

Checked on every key and message (all passed):
- First, the parent #403's own images in this emulator: keygen 392,639 blocks; sign then verify (S = 2,887) accepts
  with 2,367 blocks and 518,131 cycles (key 0, message 0).
- keygen7 halts 0; its blocks are `392,639 + 3 * trials + 1` (392,639 measured: the blocks before the call of
  `match_search`, equal to the parent's key generation); the cache dumped before the search, replayed in Python
  (`matchLoop` with SHA-256, radix 130, the 8-bit field, cap 28,672), gives the same winning counter, the same three
  slots (and no other cache dword changes), and the same public key (low 128 bits of `H(wireH 3 0 0 8 xL xR)`);
  the 3 * trials HASH inputs logged inside `match_search` are the Python frames byte for byte; at `c = 0` the three
  frames reproduce the parent's stored nodes (6,7), (7,3), (8,1).
- sign7 halts 0 with the same trial count; its searched cache equals keygen's; the contract reads the first 2,886
  of the 2,887 bytes written.
- verify7 on `(pk, msg, sig[:2886])`, with zero memory after the 2,886 bytes, accepts; its ordered query transcript
  equals that of the parent's verifier (#403's `verifyCode`) on the full 2,887 bytes, which also accepts (2,367
  blocks both; verify7 costs 11 cycles more on every honest input).
- 252 negatives, all rejected: 26 single-bit flips per signature (bytes 0, 1, 7, 100, 1000, 1500, 2000, 2500, 2880,
  2883, 2884, 2885 and one varying byte, bits 0 and 5), a flipped message bit, a flipped public-key bit.
- Maxima over all 261 verify7 runs: **2,367 blocks** (bound `⌊4121·2886/5024⌋ = 2,367`) and **519,136 cycles**
  (bound 577,200).
- Failure exits (copies with the cap lowered to 1 on key 0, whose trial 0 misses): keygen halts 1 after 392,642
  blocks, sign halts 1 (through `sign_fail`) after 392,643.
- Register and memory contracts at the call sites (`t7run --poison`, a dynamic read-before-write check, 18 runs, no
  violation): from `0x10b4` on, the signer reads none of `ra`, `t0-t6`, `a0-a7`, `[0x1000,0x10c0)`, `[0x1200,0x1220)`
  before writing it (the search's other change, the cache slots, is read on purpose); after layer 3 (the fourth
  return to `0x1584`) the verifier reads none of `ra`, `t0-t6`, `a0-a7`, `s3`, HBUF before writing it; no entry of
  `ht_ver_tree` (reached from `verify_tail` with `t0 = 3`, the parent had `t0 = 0x1380`) reads `t0` before writing
  it. K1 from its entry reads, of the registers it did not write, exactly `s6..s9` (spilled at `0x11b0..0x11bc` by
  `ht_build_tree` and restored) and `s2` (`0x1220`, the leaf frame's tree word: the key generator relies on
  `s2 = 0` in the initial state), and no byte of `[0x1000, 0x3000)` it did not write. Positive controls: `sp`
  poisoned at `0x10b4` is reported (`0x1ac4`), the R state `[0x2b00,0x2b10)` is reported (`0x10f0`), `s1` poisoned
  at `sign_tramp` is reported (`0x2714`). The verifier's leaf register on layer 3 is `s4 = tp & (2^9 - 1) < 512`
  (words 275..281, unchanged; `HT_PARAMS[3]` height 9 at `0x2d80`), so the root header's node index 0 stays right.

## Lean

- `Tail7/Machine/Code.lean` (`ShrincsGolfCandidate.Tail7.Machine`): `matchSearchCode`, `signTrampCode`,
  `verifyTailCode`, `keygenGlueCode`, each with a per-word listing and its contract; `signWord44`, `verifyWord352`
  and the parent's two words; `_decodes` and `_decode` for every word; `hdr_F1`, `hdr_F2`, `hdr_F3`, `hdr_root`.
- `Bgs4/Machine/Images.lean`: #403's file with new `signCode`, `verifyCode`; new `keygenCode7`, `keygenImage7`;
  `image_sizes` (1,512 · 11,536 · 9,048) and `algorithm_bytes` (22,096, the parent's keygen) updated; new
  `submissionK7` (K1, the 2,887-byte sizes), `image_sizes7` (1,976 · 11,536 · 9,048), `algorithm_bytes7` (22,560),
  `admission7`, `dataBase_keygen7`.
- `Bgs4/Machine/AutoLayout.lean`: #403's file; imports `Code`; `SG_WORDS` 2332 and `VR_WORDS` 1710; appended labels,
  slices and `CodeAt` witnesses for the new code, `signCode_word44`, `verifyCode_word352`, and equalities of every
  new slice with the `Code.lean` lists (K1's copied routines equal the sign image's slices up to the relinked words;
  `KG7_CODE_run_chain_eq` and `KG7_CODE_hout_red_eq` have no relinked word). Every name of the first version kept.

## Module build results (`tools/vmbuild.sh p-asm ...`)

| Modules | Result |
|---|---|
| `Tail7.Machine.Code`, `Bgs4.Machine.Images`, `Bgs4.Machine.AutoLayout` | `BUILD_EXIT=0` (2,718 jobs) |
| the parent modules on the images outside the overlay: `BuildTreeSign` (with `Base`, `BuildTreeDefs`, `BuildTreeLeaf`, `BuildTreePad`, `BuildTreeSub`, `BuildTree`), `SigPack`, `SigUnpack` (with `IndexedPath`, `SigCodec`, `SigMem`, `BgsTree`), `BgsOwner`, `BgsMerkleReduce`, `CodebookHelpers`, `UnrankWots`, `GammaSelect`, `TablesAndCtrs` | `BUILD_EXIT=0` (2,753 jobs) |

Not built here: the parent modules the overlay patches (`BuildL3Cache`, `SignStart`, `VerTree`, `VerHtLoopPre`,
`VerHtLoop`, `VerifyProof`, `SignProof`), which have separate refinement proofs. On #403, as on #375, the parent pins
the two replaced words in `SignStart.lean` line 628 (`Steps.of_jal_ra_code … 0x63c010ef`) and in `VerTree.lean`
line 2992 (`verifyTopCode`, verify words 0..369, word 352 `0x57d000ef`).
