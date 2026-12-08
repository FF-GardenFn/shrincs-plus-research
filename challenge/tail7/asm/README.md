# Tail7 machine code and execution tests

This folder produces the exact words of the four new fragments and the three
program images of the 2,887-byte candidate ([SPEC](../SPEC.md)), tests them by emulation, and writes the Lean side.
Design input: [the machine design note](../maps/MACHINE-DESIGN-as-received.md); ideal programs:
`../lean/ShrincsGolfCandidate/Tail7/Scheme.lean`.

## Files

| File | What it is |
|---|---|
| `rv.py` | RV64IM encoder (two passes, labels, one word per mnemonic) and an independent field decoder |
| `leanwords.py` | reads the parent's literal word lists and `d180GammaData` from the pinned parent; LLVM disassembler (Rust toolchain's `libLLVM`) |
| `fragments.py` | the four fragment sources with their register and memory contracts: `match_search`, `sign_tramp`, `verify_tail`, `keygen_glue` |
| `build.py` | builds the three images into `images/` and checks them (below) |
| `emit_lean.py` | writes `Tail7/Machine/Code.lean` and the patched `Bgs4/Machine/Images.lean` and `AutoLayout.lean` of the overlay |
| `t7run.c` | test interpreter: RV64IM + HASH/HALT, the contract's costs, SHA-256 as H, memory dumps, a stop pc, a HASH log |
| `test.py` | the emulation tests (below) |
| `images/` | `{keygen,sign,verify}.{code,data}`, listings `*.lst`, `layout.json` (labels, replaced and relinked words, sizes) |

Commands, from this folder (nothing leaves the machine; the emulator is compiled into the work directory):

    python3 -B build.py                      # images/ + checks
    python3 -B test.py --keys 3 --msgs 3     # emulation tests; last line ALL TESTS PASSED
    python3 -B emit_lean.py code|images|layout

`build.py` checks: every emitted word decodes under `rv.decode` and under LLVM with the same mnemonic; the sign and
verify images differ from the parent's in exactly one word each (44, 352) besides the appended code; `match_search`
is the same 94 words in sign and keygen and has no AUIPC, no JAL and no JALR other than `ret`.

## The code

| Image | Words | Bytes | Change against the parent #375 |
|---|---|---|---|
| keygen K1 | 487 | 1,948 | new: glue 37 + `run_chain` 40 + `hout_red` 15 + `write_sig_node` 7 + `ht_build_tree` 253 + `hbt_pad_leaf` 41 + `match_search` 94 |
| sign | 2,317 | 9,268 + 2,195 data = 11,463 | word 44 `0x63c010ef` -> `0x1f8020ef` (`jal ra, sign_tramp`); `sign_tramp` 5 + `match_search` 94 appended |
| verify | 1,687 | 6,748 + 2,195 data = 8,943 | word 352 `0x57d000ef` -> `0x414010ef` (`jal ra, verify_tail`); `verify_tail` 50 appended |

A = 1,948 + 11,463 + 8,943 = **22,354** bytes (with K1).

Labels: sign `sign_tramp 0x32a8`, `w_fail 0x32b8`, `match_search 0x32bc`, `ms_loop 0x3364`, `ms_found 0x33f4`;
verify `verify_tail 0x2994`, `vw_top 0x29a0`, `vw_cur_right 0x2a08`, `vw_hdr 0x2a20`; keygen `keygen_glue 0x1000`,
`kg_halt 0x108c`, `run_chain 0x1094`, `hout_red 0x1134`, `write_sig_node 0x1170`, `ht_build_tree 0x118c`,
`hbt_pad_leaf 0x1580`, `match_search 0x1624`, `ms_loop 0x16cc`, `ms_found 0x175c` (inner labels of the copied
routines: `AutoLayout.KG7_PC_*`). In K1 the nine words that leave their routine were relinked: `ht_build_tree` rel 15
(`bgeu` to the pad leaf), 75, 83, 93, 97, 145, 158, 241 (calls), `hbt_pad_leaf` rel 40 (`j hbt_wl`); these are the
words `HtBuildTreeLayout` states as `Steps` facts, everything else is the sign image's word.

## Emulation receipts (`test.py --keys 3 --msgs 3`, about 18 s)

Keys `sk_k = SHA-256("tail7 test key k")`, messages `SHA-256("tail7 test message k/j")`, k = 0..2, j = 0..2.

| k | pk (keygen7) | trials | keygen blocks | sign blocks (j = 0, 1, 2) | verify7 cycles (j = 0, 1, 2) |
|---|---|---|---|---|---|
| 0 | `d5bca4c9b5af1f9990f92d8e50892e34` | 48 | 392,784 | 3,805,383 · 3,463,183 · 3,806,652 | 512,086 · 510,798 · 513,127 |
| 1 | `17b8f709ba01d2f7780539b45ae12e72` | 6 | 392,658 | 3,647,757 · 3,550,828 · 3,575,005 | 511,469 · 510,189 · 510,460 |
| 2 | `5a019f30016182aea74908a805d2cfc8` | 87 | 392,901 | 3,591,416 · 4,223,881 · 3,648,044 | 511,562 · 511,663 · 511,934 |

Checked on every key and message (all passed):
- keygen7 halts 0; its blocks are `392,639 + 3 * trials + 1`; the cache dumped before the search, replayed in Python
  (`matchLoop` with SHA-256), gives the same winning counter, the same three slots (and no other cache dword
  changes), and the same public key (low 128 bits of `H(wireH 3 0 0 8 xL xR)`); the 3 * trials HASH inputs logged
  inside `match_search` are the Python frames byte for byte; at `c = 0` the three frames reproduce the parent's
  stored nodes (6,7), (7,3), (8,1).
- sign7 halts 0 with the same trial count; its searched cache equals keygen's; the contract reads the first 2,887 of
  the 2,888 bytes written.
- verify7 on `(pk, msg, sig[:2887])`, with zero memory after the 2,887 bytes, accepts; its ordered query transcript
  equals that of the parent's verifier on the full 2,888 bytes, which also accepts (2,367 blocks both; verify7
  costs 11 cycles more on every honest input: 3 on each of layers 0..2, 2 on layer 3).
- 252 negatives, all rejected: 26 single-bit flips per signature (bytes 0, 1, 7, 100, 1000, 1500, 2000, 2500, 2880,
  2884, 2885, 2886 and one varying byte, bits 0 and 5), a flipped message bit, a flipped public-key bit.
- Maxima over all 261 verify7 runs: **2,367 blocks** (bound 2,368) and **513,822 cycles** (bound 577,400).
- Failure exits (copies with the cap lowered to 1 on key 0, whose trial 0 misses): keygen halts 1 after 392,642
  blocks, sign halts 1 (through `sign_fail`) after 392,643.

The emulator was checked first on the parent's own images: keygen 392,639 blocks, sign then verify (S = 2,888)
accepts with 2,367 blocks and 510,837 cycles. A full Python model of the Bgs4 scheme does not exist here
(`../../ref/reference.py` models an older scheme with another wire format), so the cross-checks above are the
Python search model and the parent's verifier.

## Lean

- `Tail7/Machine/Code.lean` (`ShrincsGolfCandidate.Tail7.Machine`): `matchSearchCode`, `signTrampCode`,
  `verifyTailCode`, `keygenGlueCode`, each with a per-word listing and its contract; `signWord44`, `verifyWord352`
  and the parent's two words; `_decodes` (every word decodes) and `_decode` (the exact instruction the contract's
  `decodeInstruction` returns for every word, by `rfl`); `hdr_F1`, `hdr_F2`, `hdr_F3`, `hdr_root` (the header
  constants are `packHdr0` of the frames).
- `Bgs4/Machine/Images.lean` (patched copy): new `signCode`, `verifyCode`; new `keygenCode7`, `keygenImage7`;
  `image_sizes` and `algorithm_bytes` (21,858, parent keygen) updated; new `submissionK7` (K1, still 2,888-byte
  sizes), `image_sizes7`, `algorithm_bytes7` (22,354), `admission7`, `dataBase_keygen7`.
- `Bgs4/Machine/AutoLayout.lean` (patched copy): imports `Code`; `SG_WORDS` 2317 and `VR_WORDS` 1687 (forced by
  `SG_WORDS_eq`, `VR_WORDS_eq`); appended labels, slices and `CodeAt` witnesses for the new code, `signCode_word44`,
  `verifyCode_word352`, and equalities of every new slice with the `Code.lean` lists (K1's copied routines equal the
  sign image's slices up to the relinked words).

## Module build results (`tools/vmbuild.sh asm ...`)

| Modules | Result |
|---|---|
| `Tail7.Machine.Code` | `BUILD_EXIT=0` (20 s; every `_decode` by `rfl`) |
| `Bgs4.Machine.Images`, `Bgs4.Machine.AutoLayout` (patched) | `BUILD_EXIT=0` (admission, sizes, `admission7`, all slice equalities) |
| `Bgs4.Machine.BuildL3Cache`, `Bgs4.Machine.VerTree` | `BUILD_EXIT=1`: `Base`, `BuildTreeDefs`, `BuildTreeLeaf`, `BuildTreePad`, `BuildTreeSub`, `BuildTree`, `BuildTreeSign`, `BuildL3Cache` and the rest of the closure build; `VerTree` fails at 3006 only (`verifyTopCode_eq`: the literal `verifyTopCode`, verify words 0..369, still holds the parent's word 352) |
| `Bgs4.Machine.SignStart` | `BUILD_EXIT=1`: fails at 628:58 (`Steps.of_jal_ra_code codeAt_c44 … 0x63c010ef … rfl`, the parent's word 44); its dependencies build |

These failures concern the parent proof modules at the two patched instruction words.
