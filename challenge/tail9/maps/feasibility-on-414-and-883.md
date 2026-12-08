**Feasibility of a 2,881-byte tail on the pr414 claim: GO-WITH-RISKS.** The budget numbers fit with wide margins. The cost is machine and proof work, not arithmetic.

Path shorthand: P = `submission/ShrincsGolfCandidate` in pr414, Q = the same in master883.

**Parent parameters and coordinate conventions**
- pr414's pad leaves are secret pad leaves (`padLeafM`), not zero nodes: `P/Bgs4/Scheme.lean:439-447`, machine `P/Bgs4/Machine/BuildTreePad.lean:1-20`. Keygen = 416·941 + 96·7 + 511 = 392,639. The "zero node" text at `Params.lean:82-83` is a stale comment.
- The submitted program is not `Images.submission`. `submission/Solution.lean:10-32` uses `CompactKeygenBgs4.Compact.submission`: a 484-byte recursive keygen (`Compact.lean:8-37`), A = 484 + 6,449 + 4,981 = 11,914, certificate carried over by `CompactKeygenBgs4/Certificate.lean`.
- pr414 has no `SignCompact.lean` (883 has one). Here `PUB_BYTES = S_BYTES` and `widen = id` (`PublicWire.lean:16-20`).
- The five nodes are in node-height coordinates. In `wireH` coordinates they are (4,14), (4,15), (5,6), (6,2), (7,0).

**Q1 · Sign budget**
- How the proof is built: each attempt is a product of per-layer factors, `HB` (`BudgetsSign.lean:152-159`) = `htSf l`·`zSign^htTreeCost l` + a failure term. Its real version gives affine bounds a0+b0X (fresh) and a2+b2X (danger) in `BudgetsSignNum.lean`. Across attempts there is a potential `Ujt j`, indexed by the number of path rejections j < 50 (`BudgetsSignPot.lean:16,25,79`), with Ω·Λ^t above that (`BudgetsSignMain.lean:212`).
- Signing moment: `zrR` = 80000237/80000000 (`BudgetsSignNum.lean:27`) times `Ujt 0` = 134811357773117/2^31 (`BudgetsSignPot.lean:26`). Product = 62,776.62 = 2^15.93794. Room = 2^16/product = **1.043956** (2^0.0621).
- 883: product 65,133.65 = 2^15.99112, room 1.006177.
- Layer 3 is already charged at the full-tree cost, `htTreeCost 3` = 392,639 (`BudgetsQueries.lean:486-490`), through `compBlocks_htLayerSignM_le` (:492) at `BudgetsSign.lean:236-248`. The actual skip_top signer spends 392,216. 883's figure is also the full tree: 394,507 (`Q/Bgs4/Params.lean:310-314`).
- Extra cost E is therefore measured against 392,639:
  - full build with the target, root not hashed: 392,638, E = −1;
  - skip build + path completion (408 chain steps + 6 leaf blocks + ≤8 ancestors) + 12-block recomputation of kr: 392,650, E = +11.
  - The extra over skip is htV + 6 + 8 = 422 (423 with the root), not 526. Even E = 526 only costs a factor of 1.00156.
- Search factor E[z^3T], z = 2^(16/3,744,996): 1.0011385 at p=1/128, 1.0005689 at 1/64, 1.0022795 at 1/256.
- With E = +11 and p = 1/128 the combined factor is 1.00117 against room 1.0440: **fits**. 883 at p = 1/64 needs about 1.0006 against room 1.0062: **fits**.
- The layer-3 tree is built at most once per call, only after layer 3's counter succeeds (`Scheme.lean:588-604`).
- `zTr 3` appears only in the full-success terms of a0 and a2. So scaling a0, a2, `Ujt` and Ω by F keeps every `LevelOK`, `growing_G2/G3` and `Ujt_JJ_eq`; the final check becomes F·zrR·Ujt0 ≤ 2^16.
- Lemmas to change: `hgs` inside `V_signHtLoopE_attempt` (`BudgetsSign.lean:188,236-248`), then copies of `V_attempt` (:516), `V_trial_step` (:538), `V_loop_bound` (`BudgetsSignMain.lean:295`) and `V_signIdeal_le` (:403). These are stated for the parent's `signHtLoopE`/`signIdeal`.

**Q2 · Keygen budget**
- `keygenIdeal` = `treehashM … 3 0 none none 9 0` (`Scheme.lean:535-537`); `compBlocks` = `KEYGEN_PAD_BLOCKS` = 392,639 (:1391, :1460). The compact keygen spends the same, by its `sameProjection` lemma in `CompactKeygenBgs4/Certificate.lean`.
- Tail keygen K = 392,640 (one extra root hash). With zk = 2^(48/395,263), E[zk^T] = 1.010891 / 1.005416 / 1.022022 for p = 1/128, 1/64, 1/256.

| Tree | K | p | Total exponent | Margin to 16 |
|---|---|---|---|---|
| pr414 | 392,640 | 1/128 | 15.90945 | 0.0906 |
| pr414 | 392,640 | 1/64 | 15.90162 | 0.0984 |
| pr414 | 392,640 | 1/256 | 15.92525 | 0.0748 |
| 883 | 394,508 | 1/64 | 15.97723 | 0.0228 |
| 883 | 394,508 | 1/128 | 15.98507 | 0.0149 |
| 883 | 394,508 | 1/256 | 16.00086 | **does not fit** |

- Completeness: the parent's `total_tail` (`BudgetsCompleteness.lean:1629`) is 4·2^-299 + 2^-150 + 2^-129, leaving 2^-129. A cap of 12,288 misses with probability 2^-139.04: fits.

**Q3 · Frames**
- Handle frame: `wireH 3 c 7 5 kl kr` = `wireCircuit 1 KIND_H_HT 3 c 7 5 0 [kl,kr]` (`Wire.lean:232`). Word 0 is the header (`packHdr0`, :123-131), word 1 is `BitVec.ofNat 64 c` (:225).
- kl = node(448..479), kr = node(480..511). A second pad-only subtree is [416,448), at wire (4,13). The 883 tree has the same handle.
- The tree word at layer 3 is always 0. Keygen passes 0 (`Scheme.lean:536`). Sign and verify compute tree = (pos/2^28)/2^9 with pos a `BitVec 37` (`Codebook.lean:1249`), which is 0 (`Scheme.lean:546-549, 690-693`).
- The decoder requires word1 < 2^htTreeBits 3 = 1 (`Security/Circuit.lean:616`; `Params.lean:70-74`). So every c ≥ 1 is a fresh oracle point outside the parent's model. The word is 64 bits wide: c < 2^64.
- Pad leaves depend only on skSeed and the oracle (`Scheme.lean:429-431`). The verifier never hashes the handle; it receives it as a sibling for targets 384..415.

**Q4 · Wire**
- The Merkle region is the last on the wire: slot k at 18094 + 121k (`SchemeCodec.lean:210-212`), then the pad bit 23055 (`Params.lean:321,327`), which `decodeSig` rejects if set (`SchemeCodec.lean:220`).
- Slot 40 is layer-3 auth[8], the root's child (`SchemeCodec.lean:494-506`; `htAuthBase 3` = 32). Its raw bits are [22934, 23055).
- The last byte, bits 23048..23055, holds slot-40 raw bits 114..120 plus the pad bit, so the agreed field is 7 bits.
- How a node is split: `merkleNodeOf a` = a[0..119] + (a[128..191] mod 134)·2^120 (`Params.lean:551`). On the wire, lo121 = node mod 2^121 is raw; hi = node/2^121 < 67 goes into SMALL as digit 182 (`SchemeCodec.lean:129-134, 228`).
- Natural field: node bits 114..120 = lo1 bits 50..56, mask 0x7F<<50.
- Bit 120 is the parity of (a[128..191] mod 134). Since 2^64 mod 134 = 84 is even, that parity is exactly uniform, so Pr[hit] = 1/128 exactly.
- 883: radix 138 (`Q/Bgs4/Params.lean:215`), 2 pad bits (:236-242). Slot 40 is [22941, 23062) and the last byte is raw bits 115..120 plus 2 pad bits, so a 6-bit field. 2^64 mod 138 = 52, so that field is exactly uniform too.
- Verifier fit at S = 2,881: blocks 2,362 ≤ 2,363; proven cycles 536,447 (`VERIFY_CYCLES_MAX`, `VerifyProof.lean`) ≤ 576,200.

**Q5 · Machine code**
- **(a) Building a layer tree.**
  - Sign: `ht_build_tree` is iterative with a height-indexed stack, `TSTACK[h]` at 0x1600+32h; left roots are pushed (`BuildTreeSub.lean:225-248`).
  - From the push/merge structure (not proven), the end of a layer-3 build should leave kl, s6, s7, xL in `TSTACK[5..8]` and the right spine's left siblings in `TSTACK[0..4]`. kr is never stored, but it is padLeaf(511) + 5 merges = 12 blocks.
  - In skip mode, ancestors of the target are pushed as zero (`BuildTreeSkip.lean:4-7`).
  - The parent's spec exposes none of this. It only gives `TStackPreservedFrom` (`BuildTreeSub.lean:854-912`; `BuildTreeDefs.lean:473`).
  - Submitted keygen: a recursive routine at pc 0x1030 with x18 = height, x19 = index (`TreeRunner`, `Refinement.lean:1414-1420`, private). The five nodes come from five direct calls costing 392,635 blocks, no hook needed.
- **(b) Merged versus skip.**
  - There is one per-layer `jal ht_build_tree` at sign word 291 (0x148c; `SignHt.lean:569, 638`).
  - The choice is code, not a table: `beq s1,3` tests at rel 85, 108-110, 180-181 and 191-200 (`BuildTreeSub.lean:7-9, 394, 502, 549`).
  - Patching the skip tests breaks the shared layout, whose segments are pinned to keygen code slices (`BuildTreeDefs.lean:28-37`). The alternative is a trampoline at word 291.
- **(c) Verify.**
  - The single `jal ht_ver_tree` is at verify word 318 (`0x7b8000ef`, `VerHtLoop.lean:237-239`).
  - auth[8] is read from NARR slot 179 (AB_3 = 171).
  - The PK check is at word 323 (`VerHtLoop.lean:8-20`).
- **(d) Sizes.**
  - Images: 1,440 / 6,449 / 4,981 bytes (`Images.lean:566-577`).
  - Proof file lines:

    | Area | Files (lines) |
    |---|---|
    | Keygen | `Refinement.lean` 1,806 |
    | Shared tree build | `BuildTree` 597, `BuildTreeDefs` 1,203, `BuildTreeLeaf` 1,975, `BuildTreeSub` 1,390, `BuildTreePad` 482 |
    | Sign top layer | `BuildTreeSkip` 1,442, `BuildTreeSign` 608, `SignHt` 1,213, `SignStart` 608, `SignProof` 355 |
    | Verify tail | `VerHtLoop` 1,285, `VerTree` 2,954, `VerifyProof` 1,148 |

- **What carries over from our old patches.**
  - Old hook points: sign word 44 (the L3 cache build) and verify word 352; the search read the cache at 0x80000, which no longer exists.
  - Port with edits: `match_search` (radix 134, field `srli 50`/`andi 127`, inputs from `TSTACK` or scratch) and `verify_tail` (slot 179, word 318), with their `Search*` and `VerifyTail` proofs.
  - Write new: the sign trampoline and keygen glue, and our `Keygen`, `KeygenLayout` and `Submission` modules.
  - Redo on the new files: our patches of `SignHt`, `SignProof`, `VerHtLoop`, `VerTree`, `VerifyProof`, `Images`, `AutoLayout`.

**Q6 · Security frame**

| Identifier(s) | Status in pr414 |
|---|---|
| `IdealSecure`, `footprint`, `extend`, `tableDraw`, `calls`, `security_of_ideal` | Unchanged: `Security/FiniteTable.lean` is byte-identical (:73, :295, :338, :374, :602, :774) |
| `BlindSim2899A.lean` | Byte-identical; our `tailDomain` patch still applies, but it names `buildL3CacheM` |
| `M_WOTS` (`Frame.lean:32`), `bgs4Layout` | Unchanged |
| `idealProgram`, `keygenIdeal`, `signIdeal`, `signIdealPlain`, `verifyIdeal`, `bgs4Sizes` ⟨2882⟩, `M_FTS` = 2^25 | Same name and shape, new bodies (`Scheme.lean:535, 655, 666, 709, 724`) |
| `Ext2899.BlindGame2899.*` | 10 files changed; the names we use keep their signatures (identifier scan) |
| `Ext2899.BlindSim2899.*` | B1, B2, B3, C and Sign files changed |
| Our `WotsPatch2899` patch | The patched clause `(l=3 ∧ 7≤h)` is gone, replaced by a `topRootSite` disjunct (`Disclosed2899` :345); `decodeHWots0` gone |
| `IdealSecure2899Final` | Now a 65-line assembly; `ideal_secure_2899_of_O` is gone, replaced by `IdealSecureV5:774` |
| `Fwots`, `prTailHyp_sampleEnv`, `r97Cost_le_two`, `beta2899`, `r97Cost_Pfam_le_beta` | Moved to `IdealSecureV5` (:77, :458, :607, :631, :636) and made `private`; `r97Cost_Pfam_le_beta` gains hOcc and hPair hypotheses |

- Constants changed in `Ext12/MaxForm2899Closure.lean`: θ = 2^-80 (:333), q ≤ 2^-96 (:347), stated per-query bound 0.99605·2^-127 (:272).
- Of the 716 parent names our Tail7 modules use: 70 are gone (the cache: `buildL3CacheM`, `buildTreeCacheM`, `MerkleTree`, `L3CacheSlot`, `sibNodeM`; and the carry codec: `auth38Carry`, `withAuth38`, …), 36 changed their signature text, 610 are the same.

**VERDICT: GO-WITH-RISKS**

Three largest risks, in order:
1. **Signer interior nodes.** The new family has no L3 cache, the signer's layer 3 is skip_top, and `ht_build_tree`'s spec says nothing about `TSTACK` contents. Getting kl, s6, s7, xL needs either a new right-spine `TSTACK` lemma or a re-proved patched `ht_build_tree`, plus path-completion code and proof (≤422 blocks).
2. **Security chain.** The parent's final chain is private in `IdealSecureV5` with new hypotheses. Our `Back`, `BackFinal`, `WPot`, `WPT`, `Static` and `StaticNoHandle` must be rebuilt, and the `WotsPatch2899` patch redone on the `topRootSite` form.
3. **Sign budget proof.** The search now sits inside the per-attempt lemma, not before the loop as on the old parent. That needs copies of about five parent lemmas plus a scaling lemma; the numbers themselves fit about 25 times over.

Module count (identifier scan, an estimate): of 70 overlay files, about 30 port with small edits and about 40 need rewriting.

Things that make it cheaper:
- The budget already charges the full layer-3 tree, so the extra deterministic cost is at most +11 blocks.
- The 7-bit field (6 bits on 883) is exactly uniform, so Pr[hit] = 1/128 exactly.
- kr costs 12 blocks to recompute.
- The submitted keygen is recursive, so the five nodes cost five calls and no hook.

Nothing found makes the technique impossible.

Not determined:
- `TSTACK` contents at the end of a build: inferred from the code structure, not proven.
- Whether de-privatized copies of `IdealSecureV5` and `Refinement` compile.
- pr414's exact per-query slack: only the stated 0.99605 is known, the other terms were not evaluated.
- 883's machine and security files beyond its parameters and budgets.
