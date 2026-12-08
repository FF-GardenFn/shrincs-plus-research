# Machine-proof map for Match15

Produced by Opus 5.5; kept as produced, not compiled in Lean.

Paths below are relative to `submission/ShrincsGolfCandidate/` in SHRINCS-UpperPad7 unless they start with `ShrincsGolf/`.

**1. Spine**
- FACT: Solution.lean (from the tarball) takes `CompactKeygenBgs4.Certificate.certificate` applied to `Ext2899.FinalAssembly.certificate_of_O` (`Bgs4/Ext2899/IdealSecure2899Final.lean:795`).
- FACT: `certificate_of_O` fills the fields as follows:
  - admission: `Images.admission` by `decide +kernel` (`Images.lean:610`).
  - completeness and budgets: through `OutputRefines` / `CompRefines` (`BudgetsInfra.lean:53,59`). These say the machine's output and compressions equal `idealProgram` (`Scheme.lean:781`) for every fixed hash.
  - cycles, compression limit and termination: from `verify_cycles`, `verify_compressionLimit` and `*_termination`.
  - The machine inputs are `keygen_*` (`BuildTree.lean:528-579`), `sign_*` (`SignProof.lean:337-351`) and `verify_*` (`VerifyProof.lean:1619-1653`).
- FACT: Verify's internal cycle bound is `VERIFY_CYCLES_MAX = 569000` (`VerifyProof.lean:1419`). The block bound is `VERIFY_MAX_BLOCKS = 2367` (`Params.lean:466`).
- JUDGMENT: at S = 2,886 the cycle cap is 577,200 (8,200 of slack) and the block cap is ⌊4121·2886/5024⌋ = 2367, so there is zero block slack.

**2. Proof inventory (lines ÷ instructions)**
- FACT, straight-line: `init_tables` 537/173 ≈ 3.1 (`TablesAndCtrs`).
- FACT, loops without HASH:
  - `UnrankWots` 8158/436 ≈ 18.7
  - `CodebookHelpers` 2940/167 ≈ 17.6
  - `SigMem` 1839/97 ≈ 19
  - `SigPack` 2014/139 and `SigUnpack` 2716/187 ≈ 14.5 each
- FACT, with HASH:
  - `BuildTreePad` 482/41 ≈ 11.8
  - `BuildOneLeaf` 1392/109 ≈ 12.8
  - `BuildL3Leaf` 1365/100 ≈ 13.7
  - `VerTree` 3011/148 ≈ 20
  - `bgs_build_owner` (four files) 4861/234 ≈ 21
  - `ht_build_tree` in three call contexts 7513/294 ≈ 26
  - compact keygen (`Refinement.lean`) 1806/121 ≈ 15
- FACT, top-level glue: sign `_start` 7787/355 words, verify `_start` 6308/370 words.
- JUDGMENT: plan on about 3–5 lines per instruction for straight-line code, 15–20 for loops, and 12–20 for code with HASH calls.

**3. Technique**
- FACT: proofs are reflective symbolic execution, checked by the kernel. `shrincs_block` (`RvTactic.lean:103`) evaluates `symRun` (`Rv.lean:787`) or `pathRun` (`RvPath.lean:29`) and proves the result by `Eq.refl`; soundness is `Rv.lean:1277` and `RvPath.lean:56`.
- FACT: composition is a Hoare-style continuation spec, `SimRun` (`Base.lean:235`), with `bind`, `of_hash`, `steps_then`, `then_steps` and `halt`. `SimRun.halt` (`Base.lean:369`) closes it into the query-lockstep relation `ExecSim` (`Base.lean:115`).
- FACT: frame conditions are `RegsPreserved` and `MemEqOutside`. Routines are made relocatable with `symRun_reloc` (`Base.lean:620`).
- FACT: loops are Nat-inductions over hand-written invariants; a 3-instruction loop costs about 75 lines (`BuildTreePad.lean:156`). Recursion is induction on tree height (`TreeRunner`, `Refinement.lean:1414`).
- JUDGMENT: the best models to copy are `BuildTreePad.lean`, `hbtPadLeaf_spec` at `:235`, for a small routine with a loop and HASH calls, and `CompactKeygenBgs4/Refinement.lean` for a whole program.

**4. Wire format**
- FACT: the layout is fixed in `Params.lean`:
  - `HMSG_CARRY_SLOT` = 39 (`:239`), with 106 raw bits.
  - The bit offsets (`:336-342`) and `PAD_BITS` (`:349`).
  - `merkleRawBits` (`:369`) and `wire_bits` (`:378`).
- FACT: the codec side is `SigCodec.lean` `wirePos`/`wireNb` (`:815-828`) and `sigBit_pad` (`:890`). The pack branch for slot 39 is `ps_c42`, and the copy loop runs over 2888 bytes (`SigPack.lean:1853-1912`).
- FACT: going from 2,890 to 2,889 bytes changed one radix. The codec proofs moved by only +7/−9 (`SigPack`), +11/−15 (`SigUnpack`) and +6/−6 (`SigCodec`). Going from 2,889 to 2,888 was a redesign (+26,513/−18,901 lines in Machine). The `GcTable*` files no longer exist.
- JUDGMENT: dropping bits 16–30 from the middle of slot 39 splits that field, so changing the codec in place costs about 1,500–3,500 machine lines. The expand and compress wrappers cost about 900–1,900 and leave `SigPack`/`SigUnpack`/`SigCodec` untouched. Prefer the wrappers.

**5. Keygen**
- FACT: `sameProjection` requires both keygen runs to simulate the same `keygenIdeal` (`Certificate.lean:35-58`). `Transfer.certificate` needs `same` (`Transfer.lean:120`), and `replace` swaps only the keygen image (`Transfer.lean:9`).
- JUDGMENT: what breaks with a searching keygen:
  - `same` becomes false.
  - The Transfer route is gone, because sign and verify change too.
  - `compBlocks_keygenIdeal` (`Scheme.lean:1476`) and the pointwise keygen budget (`Budgets.lean:127-140`) fail. The README's formula gives a worst case of 494,272 blocks, above the 395,263 budget.
  - `evalWithAnswerFn_keygenIdeal_exists` (`BudgetsCompleteness.lean:142`) fails, since the search can exhaust its caps.
  - `project` and termination survive.

**6. Sign-side top tree (candidate's patched words in brackets)**
- FACT: `htBuildL3Cache_spec` (`BuildL3Cache.lean:818`) assumes the post-order `ht_build_tree`. It must be replaced [0x10b0].
- FACT: `SubtreeCacheAt` treats `.leaf` above height 0 as `False` (`BuildL3Cache.lean:163`), so it needs a variant that allows a pruned pad subtree.
- FACT: these need the physical index:
  - `authPath_slot` (`BuildL3Cache.lean:241-288`)
  - `hsl3AuthLoop_spec` (`BuildL3Leaf.lean:887`) [0x31ec, 0x3204]
  - `htPre` gp = 3 (`SignHtPre.lean:828`) [0x1430]
- FACT: `memoHMsg_spec` (`SignMemo.lean:379`) and `l3TopCarryFn` (`SchemeCodec.lean:264`) test `leaf3 < 256`; the candidate changes this to 224 [0x2da0].
- FACT: the candidate's `match.c` builds the tree level by level, so it queries the hash in a different order from `buildTreeCacheM`.

**7. Refinement components (estimated lines, low–high)**
- P0, ideal prerequisites: ideal programs with the search, in the machine's query order; the wire expand/compress maps and their inverses; block bounds. 1,500–3,500.
- M2 (needs P0): new keygen of about 200–300 instructions (recursive treehash over five aligned real subtrees, pad PRF, two search loops, replay) and its refinement. 2,500–5,000.
- M3 (needs P0): the same builder in sign, relocatable, plus the cache invariant and `SignStart`. 1,300–2,700.
- M4 (needs P0): physical index on the sign side. 600–1,500.
- M5 (needs P0): compress after `pack_sig`, plus `SignFinal`, `SignPackGen` and `SignProof`. 800–1,800.
- M6 (needs P0): expand before the unchanged `unpack_sig`, plus `VerifyProof` words 0–2. 600–1,300.
- M7 (needs P0): physical index and 15-bit restore hook in the `VerTree` auth loop, plus `VerHtLoop`. 1,400–3,000.
- Other components: M1 (`Images`, `AutoLayout`, `CodeAt`, S = 2886, C = 577,200), 200–600; M8 (verify cycles and blocks), 200–500; M9 (final assembly), 100–300.
- JUDGMENT: total machine work is about 7,700–16,700 lines. M2 through M7 depend on P0 and assume relocatable routine specifications.

**Verdict on compiled code**
- JUDGMENT: compiler output is provable in principle. The executor covers RV64IM in full (`Rv.lean:446-522`); `auipc`/`jalr` cannot be relocated but can run at a fixed PC.
- JUDGMENT: it is impractical here. It means about 1,416 new instructions at 15–25 lines each (21,000–35,000 lines), invariants over spilled registers and pointer aliasing, re-proving helpers (`makeleaf`/`combine`) that duplicate already-proved routines, and an ideal rewritten to the level-order query sequence.
- JUDGMENT: rewrite the new code by hand in the parent's style, calling the proved routines (`ht_build_one_leaf`, `run_chain`, `hout_red`).
