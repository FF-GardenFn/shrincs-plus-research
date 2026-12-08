Working notes from the build of the 2,822-byte signer; kept for their technical detail.

# Package 3: signer, row 2,822

All paths in the table are under the 2,825-byte entry's `submission/ShrincsGolfCandidate/M167_2832/Machine`. The word source is the primary signer. No fallback words or pilot parameters are used. The new ideal and machine dependencies are absent and the Lean files have not been elaborated in this workspace.

| File | Change and reason |
|---|---|
| SVSignCode.lean (new) | Checks literal slices on the supplied row image before the combined submission exists. The complete entry and cumulative-builder word lists, the entry jump, DP-A immediate, finish jump, two-limb remainder helper, dispatch, staging and splice loops are covered. |
| L3HeapProof.lean | `buildL3Heap_spec` simulates `buildL3HeapOrdM`; its previous register, memory, hash, optional raw-root and cost postconditions are retained. Top selection belongs to its caller. |
| SgIdealInv.lean | Based on the keygen draft of `SgIdealInv.lean`. Retains the ordinary builder and heap, BGS, chain and WOTS range arguments. Replaces the draft `L3Spine` by `Scheme.PadSpine 3`: interval, parent and right become `w.path 0/1/2`; the draft `searchL3SpineM` becomes `searchPadM 3 0 (topInputs hp)`. The machine helper still returns an **optional raw** digest; the public selected builder has the SPEC's dependent `L3RootOutput`. New selection, capture, parsed-attempt and retry proofs preserve both abort and retry. Encodability is on the staged Wide proxy. |
| SVTopSearch.lean (new) | Relocatable two-join `SimRun`, including the two-limb mod-161 subroutine, exact query order, cost, and three-slot commit. The zero test occurs before the trial loop. Proves one nonzero iteration and inducts on remaining fuel before specializing; the witness passed to the continuation is the one committed. |
| SgTrialCommon.lean | `SignCode` binds the negative-status hook and dispatch. `SgLoopEnv` refers to the selected heap and its matching targets, A=(11,43,418), B=(11,53,471) and independent memo bitmaps. The four-layer factorization splits permanent abort, retry, and success. `parsedSigInMem_of_bgs_ht` still joins the complete quantities and stores **q**, not q′ or z. |
| SgAttemptStep.lean | The signed branch at 1234 takes both negative returns to 12c8. The −1 status reaches 369c; −2 reaches 12bc with the same draw, rejection count and memo predicates. Retry 0–3 takes the live memo/count paths. Per admitted attempt: ≤1,740,000,000 steps/cycles. |
| SgTrialLoop.lean | Variable-fuel induction. A lower abort returns none with zero further steps; only a WOTS rejection increments the rejection count. A fast draw still costs ≤250 cycles. |
| SgPackSigCommon.lean | `SigBytesAt` names the retained Wide encoder. The nine bit-index guards use `WIDE_BYTES`; the auth0 high radix for the three retuned layers is 209. |
| SgPackSigHorner.lean | Updates the head-radix bound to 2,721,772. The conditional Horner correctness proof uses the new table read and keeps the arbitrary-input step bound. |
| PackSigProof.lean | Wide SMALL-byte extraction and both final Wide buffer theorems. The 2,825-byte packer still terminates on arbitrary parsed input; byte correctness requires its encodability premise. `SgPackSigR0.lean` and `SgPackSigFields.lean` require no change: the Wide encoder alias is definitional. |
| SVCompact.lean (new) | Runs the two-limb divide and carries the shift across the limbs. Dividing the actual two input words also specifies arbitrary out-of-range scratch values. Calls the Wide packer once. Three forward loops delete Wide bytes 2190, 2325 and 2565: 134 / 239 / 259 survivors. Includes the terminal jump and a byte-precise frame, including neighbours in the boundary words. |
| SignProof.lean | Starts at 1000, builds the ordinary heap, handles both top stops, and queries the salt only on success. Reuses the live 96-bit salt, target setup, hash/memo checks and both halt sequences. Composes parsed simulation with staged encodability and compact mapping. Public output type is `Option CompactSig`. |

## Interfaces for keygen and the other machine packages

Open the row root, `Scheme`, and the usual live `Machine` namespaces. These are source signatures with proof bodies omitted. The retained `L3HeapInMerkle.freeze` does not require a fixed oracle.

```lean
theorem L3HeapInMerkle.freeze {hp : L3Heap} (h : L3HeapInMerkle hp) (w : PadSpine 3)
    (hi : InMerkle (w.path 0)) (hpar : InMerkle (w.path 1)) (hr : InMerkle (w.path 2)) :
    L3HeapInMerkle (hp.freeze w)

theorem buildL3HeapM_eq_ord (binding : TopBuildEquation) (seed : BitVec 128) (root : Bool) :
    buildL3HeapM seed root = (do
      let res ← buildL3HeapOrdM seed false
      match ← searchPadM 3 0 (topInputs res.1) with
      | .exhausted => pure .exhausted
      | .found w =>
        let hp := res.1.freeze w
        let raw ← selectedRoot hp root
        pure (.found (hp,raw)))

theorem idealInv_buildL3HeapM (laws : TopEquations) (binding : TopBuildEquation)
    (skSeed : BitVec 128) (computeRoot : Bool) :
    IdealInv (fun r => match r with | .exhausted => True | .found res => L3HeapInMerkle res.1)
      (buildL3HeapM skSeed computeRoot)

theorem eval_after_top {α : Type} (h : Hash) (hp : L3Heap) (miss : OracleComp HashSpec α)
    (hit : PadSpine 3 → L3Heap → OracleComp HashSpec α) :
    evalWithAnswerFn h (do
      match ← searchPadM 3 0 (topInputs hp) with
      | .exhausted => miss
      | .found w => hit w (hp.freeze w)) =
    (match topResult h hp with
     | .exhausted => evalWithAnswerFn h miss
     | .found w => evalWithAnswerFn h (hit w (frozenTop hp w)))
```

The unchanged ordinary builder postcondition and the invariant for a selected layer are:

```lean
theorem buildL3Heap_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (computeRoot : Bool)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x520#64)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = (if computeRoot then 1#64 else 0#64))
    (hsk : SkSeedInMem s skSeed) :
    SimRun image s (buildL3HeapOrdM skSeed computeRoot) BL3_MAX_STEPS
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
        (computeRoot = true → ∃ pk, res.2 = some pk ∧
          t.getMem ADDR_HOUT = pk.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = pk.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = pk.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = pk.extractLsb' 192 64) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (bl3Range sp) s t ∧
        c.steps ≤ BL3_MAX_STEPS ∧
        c.cycles ≤ BL3_MAX_CYCLES ∧
        c.blocks = (if computeRoot then 392639 else 392638) ∧
        c.calls = (if computeRoot then 390079 else 390078))

theorem idealInv_signHtLayerM (laws : LayerEquations) (skSeed : BitVec 128) (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap)
    (gd : GoodDigest) (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    IdealInv (fun res =>
      ∀ r a0 s1 chs mks lN rN, res = .found (some (r, a0, s1, chs, mks, lN, rN)) →
        r < htMaxCtr ly ∧ a0 < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1 ∧ (∀ x ∈ chs, InChain x) ∧ (∀ x ∈ mks, InMerkle x))
      (signHtLayerM skSeed l3Heap gd ly curLeft curRight)
```

`SVTopSearch.searchRange` is [1000,1060), [50060,50070), [500e0,500f0), [501e0,501e8). All three unchanged high bits and padding words follow from the frame. `SearchPost` returns the selected heap, its Merkle bound and `(w.path 2).toNat % 161 = hp.topLeft.toNat % 161`. A zero hit preserves every memory word. Exhaustion returns the original heap and `MemEqOutside hashBufRange s u`. `ExecCost` fields are (steps, cycles, blocks, calls); costs here stop **before** the exit jump.

| Stop | PC | Steps | Cycles | Blocks = calls |
|---|---|---:|---:|---:|
| zero hit | comPC + 24 | 27 | 51 | 0 |
| first positive hit t | comPC + 24 | 97t + 32 | 373t + 56 | 2t |
| 32,767 nonzero misses | sPC + 144 | 29 + 97·32767 | 53 + 373·32767 | 65534 |

```lean
theorem residue161 (n : Node) (hn : InMerkle n) :
    rv64_remu (rv64_remu (nodeLo0 n) 161#64 + rv64_remu (nodeLo1 n) 161#64 * 121#64) 161#64 =
      BitVec.ofNat 64 (n.toNat % 161)

theorem search_spec {image : Image} {sPC hmmPC hnmPC comPC : Word}
    (laws : TopEquations) (hc : SearchCode image sPC hmmPC hnmPC comPC)
    (hp : L3Heap) (hpM : L3HeapInMerkle hp) (s : MachineState) (hpc : s.pc = sPC)
    (hmem : L3HeapInMem s hp) :
    SimRun image s (searchPadM 3 0 (topInputs hp)) SEARCH_MAX_STEPS (SearchPost sPC comPC hp s)
```

`searchCode_SG : SearchCode signImage 0x34bc#64 0x133c#64 0x1308#64 0x3550#64`. The block lists, `call_step` and `beq_step` are public. To construct a KG binding, use `reduceAt_of_call` for each JAL to `CODE_mod161`; `mod161_spec` on its own costs 8/20. A different KG layout may instead prove the corresponding `ReduceAt` fields directly. The result predicates do not use a KG base address.

The pack stages require no successful search for their time/frame guarantees. Encodability is needed only for the output bytes. The stage-to-rejoin bound includes the Wide packer and the full 2,534-cycle splice.

```lean
theorem stage_spec {image : Image} (code : CodeAt image 0x369c#64 packCode)
    (div : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (p : ParsedSig) (s : MachineState) (pc : s.pc = 0x369c#64) (pm : ParsedSigInMem s p) :
    ∃ k c t, Steps image s k c t ∧ k ≤ 660 ∧ c ≤ 666 ∧
      t.pc = SG_PC_pack_sig ∧ t.getReg .x1 = 0x36cc#64 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1090,0x10a0)] s t ∧ ParsedSigInMem t (staged p)

theorem compact_spec {image : Image} (hc : CodeAt image 0x36cc#64 spliceCode)
    (s : MachineState) (hpc : s.pc = 0x36cc#64) :
    ∃ t, Steps image s 2534 2534 t ∧ t.pc = 0x12cc#64 ∧
      RegsPreserved [.x5,.x6,.x7] s t ∧
      (∀ j < 2822, t.getByte (BitVec.ofNat 64 (80+j)) = s.getByte (BitVec.ofNat 64 (80+wideIndex j))) ∧
      MemEqOutside [(0x8d8,0xb60)] s t ∧
      (∀ p < 2^64, p < 0x8de ∨ 0xb56 ≤ p →
        t.getByte (BitVec.ofNat 64 p) = s.getByte (BitVec.ofNat 64 p))

theorem pack_compact_spec (bits : CompactBits) {image : Image} (ps : PackSigCode image)
    (code : CodeAt image 0x369c#64 packCode) (splice : CodeAt image 0x36cc#64 spliceCode)
    (div : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64) (p : ParsedSig)
    (sp : Word) (h8 : sp.toNat % 8 = 0) (hlo : 0x100080 ≤ sp.toNat) (hhi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (pc : s.pc = 0x369c#64) (hsp : s.getReg .x2 = sp)
    (ro : RodataAt s) (pm : ParsedSigInMem s p) :
    ∃ k c t, Steps image s k c t ∧ k ≤ 48194 ∧ c ≤ 58200 ∧ t.pc = 0x12cc#64 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (packCompactRange sp) s t ∧
      (Encodable (wideForPack p) → readBuffer t 80 S_BYTES = encodeCompactSig p)
```

## Interfaces for the join

`signIdeal_eq_map_parsed` is a program equality; mapping changes the return wire but adds no query. `sign_execSim` preserves the identical sequence of queries and its public postcondition includes exact compression counts. `sign_fixedQueries` projects that simulation to the full ordered list of frames. `sign_hashCalls` compares counts directly on `submission.run`; `(sign_execSim sk msg laws).hashCalls_eq h` remains available on `Riscv.execute`. `SignLaws` arguments are explicit: their statements and expected producers are in NEEDS.md. `sign_bounded` has no such parameter.

```lean
theorem signIdeal_eq_map_parsed (sk : SecretKey) (msg : Message) :
    Option.map encodeCompactSig <$> signIdealParsed sk msg = signIdeal sk msg

theorem idealInv_signIdealParsed (laws : TopEquations) (binding : TopBuildEquation) (layers : LayerEquations) (sk : SecretKey) (msg : Message) :
    IdealInv (fun opt => ∀ ps, opt = some ps → Encodable (wideForPack ps)) (signIdealParsed sk msg)

theorem sign_execSim_parsed (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    ExecSim
      (fun e opt blks _ =>
        e.cycles ≤ SIGN_MAX_CYCLES ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some ps => e.exit = .success ∧
            (Encodable (wideForPack ps) → readOutput submission.sizes submission.layout .sign e.state = encodeCompactSig ps))
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdealParsed sk msg)

theorem sign_execSim (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    ExecSim
      (fun e opt blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        match opt with
        | none => e.exit = .failure
        | some sig => e.exit = .success ∧
            readOutput submission.sizes submission.layout .sign e.state = sig)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign (sk, msg)))
      (signIdeal sk msg)

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg)

theorem sign_fixedQueries (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    fixedQueries h (submission.run .sign (sk, msg)) = fixedQueries h (signIdeal sk msg)

theorem sign_hashCalls (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    hashCalls h (submission.run .sign (sk, msg)) = hashCalls h (signIdeal sk msg)

theorem sign_compBlocks (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions =
      compBlocks h (signIdeal sk msg)

theorem sign_cycles_le (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles ≤ SIGN_MAX_CYCLES

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT

theorem sign_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.run .sign (sk, msg))

theorem sign_termination (h : Hash) (sk : SecretKey) (msg : Message) (laws : SignLaws) :
    let e := evalWithAnswerFn h (Riscv.execute (submission.image .sign) CYCLE_LIMIT
      (initialState submission .sign (sk, msg)))
    e.exit ≠ .unfinished ∧
    (e.exit = .success ↔ (evalWithAnswerFn h (signIdeal sk msg)).isSome)
```

`SIGN_MAX_CYCLES = 51663890233`. The ledger includes the HALT: 3 entry + 74,263,418 ordinary build + (60 + 373·32767) search/rejoin + 130,160 setup + 250·2²⁶ draws + 1,740,000,000·20 admitted attempts + 58,500 finish + 1. No independence, eventual success or `PadGood` premise is needed.

## Checks in this checkout

Compared the sign words with the assembly/listing and the shipped 10,004-byte code stream; compared the 1,040 data bytes. Ran the supplied RV64 word runner on all 20 primary SHA vectors: each of the 2,822 output bytes and the recorded signing cycle, block and call counts matched. Ran the stopped top-search cases (0, 1, 32767, no hit) with exact oracle frames and heap checks; both negative dispatches with memo sentinels; the forward splice with boundary canaries; and staging for ten quotients including carry across limbs, maximal honest q and maximal u128. These are machine/ledger checks, not Lean proof checking. The outstanding Lean checks concern `LayerEquations.factor`, `L3Heap.freeze_level` against the scheme representation, `SVCompact.stage_spec`, and the changed `htSign_spec` and `buildCumA_spec` call shapes.
