Working notes from the build of compact verification for row 2822; kept for their technical detail.

# Package 4: compact verification, row 2822

These are the verifier sources for the assembled primary image. The unit of correspondence is an oracle query with its actual frame; the PK comparison uses the low 128 bits of the **raw** last answer. The compact record carries q′, but a successful Wide unpack leaves **256 q′** in the two words at 0x1090. The VM never normalizes that slot in place. No signing, key generation, image/layout, or certificate source was edited.

| Machine file | Change and reason |
|---|---|
| SVVerifyCode.lean | Eleven hypothesis-free CodeAt witnesses against SVImages.verifyImage. Includes the changed start, HT, cumulative and unrank bodies, the four expansion entries and three restoration entries. The second entry in vf_start has its own 21-word list. |
| SVExpand.lean | Proves a backward copy for variable remaining length, preserving the unread prefix. Instantiates it for 259, 239, 134 bytes, interleaves the three zero stores and proves the seven byte regions of expandWide. No assumptions on the contents of the unused three destination bytes. Exactly 2,539 steps/cycles; only x5–x7 and aligned words in [0x8d8,0xb60) may change. |
| VfCommonHelpers.lean | Compact boot buffer and new rodata; preserves the live SigInMem used by unchanged routines and adds WideSigInMem/StagedSigInMem. Defines ExpandedLowerZeros and the four explicit ideal-codec obligations. Shape-A cumulative entries use sum 418, indices 0…838 and [0x40000,0x43470); DigestInMem.carry is still the word at 0x1108. |
| VfDivmodLimbsProof.lean | Wide byte bounds and the new 10-digit head product. The 40/39/30/20/11/2/1-limb shortcuts and terminal overflow-word bound apply to every integer below 2^1336, including SMALL ≥ product. wideSmallProduct derives the total divisor from the actual list of digits. |
| VfUnpackSigLoops.lean | The 42-limb input and head/radix divisions read the Wide buffer. The variable-length invariants and the quotient in the terminal limb are retained. |
| VfUnpackSigSmall.lean | Threads Wide through every loader/loop and retains the nonzero-leftover rejection before any hash. Uses the revised product/prefix bounds. |
| VfUnpackSigR2.lean | Transports the 96-bit salt and middle bits across writes against WIDE_BYTES. The R2 and SMALL byte offsets refer to expanded memory. |
| VfUnpackSigR0c.lean | Reconstructs the 134 chain-like slots from the Wide 15-byte fields and their middle/high digits. |
| VfUnpackSigR0m1.lean | Reconstructs the 37 Merkle slots and five 13-byte carry fields at their existing physical offsets; the first carry remains staged. |
| VfUnpackSigProof.lean | unpackSig_spec still specifies the arbitrary Wide decoder (34,000 steps, 49,000 cycles). decoded_holes extracts bits in the two Merkle fields and the carry; unpackCompact_spec composes expansion and Wide decode, including the failure branch, normalized record, zeros and joint memory frame. |
| SVRestore.lean | vf_lower_spec returns the restored low limb, unchanged high limbs and pointer; 6 cycles on layers 0/1, 4 on layer 2, no stores. vf_restore_spec discards the staged low byte across the word boundary, computes d from both limbs modulo 161, and proves both add-with-carry products. Failure at 2870 leaves all RAM intact; success at 2788 creates NodeAt at 1340. From 2924 these paths take exactly 41 steps/77 cycles on failure and 44 steps/80 cycles on success. Both preserve sp and callee-saved registers and make zero queries. |
| VfHtVerifyClimbLoop.lean | The ordinary loop excludes layer 3, k=8 and returns InMerkle for the computed half. hv_mk_top_spec handles that last iteration: it reads the digest carry, restores, and either fails or performs exactly one ordered final hash. |
| VfHtVerifyClimb.lean | Splits the travelling-node fetch at the 2818 detour; 281c still reads the high limbs. Orders the restored pair using the actual leaf bit. At the top it derives q′ < 111·2^96 from Wide encodability, then uses the two-limb words already present in RAM. Extends clobbers and the AUTH_TOP footprint. |
| VfHtVerifyLayer.lean | Uses DPA (11,43,418), DPB (11,53,471), carries the staged/semantic views and the two proven lower zeros, and integrates both restore outcomes into the layer query sequence. Chain transport is by variable-count induction. |
| VfHtVerifyProof.lean | Four layers return an optional raw digest. No input AUTH_TOP node. The frame includes [0x1340,0x1358); the 272-byte stack footprint is unchanged. Bounds: 87,096 steps and 336,896 cycles. |
| VfStartStages.lean | Replaces early reconstruction with vf_skip_spec at 1078; preserves all registers/memory in one step. Updates DP/cumulative staging, ideal boundedness and composition with the four-layer option. |
| VerifyProof.lean | Compact entry, staged BGS transport by induction, carry through BGS/DP to HT, exact-call/count equality and 547,491 cycles including HALT. The compression bound uses the §8 SchemeCounts theorem. |

## Join interface

Namespace `ShrincsGolfCandidate.M167_2832.Machine.VerifyProof`. Supply the same explicit `wire` to each export. Its four independent codec equations are in NEEDS.md. The outer size and all machine inputs use the compact `S_BYTES`. Types below use the same opened namespaces as the source.

```lean
theorem verify_execSim (wire : VerifyWireLaws) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    ExecSim
      (fun exec ok blks _ =>
        exec.exit = (if ok then .success else .failure) ∧
        exec.compressions = blks ∧
        exec.cycles ≤ 547491)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify (msg, pk, raw)))
      (verifyIdeal pk msg raw)

theorem verify_output (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
      evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> verifyIdeal pk msg raw)

theorem verify_compressions_eq (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions =
      compBlocks h (verifyIdeal pk msg raw)

theorem verify_compressions (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS

theorem verify_cycles (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 547491

theorem verify_hashCalls (wire : VerifyWireLaws) (h : Hash) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    hashCalls h (submission.run .verify (msg, pk, raw)) =
      hashCalls h (verifyIdeal pk msg raw)

theorem verify_bounded (wire : VerifyWireLaws) (msg : Message) (pk : PublicKey) (raw : CompactSig) :
    AllQueriesBounded (submission.run .verify (msg, pk, raw))
```

The certificate cycle target follows by transitivity:
```lean
example (wire : VerifyWireLaws) (h : Hash) (m : Message) (pk : PublicKey) (s : CompactSig) :
    (evalWithAnswerFn h (submission.run .verify (m, pk, s))).cycles ≤ 564400 :=
  (verify_cycles wire h m pk s).trans (by decide : 547491 ≤ 564400)
```

## Shared proof interfaces

`VfCommonHelpers.SigInMem` has its live layout, including Wide encodability. The staged view and zero facts are separate: arbitrary Wide decoding cannot provide the latter.
```lean
abbrev WideSigInMem := SigInMem
abbrev StagedSigInMem (s : MachineState) (p : ParsedSig) := SigInMem s (stageNormalized p)
def ExpandedLowerZeros (p : ParsedSig) : Prop :=
  (p.merkle ⟨12, by decide⟩).toNat % 256 = 0 ∧ (p.merkle ⟨21, by decide⟩).toNat % 256 = 0
```

```lean
theorem vf_expand_spec (wire : VerifyWireLaws) (C : CompactSig) (s : MachineState)
    (hpc : s.pc = 0x28b0#64) (hraw : readBuffer s 80 S_BYTES = C) :
    ∃ t, Steps verifyImage s 2539 2539 t ∧ t.pc = 0x1ccc#64 ∧
      readBuffer t 80 WIDE_BYTES = expandWide C ∧ RegsPreserved [.x5,.x6,.x7] s t ∧
      MemEqOutside [(0x8d8,0xb60)] s t

theorem decoded_holes (wire : VerifyWireLaws) {raw : CompactSig} {p : ParsedSig}
    (hdec : decodeCompactSig raw = some p) :
    (stageNormalized p).authTopRem % 256 = 0 ∧ ExpandedLowerZeros p

theorem unpackCompact_spec (wire : VerifyWireLaws) (raw : CompactSig) (s : MachineState)
    (hpc : s.pc = 0x28b0#64) (hro : RodataAt s) (hraw : readBuffer s 80 S_BYTES = raw)
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hlo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    let sp := s.getReg .x2
    ∃ t st cyc, st ≤ 36539 ∧ cyc ≤ 51539 ∧ Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeCompactSig raw with
       | none => t.getReg .x10 = 0#64
       | some p => t.getReg .x10 = 1#64 ∧ StagedSigInMem t p ∧ NormalizedEncodable p ∧
           (stageNormalized p).authTopRem % 256 = 0 ∧
           (p.merkle ⟨12,by decide⟩).toNat % 256 = 0 ∧
           (p.merkle ⟨21,by decide⟩).toNat % 256 = 0) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1060,0x10e0),(0x1800,0x3560),(sp.toNat-80,sp.toNat),(0x8d8,0xb60)] s t
```

`VfHtVerifyProof.htVerifyIdealM gd p carryMsg bgsL bgsR : OracleComp HashSpec (Option (BitVec 256))`. The first failure stops the program. On a success `VfHtVerifyProof.htVerify_spec` relates all four words of HOUT to that raw answer; the entry compares the first two to PK. `SVRestore.vf_lower_spec`, `SVRestore.vf_restore_spec` and the full `htVerify_spec` are internal to this chain; other packages do not need to supply any machine simulation premise for them.

## Validation and remaining limits

All eleven word lists match the 1,633-word check-in and the assembled listing (all 71 listed verify patches/tail words are covered). The host word runner accepted all 20 primary-row SHA vectors, matching recorded cycles 510,461–516,790 and 2,314 blocks/2,294 calls. Replaying docs/reference.py against the VM matched all 45,880 ordered frames, byte for byte. Thirteen additional complete scripted runs matched every reference frame, verdict and count, including rejection at each of the four rank checks and each auth0 check, as well as the 2,313-block late top miss. It checked three overlapping splice patterns with nonzero trailing bytes, all three lower-layer branches, and 24 top cases (both sides, high/low own halves, word and Merkle bounds). From 2760 the cost is 83 on success and 80 on failure, and failure leaves the prior AUTH_TOP untouched. P−1/P/P+1/2^1336−1 at the compact SMALL offset returned 1/0/0/0 with zero hashes.

All eight limb-shrink inequalities also passed independent integer arithmetic checks. These are checks of the words and constants, not Lean elaboration. The Lean obligations include `SVVerifyCode` against the supplied image, then `decoded_holes`/`vf_expand_spec` and `digit_words`/`vf_restore_spec`, and the staged transports and the shape of `verifyHtLayerM`. The current checkout lacks the new Scheme and package-1 binding/rank files; no whole-entry compilation or certificate result is claimed.
