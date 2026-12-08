Working notes from the build of lower signing on the 2,822-byte image; kept for their technical detail.

# Package 2: lower signing on the 2,822-byte image

The proof stops at the return from `ht_sign`. Its normal result contains full opening fields for the later compact encoder. A WOTS miss carries the layer to the caller; an exhausted lower pad carries no opening and forbids another attempt.

| File | Change and reason |
|---|---|
| SVLowerCode.lean | Concrete `CodeAt` proofs against the sign image in M167_2822: the three changed routine slices, both hook words, both appended routines, and their basic blocks. PC offsets index words from 0x1000. |
| SgHtSubtreeBase.lean | `RightSpineAt` gives the ten physical reads of the search; `ReturnedRows` records the two operands at each observed internal node. Split the old epilogue at instruction 82 and add the retain code to `HtSubtreeCode`. The outer `htsRange` is unchanged. Each internal node has four extra ordinary instructions and cycles. |
| SgHtSubtreeRec.lean | The right operands in a5:a6 survive HASH and projection. `hts_retain_step` stores them at F+48/+56, replays ra, and rejoins 2b5c. `hts_rec_ep` takes 24 instructions/27 cycles and changes only [sp−16,sp) relative to its entry, including on a rightmost unwind. |
| HtTreeSignProof.lean | `rightWalkM` inspects the returned operands of the right child, once. `rightWalkM_project` forgets the labels as an equality of oracle computations. The height-five frontier is ordinary (`rightWalkM_below`). `htSubtree_right_spec` returns the stack evidence and positive-height range facts; `htSubtree_right_half_spec` specializes this to the projection of SPEC’s `htSubtreeCapM … 9 512`; `htSubtree_positive_spec` forgets the labels and `htSubtree_spec` restores the old caller interface. `captureRows` uses physical (height,index) keys. |
| SVLowerSearch.lean | Runs 359c through 2f54 or 30c8. One trial does four merges with the fixed lefts, saves the *incoming* node in each dead frame, and compares Y.lo to L.lo. Induction on remaining fuel carries PC, trial counter, fixed-input memory and the first result. `selectedAuth` rewrites slot 8/7/6/5 only on the matching positive right opening; `patch_array` preserves its third word by the old/new Merkle bounds. `successWrites` gives the exact permitted footprint: on a bypass or zero hit only P+128 is stored; positive hits may also change the hash/retired frames and, on a right opening, the chosen two auth words. On exhaustion, auth and the ordered pair are untouched. |
| SgHtSignGrind.lean | Adds `retain` and `lower` to `HtSignCode`. Keeps the counter loop and its fuel variable, and supplies the sum-418 DPA table to the unrank call on a hit. |
| SgHtSignBody.lean | Keeps the original calls at 2f34/2f4c. Only the second call on layers 0/1 needs captures. Layer 2's ideal uses two ordinary subtrees and the four-cycle bypass. On success, the old copy routine sees the selected auth, and the next layer sees (L,Y). On −2 the proof stops before storing a pair or calling the copy/split tail. Top signing consumes the supplied selected heap. |
| SgHtSignLayer.lean | Factors the scheme at one layer through its sibling, WOTS counter and body. Its result is the specified `PadResult (Option HtOut)`. Both early exits reach 30c8 with distinct x10 values; success reaches the layer-loop increment. |
| HtSignProof.lean | Threads all three cases through the four layers and the same register-restoring epilogue. The outer `callerClob`, `htSignRange`, saved ra, and successful output memory shape are unchanged. |

The exact detour charge excludes the input J at 2f50 and includes the replayed SD/rejoin or the abort jump. Disabled: 4 cycles, 0 queries. Candidate zero: 7 cycles, 0 queries. Positive hit at `t`: `4*t` calls and blocks; `8+754*t` cycles for lf<512, else `20+6*(8-patchHeight lf)+754*t`. Exhaustion: 131068 calls **and** blocks, `10+754*32767` cycles. Per-layer ceilings (steps/cycles): 0 and 1: 93000000/342400000; 2: 61004000/272004000; 3: 173000000/658400000. The complete HT simulation uses 421000000 steps and a 1620000000-cycle bound; use that HT ceiling inside MACHINE.md’s 1740000000-cycle whole-attempt ledger.

## Join interface

In namespace `ShrincsGolfCandidate.M167_2832.Machine.HtSignProof`, with the opens in that file:

```lean
abbrev HtAllOut := List Nat × List Nat × List Node × List Node × List Node

inductive HtSignResult where
  | ok (value : HtAllOut)
  | retry (layer : Nat)
  | abort

def signHtAllM (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (bgsL bgsR : Node) :
    OracleComp HashSpec HtSignResult := do
  match ← signHtLayerM skSeed l3Heap gd 0 bgsL bgsR with
  | .exhausted => pure HtSignResult.abort
  | .found none => pure (HtSignResult.retry 0)
  | .found (some (r0, a0, s0, c0, m0, l0, r0n)) =>
    match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
    | .exhausted => pure HtSignResult.abort
    | .found none => pure (HtSignResult.retry 1)
    | .found (some (r1, a1, s1, c1, m1, l1, r1n)) =>
      match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
      | .exhausted => pure HtSignResult.abort
      | .found none => pure (HtSignResult.retry 2)
      | .found (some (r2, a2, s2, c2, m2, l2, r2n)) =>
        match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
        | .exhausted => pure HtSignResult.abort
        | .found none => pure (HtSignResult.retry 3)
        | .found (some (r3, a3, s3, c3, m3, _, _)) =>
          pure (HtSignResult.ok ([r0, r1, r2, r3], [a0, a1, a2, a3], [s0, s1, s2, s3],
            c0 ++ c1 ++ c2 ++ c3, m0 ++ m1 ++ m2 ++ m3))
```

```lean
theorem signAttemptM_eq_bind_signHtAllM (skSeed : BitVec 128) (l3Heap : L3Heap)
    (r : RVal) (gd : GoodDigest) :
    signAttemptM skSeed l3Heap r gd = (do
      let topSib := l3Heap.topSib gd.lf3.val
      let authTopRem := (authTopStrip topSib).1
      let ((bgsL, bgsR), step1Guard, bgsEdges, bgsMerkle) ← bgsSignFtsM skSeed gd
      match ← signHtAllM skSeed l3Heap gd bgsL bgsR with
      | .abort => pure PadResult.exhausted
      | .retry fl => pure (PadResult.found (Sum.inl fl))
      | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
        pure (PadResult.found (Sum.inr (encodeCompactSig (mkParsedSig r rHts authTopRem a0Rems
          (step1Guard :: s1s) (bgsEdges ++ htChs) (bgsMerkle ++ htMks))))))
```

```lean
theorem htSign_spec {image : Image} (hc : HtSignCode image) (eqs : PadEquations) (layerEq : LayerEquation)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (bgsL bgsR : Node) (sp : Word)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = nodeLo0 bgsL) (ha1 : s.getReg .x11 = nodeLo1 bgsL)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (ha3 : s.getReg .x13 = nodeLo0 bgsR) (ha4 : s.getReg .x14 = nodeLo1 bgsR)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    SimRun image s (signHtAllM skSeed l3Heap gd bgsL bgsR) 421000000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | .abort => t.getReg .x10 = 0xfffffffffffffffe#64
         | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
         | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 421000000 ∧
        c.cycles ≤ 1620000000)
```

The following are the exact contracts at the two intermediate joins (same opens as their files). In `SVLowerSearch`, `LowerPost` names the PC/register/auth/cost invariant so callers do not need to unfold the paid search:

```lean
def LowerPost (p : Word) (ly lf : Nat) (right : Node) (xs : List Node)
    (s u : MachineState) (res : PadResult (PadSpine ly)) (c : ExecCost) : Prop :=
  RegsPreserved callerClob s u ∧ MemEqOutside (lowerRange p) s u ∧
  (match res with
   | .exhausted => u.pc=0x30c8#64 ∧ u.getReg .x10=0xfffffffffffffffe#64 ∧
       MemEqOutside (scratch p) s u
   | .found w =>
     let y := selectedRight right w
     u.pc=0x2f54#64 ∧ u.getReg .x10=nodeLo0 y ∧ u.getReg .x11=nodeLo1 y ∧
       u.getReg .x12=w64 (nodeHiBit y) ∧ u.getMem (p+128#64)=nodeLo0 y ∧
       NodeArrayAt u ADDR_SG_AUTH (htHeight ly-1) (selectedAuth lf xs w) ∧
       MemEqOutside (successWrites p lf w) s u) ∧
  c.steps ≤ c.cycles ∧ c.cycles=lowerCycles lf res ∧ c.cycles ≤ lowerBudget ly ∧
  c.blocks=4*lowerPaid res ∧ c.calls=4*lowerPaid res

theorem lower_search_spec {image} (eqs : PadEquations) (hc : LowerCode image)
    (hl : HtLeafCode image SG_PC_hout_nodem) (ly tree lf : Nat) (l r : Node) (rs : RightRows)
    (p : Word) (hp : Stack p) (hly : ly < 3) (hlf : lf < htN ly) (s : MachineState)
    (pc : s.pc=0x359c#64) (sp : s.getReg .x2=p) (lyreg : s.getReg .x20=w64 ly)
    (tr : s.getReg .x21=w64 tree) (lfreg : s.getReg .x22=w64 lf)
    (half : s.getReg .x18=w64 (2^(htHeight ly-1)))
    (lo : s.getReg .x10=nodeLo0 r) (hi : s.getReg .x11=nodeLo1 r) (top : s.getReg .x12=w64 (nodeHiBit r))
    (left : s.getMem (p+104#64)=nodeLo0 l) (xs : List Node)
    (auth : NodeArrayAt s ADDR_SG_AUTH (htHeight ly-1) xs)
    (positive : ∀ k, 0<k → k<xs.length → InMerkle (xs.getD k 0))
    (cap : ly < 2 → RightSpineAt p s rs ∧ ∀ k, 5 ≤ k → k ≤ 8 → InMerkle (rs k).1 ∧ InMerkle (rs k).2) :
    SimRun image s (selectM ly tree l r rs) (lowerBudget ly) (LowerPost p ly lf r xs s)
```

In `SgHtSignLayer`:

```lean
theorem hs_one_layer_spec {image : Image} (hc : HtSignCode image)
    (eqs : PadEquations) (layerEq : LayerEquation)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest) (carry : Word)
    (ly : Nat) (curL curR : Node) (sp192 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp192.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp192.toNat) (hspHi : sp192.toNat + 192 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x54#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hgd : DecodedHMsgAt s gd carry)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp192) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (hcur : hsCurPair s sp192 curL curR) :
    SimRun image s (signHtLayerM skSeed l3Heap gd ly curL curR) (hsLayerStepBound ly)
      (fun t res c =>
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerRange ly sp192) s t ∧
        (match res with
         | .exhausted => t.pc = 0x30c8#64 ∧ t.getReg .x10 = 0xfffffffffffffffe#64
         | .found none => t.pc = SG_PC_ht_sign + 0x3c4#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly
         | .found (some (ctr, a0Rem, s1Nd, restChs, midAuth, nextL, nextR)) =>
           t.pc = SG_PC_ht_sign + 0x3b4#64 ∧
           ctr < htMaxCtr ly ∧
           t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
           t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
           NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) s1Nd ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) restChs ∧
           NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) midAuth ∧
           (ly < 3 → hsCurPair t sp192 nextL nextR)) ∧
        c.steps ≤ hsLayerStepBound ly ∧
        c.cycles ≤ hsLayerCycBound ly)
```

Other public proof entry points (qualified relative to the Machine namespace):

```lean
#check SVLowerCode.codeAt_subtree
#check SVLowerCode.codeAt_sign
#check SVLowerCode.codeAt_unrank
#check SVLowerCode.codeAt_retain
#check SVLowerCode.codeAt_lower
#check SgHtSubtreeBase.ReturnedRows.spine
#check SgHtSubtreeRec.hts_rec_ep
#check HtTreeSignProof.rightWalkM_project
#check HtTreeSignProof.rightWalkM_below
#check HtTreeSignProof.htSubtree_right_spec
#check HtTreeSignProof.htSubtree_right_half_spec
#check HtTreeSignProof.htSubtree_positive_spec
#check HtTreeSignProof.htSubtree_spec
#check SgHtSignGrind.htSignCode_SG
#check SgHtSignGrind.hs_grind_hit_spec
#check SgHtSignBody.hs_body_l012_spec
```

## Validation

The checked-in 2822 signer reassembles byte-for-byte. All 29 concrete CodeAt statement slices agree with that binary and the applicable entries of row2822.lst. The real RV runner passed 25 scripted lower cases using the independent reference's wire builder: both searched layers at every interval boundary, zero, a later hit, last hit, exhaustion including the caller's failed HALT, and the layer-2 bypass. It checked exact costs, ordered frames and writes, including padding. A separate run of the retain hook checked its two stores, restored ra, unaffected registers, no hashes and five cycles. Two complete ordinary right halves checked the independently indexed labels against all 511 postorder merge frames, the 16 retained limbs and the returned root: layer 0 / lf 511 gave 452415 blocks and 449855 calls; layer 1 / lf 991 gave 451474 and 448919.

These checks do not establish a Lean build. No Lean/lake executable is installed here; the checkout still has the old Scheme, image binding, and DPA unrank spec. The pure hypotheses and the package-1 rebindings are itemized in NEEDS.md.
