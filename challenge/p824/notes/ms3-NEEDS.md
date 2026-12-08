Working notes from the build of the 2,822-byte signing interfaces; kept for their technical detail.

# Package 3: integration dependencies

This pass has no new axiom, admitted Lean proof or assumed machine simulation. The source tree still contains the old Scheme, old image binding and the old `htSign_spec`. The four propositions below are explicit, purely ideal parameters of `SignProof.SignLaws`. Instantiate them once at the join; they do not depend on a hash, key, message, search success or runtime budget. The programs are compared before evaluation: a statement only about the return value under one fixed hash is insufficient.

## Package 1 (images, rodata, rank)

No missing sign-tail word lemma: `Machine.SVSignCode` checks its own literal operands against the provided `M167_2822.Machine.SVImages.signImage`. The proof requires `Machine.Images.signImage` bound to that image, and `AutoLayout.CODE_sg_start` and `AutoLayout.CODE_build_cum_a` definitionally equal to `SVSignCode.startCode` and `SVSignCode.cumCode`. The static `SignCode` bundle then works without a rewrite or a new axiom. Retain the original concrete CodeAt exports for the ordinary builder, hash/projection pair, dividers, packer, byte store, SMALL muladd, other search-independent helpers and the edited `htSignCode_SG` bundle. No KG image binding is needed here.

Image layout: compact sign output `Bytes S_BYTES`, at 80; SP and DATA_BASE = fffbf0; 1,040 rodata bytes. `RodataAt.of_writeBytesAsWords` must describe this image's new data. In Lean, after opening the live namespaces:

```lean
RodataAt.of_writeBytesAsWords (s : MachineState) :
  RodataAt (s.writeBytesAsWords DATA_BASE ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata)

SgWotsCumAProof.buildCumA_spec {image : Image} {base : Word}
    (hc : CodeAt image base CODE_build_cum_a) (s : MachineState) (hpc : s.pc = base)
    (hdp : Dp0TableAt s ADDR_DP0_A 11 43 418) :
    ∃ t, Steps image s 12586 20128 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved buildCumAClob s t ∧ MemEqOutside [cumARange] s t ∧ CumATableAt t
```

Retain the HMSG divisor read (128500), Shape-B DP (11,53,471), SMALL head reads and disjointness/frame projections from the existing signatures. If the rank module still exposes the loose existential cost wrapper, use the exact-cost theorem at the single call in `sg_setup_mid`.

## DEF/SC (structural equalities and range)

These are the exact types consumed. In the first three blocks, open the module root, Wire, Scheme and `Machine.SgIdealInv`. The helper definitions named in them are public in that file. The direct proofs of `buildL3HeapOrdM`, the heap shapes, freeze and its three slots remain in the form used by the keygen proof. The specialised layer-3 zero-fuel equation already has the SPEC name `padNonzeroM_zero_eq`; it is used directly. Specialise `padNonzeroM_succ_eq` and expand the *two* wire frames to discharge `succ`.

```lean
structure TopEquations : Prop where
  succ (i : PadInputs 3) (fuel t : Nat) : padNonzeroM 3 0 i (fuel+1) t = (do
    let (a,b) ← trialPairM (i.basePath 0) (i.sibling 0) (i.sibling 1) t
    if (merkleNodeOf b).toNat % 161 = i.left.toNat % 161 then
      pure (.found (topWitness t (i.basePath 0 ^^^ BitVec.ofNat 129 t) (merkleNodeOf a) (merkleNodeOf b)))
    else padNonzeroM 3 0 i fuel (t+1))
  baseline (hp : L3Heap) : searchPadM 3 0 (topInputs hp) =
    if hp.topRight.toNat % 161 = hp.topLeft.toNat % 161 then
      pure (.found (topWitness 0 ((hp.level 6).getD 7 0) ((hp.level 7).getD 3 0) hp.topRight))
    else padNonzeroM 3 0 (topInputs hp) (PAD_TRIALS-1) 1
```

The true branch below uses the raw digest on the **selected**, ordered pair. The false branch returns unit. `ordinaryL3HeapM` is the live 512-leaf/eight-level construction with neither a top search nor a raw-root query. The bridge in `buildL3HeapM_eq_ord` unfolds just that outer constructor.

```lean
def TopBuildEquation : Prop := ∀ seed root, buildL3HeapM seed root = (do
  let hp ← ordinaryL3HeapM seed
  match ← searchPadM 3 0 (topInputs hp) with
  | .exhausted => pure .exhausted
  | .found w =>
    let frozen := hp.freeze w
    let raw ← selectedRoot frozen root
    pure (.found (frozen, raw)))
```

Layer decomposition: `layerView` uses the two captured subtrees in execution order, reads keyed nodes at (height, index), leaves the left half unchanged, selects the right half and corrects the sibling at the corresponding height. For 2, the captured program can project to its ordinary fast path. For 3, use the frozen heap and the chain-skip leaf. `projection` erases captures as an OracleComp equality; `captured` and `path` ask only for in-range nodes, for all possible answers in a run. The fixed-oracle `eval_htSubtreeCapM_spec` and `eval_frozenPath` alone are not these structural lemmas. A machine-independent proof can establish the range clauses by induction on the respective recursive definitions.

```lean
structure LayerEquations : Prop where
  factor (s : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (ly : Nat) (left right : Node) : ly < 4 →
    signHtLayerM s hp gd ly left right = layerView s hp gd ly left right
  projection (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) (h base : Nat) :
    Prod.fst <$> htSubtreeCapM s l u f ds sib a h base = htSubtreeM s l u f ds sib a h base
  captured (s : BitVec 128) (l u f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node) (h base : Nat) (ha : InMerkle a) :
    IdealInv (fun out => ∀ p ∈ out.2, InMerkle p.2) (htSubtreeCapM s l u f ds sib a h base)
  path (l u : Nat) (i : PadInputs l) (hd : ∀ j, InMerkle (i.basePath j)) :
    IdealInv (fun r => match r with | .exhausted => True | .found w => ∀ j, InMerkle (w.path j))
      (searchPadM l u i)
```

Compact bit indexing (open `Machine.SVCompact`). `wideIndex j` uses offsets 0 on `[0,2190)`, 1 on `[2190,2324)`, 2 on `[2324,2563)` and 3 on `[2563,2822)`. This is a codec projection for arbitrary Wide bytes: the surviving byte's bit position is unchanged. The existing Wide encoder is still called `encodeSig`; the machine abbrev `encodeWide` is definitionally that encoder. `encodeCompactSig p` is the SPEC's `compactWide (encodeSig (wideForPack p))`.

```lean
def CompactBits : Prop := ∀ (w : Sig) (i : Nat), i < 8*S_BYTES →
  (compactWide w).getLsbD i = w.getLsbD (8*wideIndex (i/8) + i%8)
```

The join uses **interface signatures** of the following types; the proof does not declare them:

```lean
rowTopEquations : SgIdealInv.TopEquations
rowTopBuild : SgIdealInv.TopBuildEquation
rowLayerEquations : SgIdealInv.LayerEquations
rowCompactBits : SVCompact.CompactBits
```

Use `⟨rowTopEquations, rowTopBuild, rowLayerEquations, rowCompactBits⟩ : SignProof.SignLaws`. If the DEF definitions use a different interior factoring, prove these against the concrete programs; do not normalize a full search or introduce an unconditional oracle or signature assumption.

## Package 2 (four-layer return)

`SgTrialCommon` consumes `HtSignProof.signHtAllM` as the four `signHtLayerM` calls, with exactly this constructor/payload layout. The name of the result type is unimportant to elaboration; the inferred constructors are used.

```lean
inductive HtAllResult where
  | abort
  | retry (layer : Nat)
  | ok (fields : List Nat × List Nat × List Node × List Node × List Node)

signHtAllM (seed : BitVec 128) (hp : L3Heap) (gd : GoodDigest) (left right : Node) :
    OracleComp HashSpec HtAllResult
```

A WOTS miss at layer `l` is `.retry l`; pad exhaustion is `.abort`. Do not change the 4/4/4/83/33 lengths or slot order in `HtSignOkMem`. Carry `HtSignCode`'s lower-search slices in the package bundle. The exact theorem shape used follows; a smaller numeral in the fuel/step/cycle positions also works with the upper-bound proofs.

```lean
theorem htSign_spec {image : Image} (hc : HtSignCode image)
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
    SimRun image s (signHtAllM skSeed l3Heap gd bgsL bgsR) 1620000000
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htSignRange sp) s t ∧
        (match res with
         | .abort => t.getReg .x10 = -2#64
         | .retry fl => fl < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 fl
         | .ok (rHts, a0Rems, s1s, htChs, htMks) =>
           t.getReg .x10 = 0xffffffffffffffff#64 ∧ HtSignOkMem t rHts a0Rems s1s htChs htMks) ∧
        c.steps ≤ 1620000000 ∧
        c.cycles ≤ 1620000000)
```

The `htSignRange` preservation proof uses MACHINE's published ten RAM intervals plus the 960-byte stack interval. In particular [1090,10a0) and both memo maps are outside it; the selected full top quotient remains available after return. No assumption about the result of either lower search is required.

## Key generation and package 4 / JOIN

Key generation can use `SVTopSearch.search_spec` with its own `SearchCode image sPC hmmPC hnmPC comPC`; the relative branch targets and the three modulus-call continuations are part of that structure. Its two exit jumps are image-specific. The signing proof stops before them. There is no imported KG simulation. The sign proof does not depend on verifier expansion, restoration, the verifier bound, or any certificate.
