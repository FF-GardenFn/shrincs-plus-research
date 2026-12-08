Working notes from the build of the lower signing proof interfaces; kept for their technical detail.

# Package 2: lower signing dependencies

## Package 1: image, layout and rank interfaces

No lower word list remains to be supplied. `SVLowerCode` states the concrete `CodeAt` facts without hypotheses using the supplied literal image. The code bundles use those facts directly and require these bindings to be definitionally equal (namespace aliases only for the display):

```lean
open ShrincsGolfCandidate.M167_2832.Machine
open ShrincsGolfCandidate.M167_2822.Machine
-- Expected conversions after owner 1's image/layout change:
example : Images.signImage = SVImages.signImage := rfl
example : AutoLayout.CODE_ht_subtree = SVLowerCode.subtreeWords := rfl
example : AutoLayout.CODE_ht_sign = SVLowerCode.signWords := rfl
example : AutoLayout.CODE_unrank_wots_mitm = SVLowerCode.unrankWords := rfl
```

Retain the old leaf/hash and divmod CodeAt names and addresses. `htLeafCode_SG` must be for the rebound signer. Keep `RodataAt` and its read/frame interface, with htMaxCtr=(680443,680443,733984,2721772); `CumATableAt` has the new table ending at 838. The old enclosing disjointness bound 0x43490 suffices. This is the exact unrank primitive called from 2f10 (the only changed table argument is A):

```lean
theorem unrankWotsMitM_spec {image : Image}
    (hcode : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm)
    (hdm : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64)
    (ly rank : Nat) (hly : ly < 4) (hrk : rank < N_HTX ly)
    (s : MachineState) (hpc : s.pc = SG_PC_unrank_wots_mitm)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 418)
    (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hspLo : 0x100000 ≤ (s.getReg .x2).toNat) (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 ly)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rank)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rank / 2 ^ 64)) :
    let digs := unrankWots ly rank
    ∃ st cyc t,
      Steps image s st cyc t ∧
      cyc ≤ 50000 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 112, (s.getReg .x2).toNat), (0x1260, 0x1318)] s t ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat digs 21) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs)
```

## Ideal side / integration: pure monadic equations

The public proof arguments are `eqs : SVLowerSearch.PadEquations` and `layerEq : SgHtSignLayer.LayerEquation`. There is no machine premise in either. Instantiate them once at the join using the incoming scheme lemmas. The variable-fuel law must hold **before evaluation** in the free oracle computation: equality just for a fixed hash or of output distributions cannot be substituted here. Code below uses the opens of the named source files.

In `SVLowerSearch`:

```lean
structure PadEquations : Prop where
  succ : ∀ ly tree l r rs fuel t, ly < 2 → 0 < t → t + fuel < PAD_TRIALS →
    padNonzeroM ly tree (inputs ly l r rs) (fuel+1) t =
      (candidate ly tree rs t >>= fun v =>
        if v.2.2.2.2.toNat % 256 = l.toNat % 256 then pure (.found (spine ly t v))
        else padNonzeroM ly tree (inputs ly l r rs) fuel (t+1))
  entry : ∀ ly tree l r rs, ly < 2 →
    searchPadM ly tree (inputs ly l r rs) =
      (if r.toNat % 256 = l.toNat % 256 then pure (.found ⟨0,(inputs ly l r rs).basePath⟩)
       else padNonzeroM ly tree (inputs ly l r rs) (PAD_TRIALS-1) 1)
```

Here `inputs` takes L, the ordinary Y and the retained rows; its baseline path starts at D and ends at Y. `candidate` constructs the four tagged wire queries (k=5,6,7,8 and parent=15,7,3,1), `spine` records the tweak and all five labels. The proof uses §8's `padNonzeroM_zero_eq` directly. The successor equation is the four-join specialization of `padNonzeroM_succ_eq`; entry exposes the additional single `searchPadM` baseline test. These equations do not require a least-winner existence hypothesis, bounded evaluation, memoization or PadGood.

In `HtTreeSignProof`:

```lean
def CaptureEquation : Prop :=
  ∀ (seed : BitVec 128) (ly tree f : Nat) (ds : WotsDigits) (sib : Nat) (a : Node),
    ly < 2 →
    (fun v => (v.1,captureRows v.2)) <$> htSubtreeCapM seed ly tree f ds sib a 9 512 =
      rightWalkM seed ly tree f ds sib a 9 512
```

This is the needed oracle-program projection of §8's `htSubtreeCapM` (its specified evaluated output lemma alone is weaker). The left and right keys for k=5..8 are (30,31), (14,15), (6,7), (2,3). `captureRows` returns zero outside that interval; `rightWalkM` likewise omits all joins below height five. The root (9,1) is already in the ordinary result. In particular do not recompute D or supply any separately run oracle transcript.

In `SgHtSignLayer`:

```lean
structure LayerEquation : Prop where
  capture : HtTreeSignProof.CaptureEquation
  layer : ∀ seed hp gd ly l r, ly < 4 → signHtLayerM seed hp gd ly l r = rowLayerM seed hp gd ly l r
```

The RHS is defined as follows, to specify precisely the required factorization of the scheme. It uses `rightHalfM` (capturing on 0/1 and ordinary on 2); `lowerBodyM` binds the selected witness once, leaves chains unchanged, substitutes one authentication sibling on a right-side positive hit, appends the correct opposite half, and returns (L,Y). On a miss there is no fabricated witness.

```lean
def rowLayerM (seed : BitVec 128) (hp : L3Heap) (gd : GoodDigest)
    (ly : Nat) (curL curR : Node) : OracleComp HashSpec (PadResult (Option HtOut)) := do
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  let auth0 ← if ly=3 then pure (hp.auth0 lf) else do
    let (raw,_) ← htLeafM seed ly tree (lf ^^^ 1) none
    pure (merkleNodeOf raw)
  let (rem,target) := auth0Strip ly auth0
  let found ← searchLoop (fun ctr => wireHWots ly tree lf ctr curL curR)
    (decodeHWotsTarget ly target) (htMaxCtr ly) 0
  match found with
  | none => pure (.found none)
  | some (ctr,ds) =>
    if ly<3 then finishCounter ctr rem <$> lowerBodyM seed ly tree lf ds auth0
    else do
      let chs ← htLeafSkipM seed 3 0 lf ds
      let (s1,rest) := splitStep1Chain 3 ds chs
      pure (.found (some (ctr,rem,s1,rest,hp.authMid lf,0,0)))
```

Use the live §8 types for PadResult/PadInputs/PadSpine/Captures/HtSubOut/HtOut and `encodeCompactSig` for full openings. The `signAttemptM_eq_bind_signHtAllM` proof unfolds one reached layer at a time, preserving the parsed full top quotient before encoding. If DEF has factored its attempt through additional helper definitions, the join must expose those one-step unfoldings at this proof, not expand the searches.

## Packages 3, 4 and join

Package 3 consumes `htSign_spec hc.hts eqs layerEq …` in SgAttemptStep, with the sum-418 table and the heap returned by successful top selection. Adapt the parsed-attempt factoring in SgIdealInv to the three constructors (success → full parsed opening; retry → `.found (.inl ly)`; abort → `.exhausted`), and handle −2 before pack, reject-count increments, memo writes, or another salt. Replace the old 365000000-step and 1560000000-cycle carry-through constants with 421000000 and 1620000000 respectively. For the enclosing attempt use the executable design’s 1740000000-cycle limit (1680000000 was the live limit); the old 392000000-step attempt limit also needs the increased HT allowance, e.g. 448000000. Package 2 needs no proof from packages 3/4 and no change to Base, MemPreds, LeafHashSpecs or the verifier proof.
