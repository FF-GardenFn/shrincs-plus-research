Working notes from the build of the compact verifier interfaces; kept for their technical detail.

# Package 4 dependencies

## Package 1: bind the supplied image and rank routines

`SVVerifyCode.lean` supplies a proof term (no hypothesis) for each slice below. No missing tail `CodeAt` requests. `image2822` in that file abbreviates `ShrincsGolfCandidate.M167_2822.Machine.SVImages.verifyImage`. The verifier proofs use the following definitional equalities from the final binding; if the binding uses a non-reducible wrapper, export the equalities and rewrite at the use sites.
```lean
open ShrincsGolfCandidate.M167_2832.Machine in
example : Images.verifyImage = ShrincsGolfCandidate.M167_2822.Machine.SVImages.verifyImage := rfl

open ShrincsGolfCandidate.M167_2832.Machine in
example : Images.verifyImage.data = ShrincsGolfCandidate.M167_2822.Machine.SVImages.svRodata := rfl
```

The four old layout names whose contents change must agree with the literal lists (after opening `AutoLayout` and `SVVerifyCode`):

```lean
example : CODE_vf_start = CODE_start := rfl
example : CODE_ht_verify = CODE_ht := rfl
example : CODE_build_cum_a = CODE_cum := rfl
example : CODE_unrank_wots_mitm = CODE_unrank := rfl
```

Code witnesses in `Machine.SVVerifyCode` (the hex addresses are byte PCs):

```lean
theorem code_start : CodeAt image2822 0x1000#64 CODE_start
theorem code_ht : CodeAt image2822 0x2474#64 CODE_ht
theorem code_cum : CodeAt image2822 0x1734#64 CODE_cum
theorem code_unrank : CodeAt image2822 0x17ec#64 CODE_unrank
theorem code_expand : CodeAt image2822 0x28b0#64 CODE_expand
theorem code_expand3 : CodeAt image2822 0x28bc#64 CODE_expand3
theorem code_expand2 : CodeAt image2822 0x28d8#64 CODE_expand2
theorem code_expand1 : CodeAt image2822 0x28f4#64 CODE_expand1
theorem code_restore_lower : CodeAt image2822 0x290c#64 CODE_restore_lower
theorem code_restore_top : CodeAt image2822 0x2924#64 CODE_restore_top
theorem code_restore_add : CodeAt image2822 0x107c#64 CODE_VF_restore_add
```

The image retains the live CodeAt slices for the Wide decoder, byte loaders, divmod, check/decode H_msg, BGS, DP, chains and hash helpers. It uses the `dataBase_verify` and `RodataAt` initialization API, including the new `smallHead`, `htMeta` and unchanged H_msg constants on the actual rodata. `VfCommonHelpers` supplies the A=418 table predicate (last prefix 838). Package 1 establishes that predicate through `VfCumAProof.buildCumA_spec` with `Steps image s 12586 20128 t`, frame `[(0x40000,0x43470)]`, and the updated `VfWotsDpProof.dp0RowsCost_A_st/_cyc` for 11,43,418 (≤22,300). The construction retains the live B limits for 11,53,471. The A/B unrank specs must accept these same predicates, with the live 7,200/8,400 or 23,500/33,100 step/cycle ceilings. The package 1 bindings do not change `VfCommonHelpers`.

## DEF: exact additional equations

Under the root scheme/codec names of SPEC §8, supply proofs of the four fields below. These are **explicit arguments**, bundled in `Machine.VfCommonHelpers.VerifyWireLaws`, not axioms. A DEF proof can export the equations independently of any machine import; construct the record on the join side to avoid an import cycle. `decodeStage` covers both bad SMALL and success. `topEq` only requires the equation on the reachable operand range; it uses Euclidean subtraction with no Nat underflow. No axiom or extra ideal lemma about the three zeros is needed: `VfUnpackSigProof.decoded_holes` derives them from the Wide decoder and `expandBit/decodeStage`.

```lean
structure VerifyWireLaws : Prop where
  expandBit : ∀ (c : CompactSig) (i : Nat), i < 8 * WIDE_BYTES →
    (expandWide c).getLsbD i =
      if i / 8 = 2190 ∨ i / 8 = 2325 ∨ i / 8 = 2565 then false
      else c.getLsbD (i - 8 * (if 2565 < i / 8 then 3 else if 2325 < i / 8 then 2
                                           else if 2190 < i / 8 then 1 else 0))
  decodeStage : ∀ c : CompactSig,
    decodeSig (expandWide c) = (decodeCompactSig c).map stageNormalized
  lowerEq : ∀ (y x : Node), y.toNat % 256 = 0 →
    restoreLower y x = y ||| (x &&& 255#129)
  topEq : ∀ (q : Nat) (x : Node) (r : Nat), q < 111 * 2^96 → InMerkle x → r < HMSG_T_MSG →
    restoreTop q x r = authTopReconstruct
      (161 * q + (22 * (x.toNat % 161 + 161 - r % 161)) % 161) r
```

Use SPEC §8's `Sig := Bytes WIDE_BYTES`, `CompactSig := Bytes S_BYTES`, `decodeCompactSig_normalized` and `stageNormalized` (replace only `authTopRem` with `256*p.authTopRem`). Keep the old field layout and decoding operations of `decodeSig : Sig → Option ParsedSig`, `mkDecodedSig`, `smallRadList`, `Encodable` and `authTopReconstruct` on the Wide side. The machine lower-slot proofs do not assume the general Wide encoder zeroes those slots. Staging must project the live `r`, `rHt`, `auth0Rem`, `step1`, `chains` and `merkle` unchanged.

## Scheme, counts and join

Use the §8 `verifyIdeal pk msg raw` and `verifyHtLayerM gd p carryMsg ly hly l r`. The proofs unfold the live monadic definitions with the design's new continuation: BGS first, then each WOTS and auth0 check; lower return in leaf order after restoration; on the top eight ordinary joins, `restoreTop`, then exactly one ordered raw `wireH 3 0 0 8` on success. The ordinary BGS/chain programs and their argument orders stay live. If DEF factors out these continuations, unfold the helper or expose its one-step equation at `verifyIdeal_eq_some` and `hv_layer_spec`; no run of a search or a heap build should be reduced.

SC supplies the already named SPEC §8 count:

```lean
example (h : Hash) (pk : PublicKey) (msg : Message) (raw : CompactSig) :
    compBlocks h (Scheme.verifyIdeal pk msg raw) ≤ VERIFY_COMPS :=
  Scheme.compBlocks_verifyIdeal_le h pk msg raw
```

`VERIFY_COMPS = 2314`. No input required from packages 2 or 3. The final refinement uses `Refines.lean`, including the 564,400 global certificate; see NOTES.md for exact export signatures. The four codec laws are the only extra theorem arguments at the final verifier interface.
