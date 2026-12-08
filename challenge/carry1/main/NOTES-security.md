Working notes from the build of the Carry1 security reduction; kept for their technical detail.

# Carry1 security reduction: proof dependencies and changes from the parent

Modules: `Bgs4/Security/**`, `Bgs4/Ext2899/BlindGame2899/**`, `Bgs4/Ext2899/BlindSim2899*.lean`,
`Bgs4/Ext2899/BlindProjO2*.lean`, `Bgs4/Ext2899/BlindProjH*.lean`, new files under `Carry1/`.
Build: `CARRY_OVERLAY=CH/carry1/main/lean CH/carry1/tools/vmbuild.sh c-bind-m <module>`.

## Compiled modules and dependencies
Core 5c903b9e7; `Security/Circuit`, `BlindGame2899/Localize` and `Security/WaveD/WotsPatch2899` at 634c23f70. The simulation chain includes `BlindGame2899/{Disclosed, Trim, Frame}`,
`BlindSim2899Sign`, `BlindSim2899A`, `B1`…`B4`, `B`, `C`. The port of `BlindSim2899B1.lean` is described below.
- Ported in `main/lean`, each built (exit 0): Circuit, Localize, WotsPatch2899 (rebuild, 634c23f70);
  NoForgery, Overlay, OverlayLaw, SignSecrets (c-bind-m; the last three rebuilt on s-overlay with headers and receipts). `Patch` is NOT overlaid: the leader's file builds unchanged.
- NoForgery: provenance paragraph in the header and `#print axioms` receipts at its end for
  `no_forgery_when_good`, `decodeTargetC_offTraceAns` and the imported theorems
  `localize_core2899`, `localize_forgery2899` (Localize), `verifyHtLoop_backward`, `localize_core`,
  `localize_forgery`, `localize_forgery_eq_honest` (Circuit), `sampleVec_map_equiv`, `decodeValidWots_reencodeWots`,
  `patchWots_law` (WotsPatch2899). Confirming build of NoForgery + OverlayLaw + SignSecrets (with Overlay and the
  committed three as dependencies), 2,741 jobs: `BUILD_EXIT=0 LOG=c-bind-m-20261206T025119.log`;
  0 errors; the stream shows the Overlay and OverlayLaw receipts `[propext, Classical.choice, Quot.sound]`; the
  NoForgery and SignSecrets receipts are only in the log on the VM (the remote script prints `Carry1/` messages
  and the last four lines). No `sorry`, `admit`, `axiom` or forbidden command in the c-bind modules (grep).
- Localize and WotsPatch2899 lack a provenance line in their headers (Circuit has one); none of the three has its own
  `#print axioms` (NoForgery prints theirs).
- The combined IdealSecure2899Final + BlindProjO2Main build (log c-bind-m-20261206T023508) showed failures in
  `CapReduce2899`, `Machine.GcBits` and `Machine.SigCodec`. The first failure within the simulation chain was `BlindSim2899B1`
  (`gcStripSig`, line 227).

### Interfaces used by the simulation and cost proofs
- Planted answer, signed prefix (Overlay, exact): `fullOverlay_wireHWots (hmWots : mWots ≤ 2 ^ 24) base ω w
  (c : Fin (htSearchCap mWots w.l.val)) (hc : inSearchPrefix (decodeHWots0 w.l.val) (htSearchCap mWots w.l.val)
  (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (ω.wotsRaw w)) c.val) :
  fullOverlay base ω (wireHWots w.l.val w.tree.val w.leaf.val c.val (honestMsgPair ω.v w).1 (honestMsgPair ω.v w).2)
  = carryShift w.l.val (topDigitV ω.v w) (ω.wotsRaw w ⟨c.val, _⟩)`. General form `fullOverlay_of_wotsFrame base ω
  (h : wotsFrame q = some (w, c, lt, rt))`: the `dite` on `(lt, rt) = honestMsgPair ω.v w ∧ inSearchPrefix
  (decodeHWots0 …) … c`, shifted raw answer if true, `base q` if false. So a fresh (off-prefix) layer query
  answers `base q` UNSHIFTED; the simulator's record of it is the inverse shift `(carryShift w.l.val (topDigitV ω.v
  w)).symm (base q)`, and `decodeTargetC_eq_decodeHWots0_symm (topDigitV_lt ω.v w)` turns the verifier's target
  decode of `base q` into the reference decode of the record (O's `tag4Ans`, `B1:412-469`).
- The signer's search over the overlay (SignSecrets): `honestWotsSearch_fullOverlay` keeps the leader's
  statement; `plantedWots ω l pos = firstSome (decodeHWots0 l.val) …` over the RAW prefix (the reference decoder
  at digit 0); `firstSome_carryShiftC (hc : c < htDigitRadix l) k raw` is the bridge.
- The verifier side (NoForgery): `no_forgery_when_good`'s `hWots` is `… → decodeTargetC w.l.val (topDigitV v w)
  (h_real q) = some cw0 → …`; the off-trace answer is `offTraceAns = BitVec.allOnes 256`
  (`decodeTargetC_offTraceAns l c : decodeTargetC l c offTraceAns = none`).
- For `BlindProjO2SiteCost` (fixed-pair mass, the HWots API in `carry1/lean/ShrincsGolfCandidate/Carry1/HWots.lean`,
  generic in a ranking `E`, instantiated at `Carry1.wotsRanking` through `Carry1/Ranking.lean`):
  `card_decodeTarget_eq_some E l c (hc : c < carryT l) v (hv : wotsValidX l v) : (univ.filter (decodeTarget E l c
  · = some v)).card = WOTS_HIT_K * 2 ^ 120` and `probEvent_uniform_decodeTarget_le E l c v : Pr[decodeTarget E l c
  · = some v | $ᵗ BitVec 256] ≤ fr WOTS_HIT_K (2 ^ 136)` (no range hypothesis); `carryT_eq_htDigitRadix`. These
  bounds apply when `queryBadO` and the site cost use `decodeTargetC l (topDigitV …)` at the fixed pair.

### Simulation dependencies: `BlindSim2899B1` … `C` and earlier family `O` (#403)
Name map O → here: `auth0CarryOf` → `topDigitV`; `auth0CarryOf_lt` → `topDigitV_lt`; `decodeHWotsTarget` →
`decodeTargetC` (`Carry1`); `decodeHWotsTarget_carryShift l c hc` → `decodeTargetC_carryShift hc y` (implicit
`l c`); `decodeHWotsTarget_eq_decodeHWots0_symm l c hc` → `decodeTargetC_eq_decodeHWots0_symm hc y`; `decodeHWots0`
and `carryShift` keep their names (`decodeHWots0` is WotsPatch2899's, `carryShift` is `Carry1`'s). The construction uses G's gate
carry (`detAns`, `decodeHMsg`, `tag3 : List (RVal × Message × BitVec 256)`); O instead uses
`decodeHMsgTarget l3CarryOf` / `Option GoodDigest`.
- B1: line 227 `gcStripSig` → `topStripSig`. The planted answer (O 412-414): prefix test on `decodeHWots0 w.l.val`,
  answer `some (carryShift w.l.val (topDigitV ω.v w) (ω.wotsRaw w ⟨c, …⟩))` (matches `fullOverlay_of_wotsFrame`).
  `recordBadDet` (O 451): the fresh-query record is `tag4Ans := (w, (carryShift w.l.val (topDigitV ω.v w)).symm y)
  :: st.tag4Ans`; THIS is where the inverse-shift history lives. `finalBad` (O 469): `decodeHWots0 p.1.l.val p.2
  = some cw0`.
- B2: `firstSome (decodeHWots0 w.l.val) …` (O 150, 535-547: `firstSome_some_spec (decodeHWots0 l.val)`,
  `decodeHWots0_valid`); the `tag4Ans` invariant is stated on the inverse-shifted base answer `(w, (carryShift
  w.l.val (topDigitV ω.v w)).symm (base q)) ∈ st.tag4Ans` (O 163, 206, 317); the off-prefix test at O 327 is on
  `decodeHWots0`.
- B3: `finalBad` on `decodeHWots0` (O 64). Signed-prefix query (O 118-124): `decodeHWots0` of the raw answer via
  `rw [← decodeTargetC_carryShift (topDigitV_lt ω.v w), hans]`, then `firstSome_eq_of_inSearchPrefix_some
  (decodeHWots0 …)`. Fresh query (O 138-141): `decodeHWots0 w.l.val ((carryShift …).symm (base q)) = some cw0` by
  `rw [← decodeTargetC_eq_decodeHWots0_symm (topDigitV_lt ω.v w)]`, then the record's membership.
- B4, `BlindSim2899` (B): no carry change in O. C: `finalBad` on `decodeHWots0` (O 102).
- Other names B1…C may need: `inSearchPrefix_carryShiftC`, `firstSome_carryShiftC` (Overlay), `offTraceAns`,
  `decodeTargetC_offTraceAns` (NoForgery; the verifier's off-trace answer, all ones).

### `BlindProjO2SiteCost` (imports `SiteMass2899` and `BlindSim2899C`)
G and O differ on 82 lines. The carry changes affect three places; the remaining differences concern O's parameters.
The construction retains G's `m1`, `mC`, `mA`, `418`, `BGS_O_MID` and the `split_ifs with h5 hlt` branch.
- `wotsTarget` (G 508-511): `firstSome (decodeHWots0 w.l.val) …` (was `decodeHWots`; O 509). It is the reference
  (digit-0) search over the RAW answers, the same object as SignSecrets' `plantedWots`.
- `queryBadO` (G 514-532), WOTS clause: `| some (_, cw0) => decodeTargetC w.l.val (topDigitV v w) y = some cw0`
  (was `decodeHWots w.l.val y`; O 526 with `decodeHWotsTarget … (auth0CarryOf v w)`). `v` is `queryBadO`'s own
  argument, so the statement is the fixed pair (target fixed by the circuit values).
- The site cost (G ~1004-1014, O 1025-1036): the event becomes `decodeTargetC w.l.val (topDigitV p.2.2 w) p.1 = some
  cw.2`; since the target depends on the sampled circuit values, the bound uses O's private lemma in place of `probEvent_fst_le`:
  `probEvent_joint_fst_le` (O 712-735; general statement: `(m : ProbComp α) (hm : Pr[⊥ | m] = 0) (P :
  BitVec 256 → α → Prop) (b) (hb : ∀ a, Pr[fun y => P y a | $ᵗ BitVec 256] ≤ b) : Pr[fun p => P p.1 p.2 | $ᵗ … >>=
  fun y => m >>= fun a => pure (y, a)] ≤ b`), with `P y sv := decodeTargetC w.l.val (topDigitV sv.2 w) y = some
  cw.2` and `b := mW`. G's `mW` is already `fr WOTS_HIT_K (2 ^ 136)`, so its `unfold mW WOTS_HIT_K …` step applies.
- Uniform bound required in SiteCost or `SiteMass2899` (Security/**): `probEvent_uniform_decodeTargetC_le (l c : Nat) (v : WotsDigits) :
  Pr[fun y => decodeTargetC l c y = some v | $ᵗ BitVec 256] ≤ fr WOTS_HIT_K (2 ^ 136)`, proof: `simpa only
  [decodeTarget_wotsRanking] using Carry1.probEvent_uniform_decodeTarget_le wotsRanking l c v` (`Carry1/HWots.lean`
  480, `Carry1/Ranking.lean` 56: `decodeTarget wotsRanking l c ans = decodeTargetC l c ans`). It needs no range
  hypothesis on `c`. If a count is needed instead: `Carry1.card_decodeTarget_eq_some wotsRanking l c (hc : c <
  carryT l) v (hv : wotsValidX l v) = WOTS_HIT_K * 2 ^ 120`, `carryT_eq_htDigitRadix`, `topDigitV_lt`.
- Then `BlindProjO2SignCap` (70 diff lines), `Factor` (18), `Couple` (93; O's `attribute [local irreducible]
  decodeHWots0 decodeHWotsTarget decodeHWotsCarry` becomes `decodeHWots0 decodeTargetC decodePairC`), `Main` (3):
  the relevant changes are the layer-carry expressions (decodeHWots → decodeHWots0 / decodeTargetC at
  `topDigitV`), without changing the gate expressions (`decodeHMsgTarget`, `l3CarryOf`, `HMSG_MULT`, `Option GoodDigest` in `tag3`).

### Dependencies of the `BlindProjH*` chain
- Every H file imports `BlindSim2899C` through its root `BlindProjHGen2899` (`import BlindSim2899C`,
  `R97Eager2899`), so compilation of every H file depends on the `B1` … `C` chain.
- G-vs-O diffs of the chain are gate-carry only (`decodeHMsgTarget l3CarryOf`, `detAns`, `tag3`, `HMSG_MULT`),
  which G keeps, except ONE layer-side name: `BlindProjHSim2899` line 124 `gcStripSig` → `topStripSig`. That
  copy is now in the overlay (`Ext2899/BlindProjHSim2899.lean`: the one replacement, a provenance paragraph,
  `#print axioms …ProjH.final_bad_imp`). `HGen`, `HFam`, `HTape`, `HLock`, `H2899`, `HClose` are expected to
  build unchanged (no changed core name in them, by grep).

## Plan for `Security/Circuit.lean` (leader sections that touch changed core names)
- `honestWotsSearch` (leader 1521): search with `decodeTargetC l (tgt)` instead of `decodeHWots l`; the target is
  the canonical digit `nodeDigit l (gcNodeV v pos)` (BindTest's `topDigit`, instantiated).
- `TrialRejected`, `decodeHMsgV` (1877-1881): follow `honestWotsSearch`.
- Signer honest evaluation (3572-3900: `signHtLoop_step`, `eval_signHtLoop_honest`, `eval_signTryLoop_honest`,
  `eval_signIdeal(_Plain)_honest`): new `tg` argument (`layerTgt tbl pos`), `topStripSig` in place of `gcStripSig`.
- `GoodVerificationRun.wotsBind` (3950): target-aware, `decodeTargetC w.l.val (topDigit v w)`.
- `verifyHtLoop_backward` (4983-5212): BindTest's `verifyHtLoopK_backward`, instantiated (`probeHWots`,
  `decodePairC`, `topRecomp`, `topSplit_topRecomp`, `htMaxCtr`).
- `localize_forgery*` (5470-5605): BindLocalize's `localize_forgeryK`, instantiated at the core's wire decode.
- Everything else in the file: expected unchanged.

- The draft port targets the cin/topRecomp shape. Its scratch `assemble.py` script applies the edits to the leader's Circuit by exact anchors before copying it to `main/lean/.../Bgs4/Security/Circuit.lean`.

## Changed leader names: Security/Circuit.lean (built)
- `honestWotsSearch h v w`: same type; decoder `decodeHWots w.l` → `decodeTargetC w.l (topDigitV v w)`; moved after
  `gcNodeV`. New: `posOfLeaf`, `topDigitV v w := nodeDigit w.l (gcNodeV v (posOfLeaf w))`,
  `topDigitV_wotsLeafOfPos`, `gcNodeV_congr`, `topSplit_digits_getD`, `topNodeOf_eq_V`, `layerTgt_eq_V`.
- `signHtLoop_step`, `eval_signHtLoop_honest`, `eval_signHtLoop_none_honest`: new arguments
  `(tg) (htg : ∀ l, tg l = topDigitV v (wotsLeafOfPos l pos))` after `hpos`; about `signHtLoop skSeed tg …`.
- `eval_signIdealPlain_honest`, `eval_signIdeal_honest`: `gcStripSig` → `topStripSig` in the conclusion.
- `GoodVerificationRun.wotsBind`: `decodeHWots w.l.val …` → `decodeTargetC w.l.val (topDigitV v w) …`.
- `verifyHtLoop_backward`: new statement: `(p) (cin : TopCarry) (hcin : ranges)`, no `hctr`;
  conclusion `children = forestChildren v pos ∧ TopOK v cin pos ∧ ∀ l, LayerOK h v signedWots p pos l`
  (LayerOK: signed `(ctr0, cw0)`, `p.ctrsHt l = ctr0` (full), `ctr0 < htMaxCtr l`, the signer's query decodes to
  `(cw0, topDigitV v w)`, chains, `authUsed p l (gcNodeV v pos) = htAuthPath …`). New: `authUsed`, `TopOK`,
  `LayerOK`, `topSpliceAuth_getD`, `node_eq_gcNodeV`.
- `localize_forgery`: same statement with `gcStripSig` → `topStripSig`. New: `decodeHMsgV_of_gate`, `LocalizedC`,
  `localize_core` (on a wire signature `WireSigC`), `bgsNodesOf_topFillSig`, `htAuthOf_topFillSig_lt/_three/_authUsed`,
  `list_ext_getDK`.
- `localize_forgery_eq_honest`: same statement.
- Removed from the overlay additions (the core has them with the same statements): `bgsNodesOf_topFillSig`,
  `htAuthOf_topFillSig_three`; `htAuthOf_topFillSig_authUsed` uses the core's `htAuthOf_topFillSig_of_lt3`.

## Changed leader names: Ext2899/BlindGame2899/Localize.lean (built)
- `GoodVerificationRun2899.wotsBind`: target-aware (`decodeTargetC w.l.val (topDigitV v w)`), as Circuit's.
- `localize_forgery2899`: same statement with `gcStripSig` → `topStripSig`; new `LocalizedC2899`,
  `localize_core2899` (Circuit's `localize_core` on the widened run: `toUniv` for the hypertree, GT coverage).

## Changed leader names: Security/WaveD/WotsPatch2899.lean (built)
- `decodeValidWots l`: now over the reference decoder `decodeHWots0 l := decodeTargetC l 0` (was `decodeHWots l`);
  `decodeValidWots_eq_none_iff`, `decodeValidWots_eq_some_iff`: same shape, about `decodeHWots0`.
- `reencodeWots l y v`: keeps the top 120 bits and the hit index `x / (T_l · N_l)`, rank of `v` (was the leader's
  `wotsEnc0/1` form). `decodeValidWots_reencodeWots`, `wotsAcceptEquiv`, `patchWots_law`: same statements.
- New: `hwBuildR`, `hwX_hwBuildR`, `hi_hwBuildR`, `hwBuildR_eta`, `decodeHWots0`, `decodeHWots0_some_iff`,
  `decodeHWots0_validX/_valid/_allOnes/_hwBuildR`, `uniform_map_equiv`, `sampleVec_map_equiv`.

## Simulation branch (s-overlay): BlindGame2899/{Patch,Overlay,OverlayLaw,SignSecrets}

The overlay, its law and signing from secrets follow the earlier accepted family's carry design: the secrets hold RAW
layer answers `ω.wotsRaw w`; the planted search prefix is the REFERENCE (digit-`0`) decoder's, `decodeHWots0`; the
overlay answers a prefix query with the forward shift `Carry1.carryShift w.l (topDigitV ω.v w)` of the raw answer;
off-prefix (fresh) layer queries return `base q`. The target `topDigitV ω.v w` is a function of the start-disclosed
`auth[3][8]` circuit value and the leaf address. Overlay, OverlayLaw and SignSecrets built unchanged on `s-overlay`, including the additions marked NEW, provenance headers and axiom receipts.
Build result: `BUILD_EXIT=0 LOG=s-overlay-20261206T024700.log`.

- `Patch.lean`: NOT overlaid; the leader's file builds against the ported `WotsPatch2899` (it must stay free of
  `Carry1/HWots`, which imports it).
- `Overlay.lean` (built): `fullOverlay`: the `wotsFrame` branch tests `inSearchPrefix (decodeHWots0 w.l.val) …
  (ω.wotsRaw w) c` (was `decodeHWots`) and returns `carryShift w.l.val (topDigitV ω.v w) (ω.wotsRaw w ⟨c, _⟩)` (was the
  raw answer). Same change in `fullOverlay_of_wotsFrame` and `fullOverlay_wireHWots` (hypothesis `hc` over
  `decodeHWots0`, conclusion the shifted answer). Every other name keeps G's statement (`FullSecrets`,
  `sampleFullSecrets*`, `gateRelabelV*`, `fullOverlay_agrees`, `_of_queryTag_lt_two`, `_of_prfMsgFrame`,
  `_of_hMsgFrame`, `_congr_base`, `_wirePrfMsg`, `_wireHMsg`, `decodeHMsgV_fullOverlay_wireHMsg`).
  New, for downstream (the earlier family's names in brackets):
  - `topDigitV_lt (v) (w) : topDigitV v w < htDigitRadix w.l.val`  [`auth0CarryOf_lt`]
  - `decodeTargetC_carryShift (hc : c < htDigitRadix l) (y) : decodeTargetC l c (carryShift l c y) = decodeHWots0 l y`
    [`decodeHWotsTarget_carryShift`]
  - NEW `decodeTargetC_eq_decodeHWots0_symm (hc : c < htDigitRadix l) (y) :
    decodeTargetC l c y = decodeHWots0 l ((carryShift l c).symm y)`  [`decodeHWotsTarget_eq_decodeHWots0_symm`; the
    inverse-shift record of the simulator's `tag4Ans` uses it]
  - `inSearchPrefix_carryShiftC (hc) k raw j : inSearchPrefix (decodeTargetC l c) k (fun i => carryShift l c (raw i)) j
    ↔ inSearchPrefix (decodeHWots0 l) k raw j`
  - `firstSome_carryShiftC (hc) k raw : firstSome (decodeTargetC l c) k (fun i => carryShift l c (raw i)) =
    firstSome (decodeHWots0 l) k raw`
  (`carryShift`, `decodeTargetC`, `htDigitRadix` are `Carry1` names, opened with
  `open ShrincsGolfCandidate.Carry1 (carryShift decodeTargetC htDigitRadix)`.)
- `OverlayLaw.lean` (built): private `layer4 mWots D pr carry wotsRaw L g` (new argument `carry : WotsLeaf → Nat`
  after `pr`; target decoder `decodeTargetC w.l (carry w)` over the shifted prefix); `peel_layer4` absorbs the shift by
  `sampleVec_map_equiv`; `fullOverlayNoMsg_eq_layers` instantiates `carry := topDigitV ω.v` (fixed while layer 4 is
  peeled, like `pr`). `fullOverlay_law`: SAME statement.
- `SignSecrets.lean` (built): `plantedWots ω l pos := firstSome (decodeHWots0 l.val) …` (was `decodeHWots`);
  `trialFromSecrets`, `trialFromSecrets_some`, `trialFromSecrets_of_accept`: `gcStripSig` → `topStripSig`;
  `honestWotsSearch_fullOverlay`: same statement (proof: the target search over the shifted prefix is the reference
  search over the raw one, `firstSome_carryShiftC`); `signTryLoop_isSome_of_accept`: same statement (proof passes
  `layerTgt tbl gd.pos.toNat` and `layerTgt_eq_V`). Same statements: `signLoopFromSecrets*`, `signFromSecrets`,
  `trialFromSecrets_eq_none_iff`, `trialRejected_iff`, `signIdealPlain_isSome_of_loop`,
  `eval_signIdeal_fullOverlay_some`, `eval_signIdealPlain_fullOverlay`, `eval_keygenIdeal_fullOverlay`.
- Receipts: `#print axioms` at the end of Overlay (six lemmas), OverlayLaw (`fullOverlay_law`) and SignSecrets (four
  theorems): `[propext, Classical.choice, Quot.sound]` for every one.
- The `BlindSim2899*` carry interface from O distinguishes three values: the planted
  answer is `carryShift w.l.val (topDigitV ω.v w) …`, the recorded answer `(carryShift w.l.val (topDigitV ω.v w)).symm
  (base q)`, the reference check `decodeHWots0` (O: `BlindSim2899B1:412-469`, `B2:150-327`, `B3:64-141`,
  `BlindProjO2Couple:32,80,167`; O's `attribute [local irreducible] decodeHWots0 decodeHWotsTarget decodeHWotsCarry`
  becomes `decodeHWots0 decodeTargetC decodePairC`).

## Changed leader names: BlindGame2899/NoForgery.lean (built)
- `no_forgery_when_good`: hypothesis `hWots` now `… → decodeTargetC w.l.val (topDigitV v w) (h_real q) = some cw0 → …`
  (was `decodeHWots w.l.val`). Off-trace answer of `h_ver`: `offTraceAns` (= `BitVec.allOnes 256`, was `0#256`).
  New: `offTraceAns`, `decodeTargetC_offTraceAns`. `decodeHWots_zero` kept (unused).

## Changed leader names: BlindGame2899/Overlay.lean (built)
- `fullOverlay`: the planted search prefix of leaf `w` is `decodeHWots0`'s on `ω.wotsRaw w`, the planted answers are
  `carryShift w.l (topDigitV ω.v w) (ω.wotsRaw w c)` (was the plain decoder and the raw answers).
  `fullOverlay_of_wotsFrame`, `fullOverlay_wireHWots`: statements follow (shifted answers, `decodeHWots0` prefix).
- New: `topDigitV_lt`, `decodeTargetC_carryShift`, `inSearchPrefix_carryShiftC`, `firstSome_carryShiftC` (the
  `Carry1/HWots` shift lemmas at the concrete ranking). Imports `Carry1.Ranking`.

## Changed leader names: BlindGame2899/OverlayLaw.lean (built)
- private `layer4` gains `(carry : WotsLeaf → Nat)` (target decoder over shifted raw answers, the earlier family's
  form); `peel_layer4` drops the shift with `sampleVec_map_equiv`. `fullOverlay_law`: same statement.

## Changed leader names: BlindGame2899/SignSecrets.lean (built)
- `plantedWots`: `firstSome (decodeHWots0 l)` (was `decodeHWots l`). `trialFromSecrets`, `trialFromSecrets_*`,
  `signFromSecrets`…: `gcStripSig` → `topStripSig`. `honestWotsSearch_fullOverlay`, `signTryLoop_isSome_of_accept`,
  `eval_signIdeal_fullOverlay`: same statements.

## Simulation chain (s-overlay): Disclosed, Trim, Frame, BlindSim2899Sign, A, B1, B2, B3, B4, B, C

The simulation chain built on `s-overlay` against NoForgery/Overlay/OverlayLaw/SignSecrets:
`BUILD_EXIT=0 LOG=s-overlay-20261206T025534.log` (target `BlindSim2899C`, 3531 jobs).
- NOT overlaid (the leader's files build unchanged; `diff` with the earlier family shows no carry step in them):
  `BlindGame2899/Disclosed` (gate-level disclosure kept; the tail's threshold change NOT applied), `BlindGame2899/Trim`,
  `BlindGame2899/Frame`, `BlindSim2899Sign`, `BlindSim2899A`, `BlindSim2899B4`, `BlindSim2899B`.
- `BlindSim2899B1.lean` (overlaid; the earlier family's carry steps on the leader's file):
  `plantedSig`: `gcStripSig` → `topStripSig`. `allowedAns`: signed-leaf prefix test `decodeHWots0` (was
  `decodeHWots`), answer `carryShift w.l.val (topDigitV ω.v w) (ω.wotsRaw w ⟨c, _⟩)` (was the raw answer).
  `recordBadDet`: a Case-2 `H_wots` answer `y` is recorded as `(w, (carryShift w.l.val (topDigitV ω.v w)).symm y)`
  in `tag4Ans` (was `(w, y)`); the returned answer is still `detAns ω q y` (= `y` off `H_msg`).
  `finalBad`: WOTS collision `decodeHWots0 p.1.l.val p.2 = some cw0` (was `decodeHWots`), i.e. on the record, the
  TARGET test `decodeTargetC w.l (topDigitV ω.v w) y = some cw0` on the answer.
- `BlindSim2899B2.lean` (overlaid): `DetInv.hswRaw`: `firstSome (decodeHWots0 w.l.val) …` (was `decodeHWots`).
  `BadInv` and the step lemmas' `tag4Ans` clause: `(w, (carryShift w.l.val (topDigitV ω.v w)).symm (base q)) ∈ …`
  (was `(w, base q)`). Proofs: `decodeHWots0` / `decodeHWots0_valid` in place of `decodeHWots` / `decodeHWots_valid`.
- `BlindSim2899B3.lean` (overlaid): `verify_false_of_finalBad_false`: same statement. Its `hWots` discharge for
  the target-aware `no_forgery_when_good`: allowed query: `rw [← decodeTargetC_carryShift (topDigitV_lt ω.v w),
  hans]`; recorded Case-2 query: `decodeHWots0 … ((carryShift …).symm (base q)) = some cw0` from `hdec` by
  `rw [← decodeTargetC_carryShift (topDigitV_lt ω.v w), Equiv.apply_symm_apply]` (inline, so this file does not need
  `decodeTargetC_eq_decodeHWots0_symm`).
- `BlindSim2899C.lean` (overlaid): `finalBadO`: `decodeHWots0` (was `decodeHWots`); every theorem keeps its
  statement (`detachedWin_le_split`, `trimmed_le_blind_2899`, `real_le_blind_2899`, `trimHyp_of_blind`).
  `#print axioms` at the end: `real_le_detached`, `detachedWin_le_split`, `trimmed_le_blind_2899`, `trimHyp_of_blind`,
  `real_le_blind_2899`. A scratch-only receipt over all of them and `real_le_detached_ideal`,
  `verify_false_of_finalBad_false`: `[propext, Classical.choice, Quot.sound]` (log `s-overlay-20261206T025523.log`).
- For the cost files (`BlindProjO2*`): the WOTS term is now `finalBadO`'s
  `decodeHWots0 w.l ((carryShift w.l (topDigitV ω.v w)).symm y) = some cw0`; for uniform `y` the record is uniform
  (`carryShift` is a bijection), so the per-query mass is the fixed-pair `474·2^120 / 2^256`. The earlier family's
  `BlindProjO2Couple` (:32, :80, :167) maps `(carryShift w.l (auth0CarryOf v w)).symm` and uses
  `decodeHWotsTarget_eq_decodeHWots0_symm`: here `topDigitV v w` and Overlay's `decodeTargetC_eq_decodeHWots0_symm`.
