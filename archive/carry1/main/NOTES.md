Working notes from the build of the Carry1 ideal scheme and path-rejection proofs; kept for their technical detail.

# Carry1 core: changes from the parent scheme

Base: the accepted 2,881 B leader (`submission/ShrincsGolfCandidate/Bgs4`). One line per
leader definition or lemma whose name, type or statement changed or that was removed (old → new, why). New names
that only add are listed at the end of each section.

**Digit order everywhere:** the quotient `q = node >> 58` of `auth[3][8]` is divided successively by
`T_0, T_1, T_2, T_3`; the remainders are the digits of layers `0, 1, 2, 3` in that order
(`Carry1.nodeDigit l`, `l < 4`), the last quotient is `sq = nodeDigit 4 < 64`. Collected verifier digits are a list in
layer order (`ds`, `ds.getD l 0` = layer `l`).

## New Carry1 modules (no leader name changed)
- `Carry1/TopNode.lean` (imports `Params`, `FracCodec` only): `htDigitRadix` (T_l, concrete), `topRadices`,
  `TOP_RAW_BITS = 42`, `TOP_SQ_RADIX = 64`, `TOP_Q_LIMIT = 69·2^63`, `TOP_GATE_R = 2^16`, `TOP_RAW_R = 2^42`,
  `InTop` (= `InMerkle`), `InTopWire` (`< 2^48`), `topGate`, `topRaw`, `topQ`, `nodeDigit` (RENAMED from the
  earlier `topDigit`: `BindTest.lean` defines `Carry1.topDigit`), `topDigits`, `topStrip`, `topDigitList`, `topQOf`,
  `topSpliceOk`, `topJoin` and their two-direction lemmas.
  Pieces codec in BindTest's interface shape: `TopPieces` (= `NodePieces`, field for field: gate, raw, digits, sq),
  `TopCarry` (= `CarryIn`: gate, raw, sq), `TopPiecesOK` (= `PiecesOK`, same body), `topRecomp` (= `recomp`; `none`
  iff the recomposed quotient `≥ 69·2^63`: `topRecomp_eq_none_iff`), `topSplit` (= `split`),
  `topSplit_topRecomp` (= `split_recomp`, same argument order, radices `TOP_GATE_R TOP_RAW_R TOP_SQ_RADIX
  htDigitRadix`), `topRecomp_topSplit` (join∘split on `InTop`), `topSplit_ok`, `topRecomp_inj`, `topRecomp_wire`.
- `Carry1/DecodeC.lean` (imports `Codebook`, `WotsRank`, `TopNode`): `hwX`, `hwCap`, `decodePairC`,
  `decodeTargetC`, `htDigitRadix_eq` (= `2^136 / (474·N_HTX l)`), `decodePairC_validX/_valid/_digit_lt`,
  `decodeTargetC_some_iff`, `decodeTargetC_of_pair`, `decodePairC_allOnes`, `decodeTargetC_allOnes`.
  WHY a separate file: `Carry1/HWots.lean` imports `SiteMass2899` and `BlindGame2899.Patch`, which import
  `Bgs4.Scheme`; the scheme cannot import it. The scheme runs these concrete decoders.
- `Carry1/Ranking.lean` (imports `HWots`, `DecodeC`): `wotsRanking := unrankWotsEquiv`,
  `decodePair_wotsRanking : decodePair wotsRanking l ans = decodePairC l ans`, `decodeTarget_wotsRanking`,
  `decodeRef_wotsRanking`, `carryT_eq_htDigitRadix`, `wordOf_wotsRanking`, `rankOf_wotsRanking`, `decodePairC_spec`.
  Built at stage 1 against the leader's Scheme; it rebuilds only once `SiteMass2899` and `BlindGame2899.Patch` do.
- `Carry1/CoreReceipt.lean`: `#print axioms` of the main theorems (nothing defined).

## Params.lean
- `S_BYTES` 2881 → 2874; `PUB_BYTES` 2881 → 2874; `C_LIMIT` 576200 → 574800 (= 2874·200).
- `HT_CANDS` 3 → 1; `htWireRadix` `fun _ => 402717` → `htMaxCtr l` (full counters).
- `htWireRadix_eq : htWireRadix l = 402717` → `htWireRadix l = htMaxCtr l`.
- `htWireRadix_le`, `htMaxCtr_le_cands`, `htCand_lt`: same statements, new proofs. Added `htWireRadix_lt`.
- `SMALL_BITS` 1183 → 1189; `BIT_STEP1` → 1189; `BIT_R` 2756 → 2762; `BIT_CHAIN_LO` 2853 → 2859;
  `BIT_MERKLE_LO` 18103 → 18109; `BIT_PAD` 23048 → 22991; `SMALL_LIMBS` 37 → 38; `SMALL_TOP_LIMB_BITS` 31 → 5;
  `PAD_BITS` 0 → 1.
- `MERKLE_GC_LO` 105 → 42. Added `GC_Q_BITS = 63`, `gc_split : GC_BITS + MERKLE_GC_LO + GC_Q_BITS = MERKLE_WIRE_LO`.
- `wire_bits`: right side `BIT_PAD + GC_BITS` → `BIT_PAD + GC_BITS + GC_Q_BITS` (63 more bits ride as digits).
- `wire_bits_ext`: same statement (constants changed), still `decide`.
- `VERIFY_MAX_BLOCKS` 2360 → 2352; `verify_blocks_le`, `verify_cycles_limit`: same statements.
- NOT changed: `htMaxCtr`, `htRadix`, `SIGN_FIXED_BLOCKS`, keygen constants, node reductions.

## Security/WaveD/FracCodec.lean (only `Inst2899`)
- `CTR_RADICES` `[402717 ×4]` → `[1208151, 1208151, 1136753, 1136753]`. Added `SQ_RADIX = 64`.
- `smallRadices hiC hiS`: `… ++ replicate 166 hiC` → `… ++ replicate 165 hiC ++ [SQ_RADIX]`.
- `smallRadices_prod`: `402717^4 · hiC^166 · hiS^13` → `1208151² · 1136753² · hiC^165 · hiS^13 · 64`.
- `small69_bits`: `2^1182 < P < 2^1183` → `2^1188 < P < 2^1189`.
- REMOVED `small138_bits` (the Wave D alternative split; not meaningful with the radix-64 top digit).
- `total_bits`: now `1189 + 13·121 + 97 + 125·122 + 40·121 + 42 + 1 = 22992 ∧ 22992 = 8·2874`.
- `chunk_fits`: last conjunct `402717 ≤ 2^32` → `1208151 ≤ 2^32 ∧ 1136753 ≤ 2^32 ∧ SQ_RADIX ≤ 2^32`.
- `chunking`, `radix_split_eq`, `smallRadices_length`, `smallRadices_pos`: same statements.

## SchemeCodec.lean
- Layout literals: SMALL `[0,1189)`, step-1 `[1189,2762)`, R `[2762,2859)`, chains `[2859,18109)`,
  Merkle `[18109,22991)`, pad bit `22991` (must be 0). Every statement quoting a bit offset changed accordingly
  (`sigBit`, `decodeSig`, `decodeSig_fields`, `decodeSig_merkle_gc` (now 42 raw bits at `18109 + 121·40`)).
- `InGC x`: `x.toNat < WIRE_HI * 2^MERKLE_GC_LO` → `x.toNat < TOP_SQ_RADIX * 2^MERKLE_GC_LO` (`< 2^48`).
- `merkleLoBits`: 105 → 42 at slot 40. Added `merkleHiRadix k` (64 at slot 40, 69 elsewhere).
- `merkleLo_fits : 69 * 2^merkleLoBits k ≤ 2^129` → `merkleHiRadix k * 2^merkleLoBits k ≤ 2^129`.
- `inMerkleSlot_ofParts`, `hi_lt_of_inMerkleSlot`, `hi_lt_of_merkle`: bound `< 69` → `< merkleHiRadix k`.
- `merkleLoBits_gc`: `= 105` → `= 42`; `merkleLoBits_end`: `≤ 4945` → `≤ 4882`.
- `smallRadixAt`: digit 182 has radix `TOP_SQ_RADIX` (64). `smallRadices_prod_lt`: `< 2^1183` → `< 2^1189`.
  `smallOf_lt`: `< 2^1183` → `< 2^1189`.
- `decodeSig`: now rejects a `1` at the pad bit `22991` first. Added `decodeSig_pad`, `encodeSig_pad`.
- `decodeSig_encodeSig`, `encodeSig_of_decodeSig`, `decodeSig_inj`, `decodeSig_encodable`: same statements.
- REMOVED (gate-only strip/splice): `gcStrip`, `gcSplice`, `gcSplice_strip`, `inGC_gcStrip`, `gcSplice_toNat`,
  `gcLow_gcSplice`, `gcStrip_gcSplice`, `gcStrip_toNat`, `gcStrip_toNat_lo`, `gcStrip_toNat_hi`,
  `gcStripSig`, `gcSpliceSig`, `gcSpliceSig_strip`, `encodable_gcStripSig`, `gcStripSig_gcSpliceSig`,
  `gcTargetOf_gcSpliceSig`, `encodableFull_gcSpliceSig`, and the `gcStripSig_*` / `gcSpliceSig_*` field lemmas.
  WHY: slot 40 now also loses the four layer digits. The wire view of slot 40 is `raw + 2^42·sq` (`InGC`: `< 2^48`),
  never a free node; the verifier reads its two pieces and rebuilds the node from the pieces codec.
- KEPT with the same statement: `gcLow`, `gcLow_lt`, `gcTargetOf`, `inGC_of_encodable`.
- Signer side: `topStripSig p` (slot 40 := `topStrip`), `encodable_topStripSig`, field lemmas `topStripSig_*`,
  `topDigitsOf p` (signer's layer targets), `wireOf_topStripSig`, `pieces_topStripSig`
  (`⟨gcTargetOf p, (wireOf (topStripSig p)).raw, topDigitsOf p, (wireOf (topStripSig p)).sq⟩ = topSplit node`),
  `topRecomp_topStripSig` (join∘split at signature level, needs `InMerkle` of slot 40).
- Wire side (BindLocalize's obligations): `WireSigC` (= `WireSig`, field for field: p, raw, sq),
  `wireOf p` (raw = slot-40 value mod `2^42`, sq = value / `2^42`), `decodeSigW : Bytes S_BYTES → Option WireSigC`
  (`decodeSig` then `wireOf`), `carryOfW hAns ws : TopCarry := ⟨gateC16 hAns, ws.raw, ws.sq⟩` (= `carryOf`),
  `topDropSig` (= `dropTop`, same body), `topSpliceAuth auth node := auth.take GC_LEVEL ++ [node]` (= `spliceTop`,
  same body). Theorems: (a) `topSplit_gate : (topSplit n).gate = gcLow n`; (b) `TOP_GATE_R = 2^16` by definition;
  (c) `decodeSigW_range : decodeSigW sig = some ws → ws.raw < TOP_RAW_R ∧ ws.sq < TOP_SQ_RADIX`;
  (d) `decodeSigW_inj` (= `WireInjective decodeSigW` up to the structure conversion): equal `topDropSig` parts,
  raws and quotients ⇒ equal bytes. In the localization file's exact form: `topSplit_gate` (hgate),
  `topGateR_ge : 2 ^ 16 ≤ TOP_GATE_R` (hgateR), `decodeSigW_wire : ∀ sig ws, decodeSigW sig = some ws →
  ws.raw < TOP_RAW_R ∧ ws.sq < TOP_SQ_RADIX` (hwire), `wireInjective_decodeSigW : WireInjectiveC decodeSigW`
  (`WireInjectiveC` = `WireInjective`'s body over `WireSigC`, `topDropSig`), `htMaxCtr_le_24` (hctrMax). Also `decodeSigW_eq_some`, `decodeSigW_of_decodeSig`, `decodeSigW_eq_none`,
  `merkle_gc_of_wire`, `topDropSig_eq_iff`, `topDropSig_topStripSig`, `topDropSig_topFillSig`.
- Verifier's filled view: `topFillSig p n` (slot 40 := n), field lemmas, `topFillSig_strip`
  (`topFillSig (topStripSig p) (p.merkle 40) = p`), `encodableFull_topFillSig`, `htAuthOf_topFillSig_three`
  (`= topSpliceAuth (htAuthOf p 3) n`), `htAuthOf_topFillSig_of_lt3`, `bgsNodesOf_topFillSig`,
  `htStep1Of_topFillSig`, `htOthersOf_topFillSig` (rfl), and the same for `topStripSig`; `htAuthOf_congr_lt3`,
  `bgsNodesOf_congr`, `inTop_iff_inMerkle`, `gcLow_eq_topGate`.

## Scheme.lean
- `signHtLoop skSeed` → `signHtLoop skSeed tg` (new `tg : Nat → Nat`, layer target digits); search decoder
  `decodeHWots l` → `decodeTargetC l (tg l)`. Same for `signHtLoopG skSeed tbl tg`, `signHtLoopE skSeed tg`,
  `signHtLoopEG skSeed tbl tg`. WHY: the layer search now aims at the top node's digit.
- `signTryLoop`, `signTryLoopMemo`: same types; they pass `tg := layerTgt tbl gd.pos.toNat`.
- `signIdeal`, `signIdealPlain`: `gcStripSig` → `topStripSig`.
- REMOVED `resolveHWots`, `evalWithAnswerFn_resolveHWots_succ`, `evalWithAnswerFn_resolveHWots_some`,
  `compBlocks_resolveHWots_le`, `evalWithAnswerFn_resolveHWots_first` (multi-candidate resolution). Replacement:
  `probeHWots l tree leaf c cur : OracleComp (Option (WotsDigits × Nat))` (reject `c ≥ htMaxCtr l`, one query,
  `decodePairC`), `evalWithAnswerFn_probeHWots`, `evalWithAnswerFn_probeHWots_some`, `evalWithAnswerFn_probeHWots_of`,
  `compBlocks_probeHWots_le` (≤ 1), `probeHWots_target`.
- `verifyHtLoop p : Nat → Nat → Node × Node → _` → `verifyHtLoop p (cin : TopCarry) : Nat → Nat → Node × Node →
  List Nat → _`, in the exact shape of BindTest's `verifyHtLoopK` (probe = `probeK` with `decodePairC`, recomp =
  `topRecomp`, `spliceTop` = `topSpliceAuth`): top layer `match topRecomp ⟨cin.gate, cin.raw, ds ++ [d], cin.sq⟩ with
  | none => pure none | some node => climb (topSpliceAuth auth node)`.
- `verifyIdeal input := match decodeSigW input.2.2 with | none => pure none | some ws => verifyCore input.1 input.2.1 ws`
  (the shape of BindLocalize's `verifyIdealK`); NEW `verifyCore msg pk ws` (the shape of `verifyCoreK`:
  `bgsNodesOf ws.p`, `verifyHtLoop ws.p (carryOfW hAns ws) D_LAYERS gd.pos.toNat children []`).
- `htVerBound`: `420, 840, 1378, 1916` → `418, 836, 1372, 1908` (one probe per layer).
- `compBlocks_verifyHtLoop_le h p` → `compBlocks_verifyHtLoop_le h p cin` (∀ … `ds`). `compBlocks_verifyIdeal_le`:
  same statement (`VERIFY_MAX_BLOCKS = 2352`). New `compBlocks_topTail_le`.
- `evalWithAnswerFn_signHtLoopG`, `evalWithAnswerFn_signHtLoopEG`, `evalWithAnswerFn_signHtLoopG_gd`,
  `evalWithAnswerFn_signHtLoopEG_gd`: new explicit `(tg)` after `htbl`. `signHtLoopG_auth_top`: `(tg)` after `tbl`.
  `signHtLoopE_map skSeed tg`, `signHtLoopEG_map skSeed tbl tg`.
- `signHtLoop_spec h seed tg topRoot htop`: last conjunct now
  `∀ p cin node, (∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → HtAgree (topFillSig p node) res l) →
   topRecomp ⟨cin.gate, cin.raw, tgPrefix tg D_LAYERS, cin.sq⟩ = some node → 0 < rem →
   evalWithAnswerFn h (verifyHtLoop p cin rem remPos cur (tgPrefix tg (D_LAYERS - rem))) = some topRoot`.
  The other twelve conjuncts are unchanged.
- `evalWithAnswerFn_signTryLoop_some`, `evalWithAnswerFn_signTryLoopMemo_some`: the `signHtLoop` in the conclusion
  carries `layerTgt tbl gd.pos.toNat`.
- `canonSearchM`: decoder → `decodeTargetC l (canonTgt h skSeed pos l)`; so `layerFails` now means "no counter hits
  the canonical target digit". `layerFails_congr`: new hypothesis `(hl4 : l < D_LAYERS)` before `hx` (the target
  depends on `pos >> 36`, which `pos >> htBitOffset l` determines only for `l ≤ 3`).
- `evalWithAnswerFn_signHtLoopE_canon`, `signHtLoopE_root_canon`: about `signHtLoopE skSeed (canonTgt h skSeed pos)`.
- SAME statements: `honest_correct`, `evalWithAnswerFn_signTryLoopMemo_eq`, `queryTrace_signTryLoopMemo_sublist`,
  `compBlocks_signTryLoopMemo_le`, `evalWithAnswerFn_signIdeal_eq_plain`, `evalWithAnswerFn_signIdeal_some`,
  `compBlocks_signIdeal_le_plain`, `memoSound_*`, `topTable_canon`, `gateTgt`, `decodeHMsgT`, `HtAgree`,
  every BGS / tree / keygen lemma.
- Added: `topNodeOf tbl pos` (= `merkleNodeOf (tbl 8 ((pos>>36) xor 1))`), `gateTgt_eq_topNodeOf`,
  `layerTgt tbl pos l := nodeDigit l (topNodeOf tbl pos)`, `tgPrefix tg n := (List.range n).map tg`,
  `tgPrefix_succ`, `tgPrefix_zero`, `tgPrefix_four_layerTgt`, `canonTgt h skSeed pos`,
  `layerTgt_canon : TopCanon h skSeed tbl → pos < 2^37 → layerTgt tbl pos = canonTgt h skSeed pos`.
- The earlier bridge (`probeTarget`, `verifyHtLoopT`, `verifyHtLoop_toT`, `verifyHtLoop_spliced*`) is REMOVED:
  the verifier now has the binding lemma's own shape, so BindTest/BindLocalize apply directly.

## Instantiating BindTest / BindLocalize (NOT built here: BindTest imports `Security.Circuit`)
```lean
def ddC : DenseDecoders := ⟨decodePairC, decodeTargetC, htDigitRadix, decodeTargetC_some_iff,
  fun _ _ _ _ h => decodePairC_digit_lt h, fun _ _ _ _ h => decodePairC_valid h⟩
def ccC : NodeCodec htDigitRadix where
  gateR := TOP_GATE_R; rawR := TOP_RAW_R; sqR := TOP_SQ_RADIX
  recomp pc := topRecomp ⟨pc.gate, pc.raw, pc.digits, pc.sq⟩
  split n := ⟨(topSplit n).gate, (topSplit n).raw, (topSplit n).digits, (topSplit n).sq⟩
  split_recomp pc n h hok := by rw [topSplit_topRecomp ⟨pc.gate, pc.raw, pc.digits, pc.sq⟩ n h hok]
def decodeW (sig : Bytes S_BYTES) : Option WireSig := (decodeSigW sig).map fun w => ⟨w.p, w.raw, w.sq⟩
```
then `hgate := topSplit_gate` (rfl), `hgateR := le_rfl`, `hctrMax` from `htMaxCtr_le`, `hwire` from
`decodeSigW_range`, `WireInjective decodeW` from `decodeSigW_inj` (`dropTop = topDropSig` by rfl), and
`verifyIdeal input = verifyIdealK decodeW ddC ccC.recomp htMaxCtr input` by induction on the loop
(`probeHWots` ≡ `probeK ddC htMaxCtr`, `topSpliceAuth` ≡ `spliceTop`, `carryOfW` ≡ `carryOf`).

## Unchanged leader files compiled against these (in the c-ideal tree)
`GateCarry.lean`, `GateCarryFacts.lean`, `GateDecPos.lean`, `PublicWire.lean`, `PublicScheme.lean`, `Codebook.lean`,
`Wire.lean`; `PublicScheme.lean` is overlaid with one proof line changed (`decodes_of_verify` uses
`decodeSigW_eq_none`). `Carry1/CoreReceipt.lean` prints the axioms of the main theorems of stages 2 to 4.

## Not built (expected broken until ported): budgets, security, machine, `PublicSecure.lean`; `Carry1/Ranking.lean`
and `Carry1/HWots.lean` (they import `SiteMass2899`, `BlindGame2899.Patch`, which import `Scheme`).

## Since commit 7553273a5
That commit is a mixed snapshot taken during the reshape: its `SchemeCodec.lean` and `TopNode.lean` are the new API,
its `Scheme.lean` and `CoreReceipt.lean` the old one (they reference `topSpliceSig`, which the committed codec no
longer has), so it does not build as committed. The current files are consistent and build (exit 0, log
`c-ideal-20261206T020154.log`). Differences from the committed `Scheme.lean`:
- `Carry1.topDigit` (and `topDigit_lt`, `topDigit_four_lt`, `topDigit_topJoin`, `topDigit_four_topJoin`) →
  `nodeDigit` (`nodeDigit_*`): name clash with BindTest's `Carry1.topDigit`.
- `topSpliceSig p c ds` → `topFillSig p node` with `node` from `topRecomp ⟨c, raw, ds, sq⟩`;
  `topSpliceOkSig p ds` → `topRecomp … ≠ none` (`topRecomp_eq_none_iff`); `topSpliceNode p c ds` → the `node` of
  `topRecomp … = some node`; `topSpliceSig_strip`, `topSpliceOkSig_strip`, `topSpliceNode_strip` →
  `topRecomp_topStripSig` + `topFillSig_strip`; `topStripSig_topSpliceSig` → `topSplit_topRecomp`;
  `topSpliceNode_inj` → `topRecomp_inj`; `gcTargetOf_topSpliceSig`, `topDigitsOf_topSpliceSig` → `topSplit_topRecomp`
  fields; `encodableFull_topSpliceSig` → `encodableFull_topFillSig`; `bgsNodesOf/htStep1Of/htOthersOf/
  htAuthOf_topSpliceSig_*` → `…_topFillSig_*`; `htAuthOf_topSpliceSig_three` → `htAuthOf_topFillSig_three`
  (`= topSpliceAuth (htAuthOf p 3) n`); `topSpliceSig_*` field lemmas → `topFillSig_*`.
- `verifyHtLoop p (gc : Nat)` → `verifyHtLoop p (cin : TopCarry)` (top layer: `topRecomp` then one climb on
  `topSpliceAuth`); `verifyIdeal` → over `decodeSigW` with the new `verifyCore`; `compBlocks_verifyHtLoop_le h p gc` →
  `h p cin`; `compBlocks_spliceTail_le` → `compBlocks_topTail_le`; `signHtLoop_spec`'s last conjunct → the
  `topFillSig` / `topRecomp` form above.
- REMOVED without a one-to-one replacement: `probeTarget`, `evalWithAnswerFn_probeTarget`,
  `evalWithAnswerFn_probeTarget_of_probe`, `compBlocks_probeTarget_le`, `verifyHtLoopT`, `verifyHtLoop_toT`,
  `verifyHtLoop_spliced`, `verifyHtLoop_spliced_node`, `htAuthOf_topSpliceSig_eq3`, `length_take_htAuthOf`.
  Replacement: `verifyHtLoop` IS BindTest's `verifyHtLoopK` at `(ddC, ccC.recomp, htMaxCtr)` (instance above), so
  `verifyHtLoopK_backward` / `localize_forgeryK` play the role `verifyHtLoop_spliced_node` played.
- ADDED: `TopPieces`, `TopCarry`, `TopPiecesOK`, `topPiecesQ`, `topRecomp`, `topSplit` and lemmas (TopNode);
  `WireSigC`, `wireOf`, `decodeSigW`, `carryOfW`, `topDropSig`, `topFillSig`, `topSpliceAuth`, `WireInjectiveC` and
  lemmas (SchemeCodec); `verifyCore`, `compBlocks_topTail_le` (Scheme); `PublicScheme.lean` overlaid (one proof line).

## Path rejection (PR), from commit 5c903b9e7

## Ext2899/Ext12/PosOnlyPR2899.lean · DONE (built, exit 0, `c-ideal-20261206T020513.log`)
- `pathOK h skSeed gd`: same type; body runs `signHtLoop skSeed (canonTgt h skSeed gd.pos.toNat) …` (the canonical
  targets; the table-based signer uses them under `TopCanon` by `layerTgt_canon`).
- `signTryLoop_reject`, `signTryLoop_accept`, `pathOK_pos_only`, `ftsChildren_pos_only`: same statements.

## Ext2899/Ext16b/PRScheme2899.lean · DONE (built with PRTail, exit 0, `c-ideal-20261206T021347.log`)
- NEW `tgtX h skSeed l x := canonTgt h skSeed (x * 2^htBitOffset l) l` (the leaf's target digit), `canonTop_congr`,
  `canonTgt_congr`, `tgtX_congr` (reads only tag-0/1 answers), `tgtX_lt` (`< htDigitRadix l`),
  `canonTgt_prefix : canonTgt h skSeed pos l = tgtX h skSeed l (pos / 2^htBitOffset l)` (`l < D_LAYERS`).
- `leafFail h skSeed l x`: `decodeHWots l (h (wQ …)) = none` → `decodeTargetC l (tgtX h skSeed l x) (h (wQ …)) = none`.
- `canonSearchM` (local copy): decoder → `decodeTargetC l (canonTgt h skSeed pos l)` (as in carry1's `Scheme`).
- `layerFails_iff_leafFail h skSeed l pos` → `layerFails_iff_leafFail h skSeed (hl4 : l < D_LAYERS) pos`.
- `signHtLoop_isSome_canon`: about `signHtLoop skSeed (canonTgt h skSeed pos) …`.
- `pathOK_iff_layerFails`, `pathOK_iff_leafFail`, `wQ_inj`, `curX_congr`: same statements.

## Ext2899/Ext16b/PRTail2899.lean · DONE (exit 0, `c-ideal-20261206T021347.log`; imports `Carry1/Ranking.lean`, hence `HWots`, which now builds in this tree)
- NEW counting core for per-coordinate rejection sets of equal size: `card_filter_forall_inj`,
  `card_split_count_inj`; `searchPt_inj`, `searchPt_congr`, `SearchIdx`, `card_searchIdx`.
- `rejSet l` (one set per layer) → `rejSetT l t` (per target digit; two targets per layer occur, by the top bit);
  `card_rejSetT : t < htDigitRadix l → (rejSetT l t).card = rejCount l` (from `HWots.card_decodeTarget_some` at
  `wotsRanking`, `decodeTarget_wotsRanking`).
- `allFail_iff`: right side now `∀ xc : SearchIdx l S, g (searchPt … g xc).1 ∈ rejSetT l (tgtX (extend D ∅ g) s l xc.1.1)`.
- SAME statements: `card_allFail`, `card_allFail_fiber`, `prob_failCount_fixedKey`, `prTailHyp_2899`,
  `mem_survivors_iff`, `leafFail_congr_notHMsg`, `pathOK_congr_notHMsg`, `ideal_secure_2899_keyavg_PR`, the trial laws.
- UNCHANGED: `Ext16b/PRLayerBound2899.lean` (its counts are the sparse decoder's, numerically the target decoder's).

## Unchanged path-rejection modules that build against the core (exit 0, `c-ideal-20261206T021407.log`)
`Ext12/OccCap2899`, `Ext12/PairBridge2899`, `Ext12/MaxForm2899Closure`, `Ext16/*` (via `CoverGTOcc2899`,
`GTExcessId2899`), `Ext16b/PRLayerBound2899`.

## Dependencies of the path-rejection proof
- `Ext2899/CapReduce2899.lean`: imports `BudgetsCompleteness` (budget build `c-hwots`),
  `Ext2899/BlindSim2899Sign` and `Ext2899/BlindGame2899/Trim` (security declarations: `gameTrimmed`, `gameTrimmedWithSk`,
  `interactTrimmed`, `progWith`, `signPlain`, `verifyTrimmed`).
  Budget names it uses: `Blocks CapEv DecPos EB M_FTS_le27 Ncap Pats Pats_props Q_fts Q_ht WD bw canonCur_congr
  card_EB_le card_decode_pos card_filter_prod card_fun_forall_dep card_fun_ne_top card_fun_ne_zero fm_pow_le_qq
  layerFails_congr_hash layerFails_iff mem_Pats_cons mem_Q_fts mem_Q_ht memoB_eq nL nL_mul okB patsum_le
  pmap_eq_map_of prod_ite_le' qpow qpow_eq qq ratio_count_ge rep_div rep_lt` (and `failMass`,
  `failMass_decodeHWots_eq`, `fmR`, `fmR_nonneg`, `ht_range_fail` from `BudgetsInfra` / `BudgetsSignNum`).
  Of these, the ones whose statement must change with the target decoder (what CapReduce will consume):
  * `layerFails_iff`: the decode becomes `decodeTargetC l (canonTgt h skSeed pos l) (h (wireHWots …)) = none`;
  * `ratio_count_ge`: takes one `Bad : BitVec 256 → Prop` for every block; with the target the predicate depends on
    the block through the top bit, so CapReduce needs a per-block form `Bad : Nat → BitVec 256 → Prop` with
    `∀ x < n, card {u // Bad x u} = m` (same bound `C(n,k)·(m/2^256)^(kR)`; proof as now with
    `card_fun_forall_dep` on `S.biUnion Q`, the coordinate's block being unique by `hdisj`);
  * `failMass (decodeHWots l)` → the target decoder's fail mass at any `t < T_l`, equal to `fmR l` (same count,
    `474·N·2^120` accepted; `PRTail2899.card_rejSetT` proves the count); `fm_pow_le_qq` likewise;
  * `canonCur_congr`, `layerFails_congr_hash`: the target reads only tag-0/1 answers (`PRScheme2899.tgtX_congr`
    style), so the same hypotheses suffice.
  CapReduce's own `layerFails_iff_QB'`, `badSet'`, `blockBad'`, `BadQ'`, `card_gw'_allBad` will take the target
  `tgtFix' glo l x := canonTgt (hLo' D glo) (skSeedOf sk) (x * 2^htBitOffset l) l` (fixed by the structure answers).
- `Ext2899/IdealSecure2899Final.lean` imports the security, budget and machine modules. The combined build below tested `Ext2899/IdealSecure2899Final.lean` against those dependencies.
- Frontier run `c-ideal-20261206T020536.log` (exit 1; the script shows only the first 220 error lines):
  first failures `Bgs4.Ext2899.BlindGame2899.Localize` and `.SignSecrets` (missing declaration: `gcStripSig`), and
  `Bgs4.BudgetsSign`.

# CapReduce2899

## Ext2899/CapReduce2899.lean · DONE (built, exit 0, `c-cap-20261206T025504.log`; axiom receipt `c-cap-20261206T025446.log`: a temporary theorem referencing `trimmed_ideal_le_plain`, `prob_exists_signIdeal_ne_plain`, `fiber_bound_cap32`, `card_gw'_allBad`, `layerFails_iff_QB'`, `rr'_le`, `sign_ne_implies_CapEv'` depends on `[propext, Classical.choice, Quot.sound]`; the temporary file is removed)
Derived from the parent and the earlier accepted family (Apache 2.0). The budget dependencies are `lt3_of_t01`,
`failMass_decodeTargetC` and `ratio_count_ge_dep`; path rejection supplies `Ext16b.canonTgt_congr`, `Ext16b.tgtX` and `Ext16b.tgtX_lt`.
- NEW `canonTgt_hOf' sk D glo gm gw pos : canonTgt (hOf' D glo gm gw) (skSeedOf sk) pos =
  canonTgt (hLo' D glo) (skSeedOf sk) pos` (the target is fixed by the structure answers).
- NEW `decB' sk D glo l x := Carry1.decodeTargetC l (Ext16b.tgtX (hLo' D glo) (skSeedOf sk) l x)` (the block's
  decoder; it depends on the block through the top address bit) and `failMass_decB' sk D glo (hl : l < D_LAYERS) x :
  failMass (decB' sk D glo l x) = failMass (decodeHWots l)`.
- `layerFails_iff_QB'`, `badSet'`, `blockBad'`, `BadQ'`: the decoder `decodeHWots l` → `decB' sk D glo l x`
  (resp. `b.1 b.2`). Same arguments.
- `card_gw'_allBad`, `rr'_le`, `badPos'_card_le`, `good'_card_ge`, `card_good'_ne_zero`, `ConcBad32'`, `CapEv'`,
  `cap_link'`, `sign_ne_implies_CapEv'`, `conc_tail32` (still about `failMass (decodeHWots l)`): same statements.
- `fiber_bound_cap32`: the concentration step uses `ratio_count_ge_dep` with `decB' sk D glo l` and
  `f = failMass (decodeHWots l)` (was `ratio_count_ge` with one predicate); statement unchanged.
- Section 3 (`signTryLoop_none_of_all_bad`, private) and `cap_link'`: the signer's `layerTgt tbl gd.pos.toNat` is
  rewritten to `canonTgt h skSeed gd.pos.toNat` by `layerTgt_canon` (`signHtLoopE`/`signHtLoop` take the target).
- SAME statements and values: `kCap`, `cap_tail32`, `total_cap_tail`, `signIdealPlain_none_of_all_bad`,
  `interactTrimmed_eq_of_sign_agree`, `gameTrimmedWithSk_eq_of_sign_agree`, `prob_exists_signIdeal_ne_plain`,
  `shared_event_add_le`, `trimmed_ideal_le_plain` (`+ ENNReal.ofReal ((1 / 2 : ℝ) ^ 138)`).
- For the final assembly: nothing changes at the use site of `trimmed_ideal_le_plain`; it is proved against the
  security definitions `gameTrimmed`, `progWith`, `signPlain` and the scheme's `signIdeal`/`signIdealPlain`.
