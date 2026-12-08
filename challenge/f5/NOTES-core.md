Working notes from the build of the F5 dense decoder interface; kept for their technical detail.

# Dense decoder interface: `DigitsCarry.lean` and `Spec.lean`

Paths below: `CH` = `challenge`,
`F` = the leader's `submission/ShrincsGolfCandidate/F5_2871` (read only),
`O` = our overlay `CH/f5/lean/ShrincsGolfCandidate/F5_2871`.

## State

| File | State |
|---|---|
| `O/DigitsCarry.lean` | done; real build `BUILD_EXIT=0`, log `f-core-20261206T043610.log` (both files against the final `DenseRank`); every `#print axioms` line reads `propext, Classical.choice, Quot.sound` |
| `O/Spec.lean` | done; real build `BUILD_EXIT=0`, same log |
| frontier (leader files unchanged) | recorded below |

## What `O/DigitsCarry.lean` defines (namespace `ShrincsGolfCandidate.F5_2871.Digits`, as the leader's)

Imports: the leader's `Digits`, `Requests`; `F5d.DenseGate` (`denseP`, `denseT`, `denseT_pos`); `F5d.DenseFiber`
(`flat`, `denseValid`, `denseLabel`, `denseRank`, `denseAccept` and the lemmas `denseValid_iff`, `denseLabel_lt`,
`denseRank_lt`, `flat_div`, `flat_lt_of_valid`, `denseValid_zero`, `dense_eq_of_label_rank`,
`card_denseAccept_eq_layerCount`); `F5d.DenseRank` (`unrank`, `rankOf`, and the theorems `unrank_lt`,
`unrank_sum`, `rankOf_unrank`). No definition of either F5d file is repeated here.

- `htP` = 15, 16, 15, 14 (own `match` definition, the leader's shape); `htP_eq_denseP`, `denseT_eq_pow`
  (`F5d.denseT l = 2 ^ htP l`), `htP_le_16`.
- `wotsValidC l lo hi := F5d.denseValid l (lo, hi)` (`decide (1 ≤ X ∧ X ≤ T * C)`, `X = F5d.flat (lo, hi)`),
  `payloadC l lo hi := F5d.denseLabel l (lo, hi)` (`(X - 1) % T`),
  `extractDigitC l lo hi c := if wotsValidC l lo hi then F5d.unrank l (F5d.denseRank l (lo, hi)) c else 0`,
  `wotsAcceptC`, `wotsValidAns`, `wotsAcceptAns` with the leader's bodies (so `unfold wotsAcceptAns wotsAcceptC`
  followed by `Bool.and_eq_true` still gives `wotsValidC … = true` and `decide (payloadC … = t)`, which the
  leader's `Spec`, `Extraction`, `HtSignProof` rely on). `wotsAcceptC l lo hi t` is definitionally
  `F5d.denseAccept l (lo, hi) t` (`wotsAcceptC_eq_denseAccept`, proved by `rfl`).
- `carryTarget`, `carryClear`, `carrySplice`: the leader's definitions, unchanged text (only `htP` widened).
- New helper lemmas (all proved): `wotsValidC_iff`, `wotsAcceptC_iff`, `wotsAcceptC_eq_denseAccept`,
  `wotsValidC_zero` (the pair `(0, 0)` is invalid), `payloadC_lt` (unconditional),
  `validC_rank_lt` (`F5d.denseRank l (lo, hi) < layerCount l`), `extractDigitC_of_valid`,
  `extractDigitC_of_invalid`.

## Kept lemmas: same statement or restated

| Lemma | Status |
|---|---|
| `carryTarget_lt` | same statement |
| `carryTarget_carryClear` | same statement (proof uses `htP_le_16`) |
| `carrySplice_carryClear` | same statement |
| `carryClear_carrySplice` | same statement |
| `carryTarget_carrySplice` | same statement |
| `validC_payload_lt` | same statement (the hypothesis is now unused, kept for callers) |
| `validC_hi_lt` | same statement (`hi.toNat < 5 * 2^61`, from `X ≤ T*C < 5 * 2^125`) |
| `extractDigitC_lt` | same statement |
| `extractDigitC_le_max` | same statement |
| `extractDigitC_sum` | same statement |
| `acceptC_inj` | **restated** (below) |
| `card_wotsAcceptC_eq_layerCount` | same statement |
| `card_loNodeM_eq`, `unpackNodeM`, `packNodeM_unpackNodeM` | same (the leader's text) |
| `card_wotsAcceptAns_ge`, `card_wotsAcceptAns_le` | same statement (the leader's proofs, unchanged) |
| `htP_le_14` | **retired**, replaced by `htP_le_16 (l) : htP l ≤ 16` |

`acceptC_inj`, old:

```lean
theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c, c < htL l - 1 → carryDigit l p.1 p.2 c = carryDigit l q.1 q.2 c) : p = q
```

new (all `L` coordinates of `extractDigitC`):

```lean
theorem acceptC_inj (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hd : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c) : p = q
```

Proof: equal digits give `unrank l rp = unrank l rq`, so `rp = rq` by `rankOf_unrank`; both labels are `t`; so
the pairs are equal by `F5d.dense_eq_of_label_rank` (`flat_eq` and `flat_injective`).

`card_wotsAcceptC_eq_layerCount` is `F5d.card_denseAccept_eq_layerCount` (the words `X = 1 + t + T * r`,
`r < C`); it needs no rank theorem. With the leader's fiber lemmas it gives `card_wotsAcceptAns_ge/le`, so all
three counting lemmas are already free of every stub (their `#print axioms` lines read
`propext, Classical.choice, Quot.sound` in the scratch build). Only `acceptC_inj` (`rankOf_unrank`),
`extractDigitC_lt` (`unrank_lt`) and `extractDigitC_sum` (`unrank_sum`) depend on the rank theorems.

## Retired names and every leader file that used them (line numbers in `F`)

Found with a scan of every `.lean` file under the leader's `submission/` for the bare name (no qualified uses
exist; checked separately). Uses inside the leader's own `DigitsCarry.lean` are not listed.

| Retired | Users |
|---|---|
| `htR` | `Machine/Base.lean:2205`; `Machine/WotsEvalProof.lean:369,370,447,457,458,460,466,471,519,521,531,544,895` |
| `htQ1` | `Machine/Base.lean:2206`; `Machine/WotsEvalProof.lean:371,498,508,509,511,516,519,521,874` |
| `htR_pos`, `htQ1_pos` | none |
| `htR_mul_Q1` | `Machine/WotsEvalProof.lean:519` |
| `htLHiC` | `Digits.lean:54` (a doc comment only); `Machine/Base.lean:2202`; `Machine/WotsEvalProof.lean:201,206,269,275,289,323,326,601,628,684` |
| `htLimHiC` | `Machine/Base.lean:2204`; `Machine/WotsEvalProof.lean:323,367,368,496,500,504,508,509,511,516,521,533,544,627,874` |
| `htLHi_pos` | none |
| `htL_eq` | `CarryFacts.lean:67`; `Machine/WotsEvalProof.lean:225,324,335,375` |
| `limLo_payload`, `limHiC_payload5`, `limHiC_payload` | none |
| `htLimHiC_pos` | `Machine/WotsEvalProof.lean:368` |
| `carryDigit` | `Machine/WotsEvalProof.lean:329,331,762` |
| `carryPrefix` | `Machine/WotsEvalProof.lean:321,325,334,336,645,647,681,682,685,690,695,704,705,706,707,709,720,722,793,815` |
| `carryDigit_lt` | `Machine/WotsEvalProof.lean:338` |
| `htP_le_14` | `Machine/HtTreeSignProof.lean:426`; `Machine/WotsEvalProof.lean:520`; `Wire.lean:287,343` |

Names whose meaning changed while their spelling stayed the same:
`htP` (values), `wotsValidC`, `payloadC`, `extractDigitC` (definitions). Their users, from the same scan:
`htP`: `Completeness.lean:538,568`; `Machine/Base.lean:2208`; `Machine/HtSignProof.lean:638,639,642,643,645,1152,1155`;
`Machine/HtTreeSignProof.lean:423,427,428,433,435,469,521,551`; `Machine/HtVerifyProof.lean:1230`;
`Machine/WotsEvalProof.lean:519,520,522`; `Spec.lean:448,453`; `Wire.lean:285-376` (20 lines).
`payloadC`, `wotsValidC`, `extractDigitC`: `CarryFacts`, `Extraction`, `SecCarrySites`, `SecCarryWidth`,
`SecFinalTransfer`, `SecFinish`, `SecFinishMid`, `Spec`, and the machine files `HtSignProof`, `HtVerifyProof`,
`WotsEvalProof`. Outside the machine files these use only the kept lemma statements (read, not yet compiled,
because they all sit behind `Wire`).

## `Spec.lean` changes (`O/Spec.lean`, from `F/Spec.lean`)

- `SIG_BYTES` 2871 → 2870; `MID_BYTES` 171 → 170 (1,360 of 1,366 middle bits); `REM_MID_BITS` 7 → 6;
  `TOP_BITS` 224 → 223 (6 + 129 + 23 + 24 + 20 + 21).
- `wire_bytes_sum`: same statement (2040 + 580 + 170 + 80 = 2870), same proof.
- `tail_limit_lt`: same statement; proof now `5^179 * 2^223 < 2^416 * 2^223 < 2^640`.
- Header docstring: derivation line, 2,870, `P = [15, 16, 15, 14]`; the `Sig` docstring says 2,870.
- Unchanged and still proved: `verify_comps_le_budget` (`5024 * 2349 ≤ 4121 * 2870`), the ideal signer and
  verifier, `WireCodec`, `verify_sign_eq_true`, `verifyWireF_signWireF` (their proofs use only the kept shapes).

## Consequences for `Wire.lean`

1. `htP_le_14` → `htP_le_16` at `Wire.lean:287,343`, and the `(_hP : P ≤ 14)` / `(hP : P ≤ 14)` premises of
   `nodeM125_mkCarriedNodeM`, `carriedLo96_mkCarriedNodeM`, `carriedMid_mkCarriedNodeM` to `P ≤ 16`
   (the arithmetic `29 - P + 96 + P = 125` needs only `P ≤ 29`).
2. Middle bits: `allMid : BitVec 1375` → `BitVec 1366`, `midLo : BitVec 1368` → `BitVec 1360`, `remMid : BitVec 7`
   → `BitVec 6` at `Wire.lean:672,674,675,685,699,1063,1064,1090,1091,1092,1149,1196,1214,1246,1247`; the
   carried slots' middle widths `29 - htP l` become 14, 13, 14, 15 automatically.
3. Raw offsets: the tail starts at bit `8 * 2790 = 22320` (was 22328): `Wire.lean:712` (`extractLsb' 20960 1368`
   and `22328 640` → `20960 1360`, `22320 640`), `:1110`, `:1196`, `:1305-1307` (`640 + 1368` → `640 + 1360`).
4. `topBits : BitVec TOP_BITS` is now 223 bits: the concatenation at `:680` and `:1098`
   (`21 + 20 + 24 + 23 + 129 + 7` → `… + 6`), the `extractLsb' 0 7` of `remMid` at `:1121`, `:1260`, and the
   docstring at `:14`.
5. The tail limit test must reject `tail ≥ 5^179 * 2^223` (SPEC §4); with 223 top bits the field no longer fills
   whole limbs, so check the canonicity argument of `decode_encode`/`encode_decode` (`:1192`, `:1310`).

## Build record (all on the build host, `tools/vmbuild.sh f-core …`)

The developmental version of `F5d/DenseRank.lean` contained the definitions (`cnt`, `splitPrefix`, `unrank`, `rankOf`, …) but lacked the
SPEC §3 theorems. The diagnostic overlay (`F5_OVERLAY` outside the repository) contained the two core files,
`F5d/DenseGate.lean`, `F5d/DenseFiber.lean` and `F5d/DenseRank.lean` with the five SPEC §3 statements proved by `sorry`.
Every `sorryAx` in those builds came from that copy. With no overlay `Wire.lean`, the `f-f-core` dependency checks used the parent’s `Wire.lean` and `CarryFacts.lean`.

| Target | Result | Log on the host |
|---|---|---|
| `F5_2871.DigitsCarry` (first form, own `digestX`, stubbed DenseRank definitions too) | `BUILD_EXIT=0` | `f-core-20261206T041028.log` |
| `F5_2871.Spec` (on the first form) | `BUILD_EXIT=0` | `f-core-20261206T041047.log` |
| `F5_2871.DigitsCarry` + `F5_2871.Spec` (current form, on the real DenseGate, DenseFiber and DenseRank definitions) | `BUILD_EXIT=0`; `acceptC_inj`: propext, sorryAx (scratch), Classical.choice, Quot.sound; the three counting lemmas: propext, Classical.choice, Quot.sound | `f-core-20261206T042404.log` |
| **real overlay**, `F5_2871.DigitsCarry` (DenseRank failed at `:786:49`) | `BUILD_EXIT=1` in `F5d/DenseRank.lean`, not in our files | `f-core-20261206T042646.log` |
| **real overlay**, `F5_2871.DigitsCarry` (DenseRank with all five SPEC theorems proved) | `BUILD_EXIT=0`; `acceptC_inj`, `card_wotsAcceptC_eq_layerCount`, `card_wotsAcceptAns_ge`, `card_wotsAcceptAns_le`: propext, Classical.choice, Quot.sound; no `sorry` in the log | `f-core-20261206T043059.log` |
| **real overlay**, `F5_2871.Spec` | `BUILD_EXIT=0` | `f-core-20261206T043118.log` |
| **real overlay**, `F5_2871.DigitsCarry` + `F5_2871.Spec` on the final `DenseRank.lean` (no `sorry`; the build replayed the same content) | `BUILD_EXIT=0`; the four `#print axioms` lines: propext, Classical.choice, Quot.sound | `f-core-20261206T043610.log` |

The integrated `f-f-core` tree uses the overlay’s `Wire.lean` and `CarryFacts.lean`. The comparison with the unchanged parent `Wire` uses a scratch overlay containing the parent’s `Wire.lean` and `CarryFacts.lean`.

## Parent modules checked against the two core files

| Target | First errors |
|---|---|
| `Wire` | `BUILD_EXIT=1`, `f-core-20261206T041112.log`, the same list again on the current form at `f-core-20261206T042507.log`. `Wire.lean:287:13` and `:343:13` unknown identifier `htP_le_14` (unsolved goals at `:286:61`, `:342:87`); `:680:35` type mismatch, `c3 ++ c2Lo ++ c1 ++ c0 ++ s.salt ++ remMid : BitVec (21+20+24+23+129+7)` expected `BitVec TOP_BITS`; `:682:2` `tail640 ++ midLo ++ merkleLo ++ chainLo : BitVec (640+1368+4640+16320)` expected `Bytes SIG_BYTES`; `:773:2`, `:778:22`, `:778:47` heartbeat timeouts (whnf, tactic, pending mvars); `:1031:10`, `:1034:10`, `:1037:10`, `:1041:10` maximum recursion depth; `:1098:35`, `:1106:28` the same two width mismatches in the proof copy; `:1121:50` `extract_append_lo` against `extractLsb' 0 7 topBits = remMid`; `:1260:75` `topBits : BitVec TOP_BITS` expected `BitVec (21+20+24+23+129+7)`. All follow from the list in the previous section: the timeouts sit in `decodeMerkleNode_encode` (`:760`), whose `extract_append_shift _ _ (by decide)` side conditions are about the Merkle middle widths (559 → 550), and the recursion-depth errors in `decode_cleared` (`:1026`) follow from the mis-typed codec definitions above them (read, not separately verified). |
| `CarryFacts` | not reachable: imports `Wire`. Read: `wots_incomparableC` (`CarryFacts.lean:65-71`) does `apply acceptC_inj l t hp hq; intro c hc; have hLe := htL_eq l; …`; with the restated `acceptC_inj` the whole tail is `exact acceptC_inj l t hp hq heq` (`heq` is already proved at `:61-64`). `wots_pos_chainC`, `verify_steps_sumC` use kept statements only. |
| `Completeness` | not reachable: imports `CarryFacts`. Read: uses `htP` only through `Target (some l) = Fin (2 ^ htP l)` (`:538`, `:568`), `carryTarget_lt` (`:583`) and `card_wotsAcceptAns_ge` with its kept statement (`:680`); no edit expected beyond what `Budgets` needs. |
| `Extraction` | not reachable: imports `CarryFacts`. Read: `:1384-1560` use `payloadC`, `wotsValidC`, `extractDigitC_le_max/_lt`, `validC_payload_lt`, `carryTarget_carrySplice`, `carrySplice_carryClear`, `carryClear_carrySplice`, `wots_incomparableC`, all with kept statements; no edit expected. |
| `Machine.WotsEvalProof` | not reachable: imports `Machine.Base`, which imports `Wire` and `Machine.Images`. `Machine.Images` itself fails (next row). Read: `Machine/Base.lean:2201-2208` (`htParamField` fields 5, 7, 8, 9 use the retired `htLHiC`, `htLimHiC`, `htR`, `htQ1`; field 11 `htP` changes value, so `checkHtParams` at `:2214`, a kernel decision against the image's data bytes, fails until the data changes); `WotsEvalProof` uses every retired rectangle name (table above) and is replaced by package 6a. |

Also built, as the other modules that depend on `DigitsCarry` without `Wire` (log
`f-core-20261206T041229.log`): `SaltTape`, `FoldScan`, `SaltLedger`, `SecAdvanceBase`,
`SecAdvance`, `SecBlindGame`, `SecCodec`, `SecCoverage` build unchanged. `Machine.Images` fails
(`f-core-20261206T041940.log`): `Machine/Images.lean:458:0` `submission.sizes.signature = 2871 := rfl`
is no longer definitional (the literal 2871); `Machine.AutoLayout` sits behind it.

Other literals of the old size in the parent tree: `Budgets.lean:14,15,45,53,61`
(`change 5024 * n ≤ 4121 * 2871` at `:61`), `Certificate.lean:11,56,66` (574200), `submission/Solution.lean:10,25`.

## Ranking and fiber dependencies

The only ranking declarations used by `DigitsCarry` are `unrank`, `rankOf`, `unrank_lt`, `unrank_sum` and
`rankOf_unrank` in their SPEC §3 forms; `rankOf_lt` and `unrank_rankOf` are also available. The remaining dependencies are the `DenseFiber` definitions and lemmas above. A change to their names or statements first affects `DigitsCarry`.

The two modules have no open obligations. Every other target in the dependency table imports `Wire`.
