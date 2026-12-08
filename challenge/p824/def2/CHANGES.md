Working notes from the build of the 2,822-byte scheme definitions; kept for their technical detail.

# Definitions for the 2,822-byte row

**SPEC §8 header departures: none.** No live declaration was removed. The four edited modules are under
the 2,825-byte entry's `submission/ShrincsGolfCandidate/M167_2832/`. Names below are relative to
`ShrincsGolfCandidate.M167_2832`; only WotsCode and Scheme add their own namespaces.
The contract and numeric witnesses are the inputs.

## Existing declarations

| File / names | Change from the 2,825-byte entry |
|---|---|
| Params: `S_BYTES`, `m167Sizes` | External size is Wide size minus the number of holes: 2,822, or 2,823 with only layer 1 disabled. |
| Params: `htV`, `N_HTX_0`, `N_HTX` | Shape A, layers 0, 1 and 3: sum 419 → 418; count 4286127012070756289282200381174720 → 4235435847296044771504420980982282. Shape B and `N_HTX_2` are unchanged. |
| Params: `htCarryT`, `htMaxCtr` | A carry 42176 → 42681. Caps 0/1: 672396 → 680443; top: 2689581 → 2721772. Layer 2 retains 35297 and 733984. |
| Params: `htAuth0RemLim`, `htAuth0HiRadix` | A ceiling quotient 4286205600975639195630637333984420 → 4235491376180233797589507279541878; high radix 212 → 209. |
| Params: `AUTH_TOP_HI_RADIX` | 70 → 111, the high radix above 96 bits of q′, equivalently above 104 bits of staged 256q′. `AUTH_TOP_REM_LIM` is still the semantic q limit. |
| Params: `wire_bytes_sum`, `VERIFY_COMPS`, `verify_comps_le_limit` | The existing region sum ends in `WIDE_BYTES` (still 2,825). Verifier bound 2317 → 2314; cross-multiplication uses the compact size, slack 3926. `KEYGEN_COMPS` and `keygen_comps_le_budget` still price only the 392639-block zero-tweak success. |
| WotsCode: private `dpHalfEval_0` | The exact kernel calculation uses (43,41,11,11,418) and the new count. `dpHalfEval_2` stays (53,51,10,11,471). No change to MITM ordering or the general counting algorithm. |
| Codec: `Sig`, `bit_offsets_total`, `encodeSig` | `Sig := Bytes WIDE_BYTES`; the existing packer and bit-offset identity explicitly use this width. Physical width and offsets remain 22600 bits and (20520,21040,21136,21264). |
| Codec: `Encodable`, `auth0Strip`, `auth0Reconstruct`, `auth0Strip_rem_lt` | New caps and high radices for Wide fields; carry stripping/reconstruction use the new A carry. The literal A division/bound in the proof is 42681 / radix 209. |
| Codec: `smallRadList`, `smallRadList_prod_eq`, `smallRadList_prod_lt`, `decodeSig`, `decodeSig_encodeSig`, `encodeSig_decodeSig`, `decodeSig_encodable` | Both Wide directions use the new head: 680443,680443,733984,2721772,111,209,209,253,209,64. The tail remains five 146s and 166 136s. Wide inverse and range lemma headers are preserved. For the bound, split 166 = 2 + 41·4, bound 136^41 by 6149·2^278 and the remaining mantissa by 2^224, then combine scales symbolically. No closed decision on the full product or 2^1336. |
| Scheme: `buildL3HeapM`, `keygenIdeal` | The builder returns `PadResult (L3Heap × L3RootOutput root)`, with Unit for false and raw 256 bits for true. It freezes the winning labels before the final key hash. Keygen returns `Option PublicKey`; exhaustion has no root hash, public key, or sentinel. |
| Scheme: `signHtLayerM` | Returns `PadResult (Option HtOut)`. On lower WOTS success, reuse the precomputed sibling; walk the halves left then right. Capture postorder by (height, physical index), including both ordinary halves. A winning path patches the auth list before dropping auth[0] and selects the right output half. .found none is only a WOTS miss. |
| Scheme: `signAttemptM`, `signTryLoopMemo` | Strict attempts return `PadResult (Sum Nat CompactSig)`; memo retries return `Option CompactSig`. Only .found (.inl layer) can update vetoes and increment rejection count. Structural exhaustion stops without another draw. |
| Scheme: `signTryLoopPlain` | Same arguments, now `Option CompactSig`. Its attempt totalizes lower exhaustion with the already computed ordinary path and pair. |
| Scheme: `signIdealWithFuel`, `signIdealPlainWithFuel`, `signIdeal`, `signIdealPlain` | Return `Option CompactSig`. Both signing variants build/search the top once, before the one salt PRF, and return none on exhausted top. |
| Scheme: `verifyHtLayerM`, `verifyIdeal` | Third layer-verifier argument is `carryMsg : Nat` in the former `authTop : Node` position. Result tuple and all other arguments remain ordered as before. Decode compact, carry the message residue through BGS, climb to the actual half, restore the opposite, strictly check the top candidate in Nat, then hash the ordered pair. External input is `CompactSig`. |

The following source names have unchanged bodies or symbolic statements that depend on the changed values above. This
also lists proof-only dependencies so the effective obligations can be located without scanning a diff.

- **Params:** `htMaxCtr_pos`, `htCarryT_pos`, `nHtx_pos`.
- **WotsCode validity and ranking:** `wotsValid`, `wotsValidX`, their two `DecidablePred` instances,
  `dpCnt_total_eq`, `card_validWotsX`, `mitmPref_total`, `unrankWots`, `rankWots`,
  `listToWotsDigits_validX`, `unrankWots_validX`, `rankWots_unrankWots`, `unrankWots_inj`,
  `unrankWotsEquiv`, `rankWots_lt`, `unrankWots_rankWots`.
- **WotsCode gates and permutations:** `wots_x144_cap`, `htCarryT_mul_nHtx_le_merkle`, `decodeHWotsCarry`,
  `decodeHWotsTarget`, `decodeHWotsCarry_some_iff`, `decodeHWotsTarget_some_iff`,
  `decodeHWotsCarry_hwBuild144`, `decodeHWotsTarget_isSome_iff`, `decodeHWotsTargetToFun`,
  `decodeHWotsTargetInvFun`, `decodeHWotsTargetEquiv`, `card_decodeHWotsTarget_some`,
  `carryShiftX`, `carryShiftX_lt_cap`, `carryShiftX_lt144`, `carryShiftX_inv`, `carryShiftFn`,
  `carryShiftFn_inv`, `carryShift`, `carryShift_decodeHWotsTarget`.
- **Codec:** `authTopStrip_rem_lt`, `auth0Strip_carry_lt`, `auth0Reconstruct_strip`,
  `auth0Reconstruct_inMerkle`, `smallRadList_length`, `smallDigitsOf_valid`, `decodeSig_of_parts`,
  `smallRadList_getD_step1`, `smallRadList_getD_chains`, `smallRadList_getD_merkle`.
  `mkDecodedSig`, `smallDigitsOf_mkDecodedSig`, `encodeSig_mkDecodedSig` still refer to the Wide `Sig`.
  In particular `mkDecodedSig` itself does not divide the top field by 256.

## New source declarations

**Params**

- Public definitions and types: `searchedLayers`, `padEnabled`, `PAD_TRIALS`, `wideHoleFor`, `wideHoles`, `WIDE_BYTES`, `padBase`, `padJoins`, `padMod`, `COMPACT_REGION0_BYTES`, `COMPACT_REGION1_BYTES`.
- Public lemmas: `compact_wire_bytes_sum`.

**Codec**

- Public definitions and types: `CompactSig`, `compactWide`, `expandWide`, `clearLow8`, `restoreLower`, `shortMerkle`, `instDecidableShortMerkle`, `stageNormalized`, `wideForPack`, `normalizeOpening`, `NormalizedEncodable`, `encodeNormalized`, `encodeCompactSig`, `unstageWide`, `decodeCompactSig`, `topDigit`, `restoreTop`.
- Public lemmas: `compactWide_expandWide`, `restoreLower_clear`, `clearLow8_restoreLower`, `normalized_top_lt`, `encodeCompactSig_eq_normalized`, `decodeCompactSig_encodeNormalized`, `decodeCompactSig_encodeCompactSig`, `encodeNormalized_decodeCompactSig`, `decodeCompactSig_normalized`, `authTopStrip_stage_lt`, `restoreTop_strip`, `restoreTop_converse`, `restoreTop_some_iff`, `encodeCompactSig_restored`.
- Private definitions and types: `smallHeadWeight`, `skipByte`, `unskipByte`, `liftByte`, `lowerByte`, `HolesZero`, `clearSlots`.
- Private lemmas: `tailChunkBound`, `smallMantissaBound`, `splitTail`, `scaleBlock_lt`, `scaleBlock_eq`, `unskip_skip`, `skip_unskip`, `lower_lift`, `lift_lower`, `lift_before`, `lower_none`, `lift_mono`, `lift_lt`, `holes_sorted`, `lift_end`, `compact_bit`, `expand_bit`, `expand_zero`, `expand_compact_aligned`, `lowMask_bit`, `clearLow8_bit`, `low_zero_iff`, `clearLow8_low`, `clearLow8_self`, `unstage_stage`, `stage_unstage`, `normalized_full`, `topHole_mem`, `hole_kind`, `encode_top_bit`, `encode_merkle_bit`, `clearLow8_high`, `clearLow8_digit`, `clearSlots_keptBit`, `smallDigitsOf_clearSlots`, `encode_clear_kept`, `compact_encode_clear`, `encoded_normal_zero`, `decoded_wide_zero`, `topDigit_strip`, `topCandidate_mod`.

**Scheme**

- Public definitions and types: `PadResult`, `PadInputs`, `PadSpine`, `padIndex`, `PadInputs.ofNodes`, `PadSpine.lookup`, `padPrefixM`, `padAgrees`, `padNonzeroM`, `searchPadM`, `L3RootOutput`, `ordinaryL3HeapM`, `L3Heap.freeze`, `l3RootM`, `HtSubOut`, `Captures`, `capturePadNode`, `htSubtreeCapM`, `HtOut`, `signHtLayerWith`, `signAttemptWith`, `signAttemptTotalM`, `withSigningHeap`.

The new constructor/field names are `PadResult.exhausted`, `PadResult.found` (argument `value`);
`PadInputs.mk`, `PadInputs.left`, `PadInputs.basePath`, `PadInputs.sibling`;
`PadSpine.mk`, `PadSpine.tweak`, `PadSpine.path`. Compiler-generated recursors and equation lemmas belong to
their parent declarations. In `padPrefixM` each recursive prefix issues its hashes before the next join.
`padNonzeroM` recurses on variable fuel; `searchPadM` consumes no query at zero. The correctness proofs can reason about these
equations before specializing to `PAD_TRIALS - 1`. Only `searchedLayers` selects the row:
the region sizes, holes, lower captures/searches, normalization and restoration follow that selection.

## Validation

Run `python3 work/replay.py --failures` from the workspace. The replay reads the four-layer parameters
from the edited Params and independently implements query frames, WOTS/BGS unranking, the actual heap build,
postorder capture lists, strict and plain branches, skipping/patching, Wide staging, byte deletion/insertion and verifier.
It imports no project Python. It checks the full 418 cumulative table and the corresponding row in
`constants.json` in addition to the following vectors.

| Zero 32-byte key and message | Keygen | Sign | Verify |
|---|---:|---:|---:|
| SHA-256 compression blocks | 392659 | 3859301 | 2314 |
| SHA-256 oracle calls | 390099 | 3843941 | 2294 |
| Constant-zero oracle, compression blocks | 392639 | 3404129 | 2314 |

SHA-256 pk bytes: `a1e6d982b8b63fd228185be2b9b1d400`. The signature is 2822 bytes; its SHA-256 is
`67a6d1beb7ea18712f974b60957f1e55eb3a86839123c5ece54ecba0c76e8f6b`.
Searches (layer, tree, t): **(3,0,10), (0,51931383,0), (1,50714,250)**. Salt trial 364673,
leaves (916,247,26,99), counters (23013,8146,43205,15115). The zero oracle yields zero pk and signature.

Tests also cover every live leaf's selected sibling in both half orientations, the last permitted trial,
the exact failed-build counts, top and lower strict aborts versus plain lower totalization, a 2823-byte
fallback opening with a retained low byte of 01, both wire layouts, invalid length, the last valid and
first invalid SMALL, and both carry range rejects (including the 2313-block top reject).
A separate comparison against the supplied executable reference matched outputs and SHA-256 of all
ordered query frames on the SHA vector for each program.

Lean 4.33.1 is available here with Init only. Isolated checks use the new codec proof bodies, the actual
bit-vector and layout definitions, and the existing Wide inverse interfaces; Scheme definitions are elaborated
with the unchanged oracle/dependency interfaces. Both masks were checked; the isolated codec proof checks
peaked at 451 MiB for the three-hole layout and 450 MiB for the fallback. The two exact numerical WOTS DP
witnesses were separately checked by the Lean kernel. These are not a four-module project build:
the direct compilation of Params stops at its first import, `unknown module prefix 'ShrincsGolf'`.
Mathlib and the organizer's compiled dependencies are absent. The integrated build remains unchecked here.
