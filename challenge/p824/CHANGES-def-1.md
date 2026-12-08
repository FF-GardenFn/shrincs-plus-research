Working notes from the build of the 2,824-byte scheme and codec; kept for their technical detail.

# Definitions for the port from c5cfe450 to 2,824 bytes

The external signature is `CompactSig` (22,592 bits); `Sig` is the 22,600-bit **Wide** type. The live `encodeSig` / `decodeSig` pair still interprets old 2,825-byte wires with their original counters and radices, including 733984, 70 and 253. Those three numbers occur in the *historical* table only. The port uses 744937, 111 and 249. The shared 2,825-byte **staging buffer** has Wide geometry but uses the **port** table; it is not an encoding of the full opening in the live codec.

| Stage | Meaning of `ParsedSig.authTopRem` | Interface |
|---|---|---|
| Signer's full opening | `q = y / 128500`, for the opposite frozen half `y` | `encodeCompactOpening` |
| External record | `q′ = q / 161`; low 96 bits little-endian at bytes 2565–2576, high digit in SMALL167 | `encodeCompactSig`, `decodeCompactSig`, `CompactEncodable` |
| Work buffer before compaction / after expansion | `256*q′` in the 104-bit-plus-high-digit layout, so byte 2565 is zero | `encodeSigFor portRadices`, `decodeSigFor portRadices` |

Compacting an arbitrary legacy `encodeSig` by deleting a byte is **not** the port encoder. The signing encoder divides by 161 before staging; the compact decoder delivers q′ directly to `authTopRestore`. The verifier obtains `r < 128500` from H_msg. Codec acceptance (correct length and SMALL167 < P) and late Merkle acceptance (reconstructed y < M) are separate checks.

## Exact arithmetic checks

The Python calculation counts ranks with integer rows indexed by (number of digits used, sum, number of 51s). Starting with one empty word, each of 21 rounds appends digits 0 through 52, discarding states with two 51s. The two cells at sum 470 give N below; the same routine at 471 reproduced the old N. This is independent of the witness script's polynomial/sliding-window calculation and Lean's split evaluator.

With `M = 136·2^120`, `K = 123361`, `p = K·N/2^144`, the following were computed by integer division, multiplication, or Python `Fraction` (ceilings exact). **Disagreements with s1a-witnesses.json: none.** A separate replay of the supplied audit, pointed at the unmodified live sources, reproduced the entire JSON object, including the budget rows.

| Quantity | Old | Port | Calculation |
|---|---:|---:|---|
| Layer-2 V | 471 | 470 | Required one-block cut |
| N | 5121481004616311638767084951349019 | 5046182090992630561397905801875009 | DP above |
| Carry T₂ | 35297 | 35824 | floor(M/N) |
| auth0 quotient limit at 2 | 5121540284634630668751388508885369 | 5046198286811873568415524793382282 | ceil(M/T₂) |
| auth0 high radix at 2 | 253 | 249 | ceil(M/(T₂·2^104)) |
| Counter cap at 2 | 733984 | 744937 | ceil((2·30·6931471808/10^10)/(2p+p²)) |
| N_ACC at 2 | 631791018210472820069946366683366332859 | 622502068926941898684607057625102985249 | K·N |
| HT_META[2] offsets 64, 72, 80 | 4354273217, 0x712cd4b84038a71b, 0xfc822da293c4 | 4419284464, 0xc606376967100e41, 0xf8cbc5b914d6 | K·T₂, low/high 64-bit limbs of N |
| BARRETT_M2 | 0x81c51724c3b189c6 | 0x83b4d068a56c7467 | floor(2^175/N) |
| External top radix | 70 | 111 | ceil(M/(128500·161·2^96)); 128500⁻¹ mod 161 = 22 |
| Region sizes | 2565+65+28+167 | 2565+64+28+167 | 12 top + 4·13 bottom carry bytes in Region 1 |
| S / maximum verifier blocks | 2825 / 2317 | 2824 / 2316 | 1 message + 525 BGS + 4 WOTS draws + 24 leaf blocks + 35 joins + (3·419+470) chain steps |
| Allowance / cycle ceiling | 2317 / 565000 | 2316 / 564800 | floor(4121·S/5024), 200·S; cross-multiplied slack 2120 |
| SR2_NUM / U₀ | 11167323 / 20130 | 11186809 / 20165 | Upward-rounded geometric witness, then 20 retry inequalities |

`compactSmallRadList` has head `[672396,672396,744937,2689581,111,212,212,249,212,64]`. Its exact product P is the product of that head times `146^5 * 136^166`; it equals `SMALL_PROD_CERT` in the JSON and is strictly below `2^1336`. `BudgetWitnesses.lean` and the machine/rodata words are separate from the codec. The four `htPrBits`, `M_PR`, `K_HIT_144`, `HMSG_T_MSG`, leaf counts, frames, and physical indices retain their live values.

## Declaration ledger

Paths below are relative to the 2,825-byte entry's `submission/ShrincsGolfCandidate/M167_2832/`. “New” means absent from the live tree. Grouped names in a row have the same change or are the stated pair of inverse operations. `OC α` means `OracleComp HashSpec α`. Changes of meaning through an unchanged function body are included separately from source edits.

### Params.lean and WotsCode.lean

| File / names | Old → new type, value or statement |
|---|---|
| Params: `S_BYTES`, `m167Sizes` | 2825 → 2824; `m167Sizes.signature` follows. Same `Nat` / `Sizes` types; externally indexed inputs and outputs change. |
| Params: `htV`, `N_HTX_2`, `N_HTX`, `htCarryT`, `htMaxCtr`, `htAuth0HiRadix`, `htAuth0RemLim` | Layer-2 values change as in the arithmetic table. `N_HTX` and `htAuth0RemLim` change by reduction. Types and all other layers unchanged. |
| Params: `htMaxCtr_pos`, `htCarryT_pos`, `nHtx_pos` | Same statements/proofs in source; the layer-2 propositions refer to the new numbers. |
| Params: `AUTH_TOP_HI_RADIX` | 70 for the high digit of q after 104 bits → 111 for the high digit of q′ after 96 bits. `AUTH_TOP_REM_LIM` still bounds **full** q. |
| Params: `VERIFY_COMPS`, `verify_comps_le_limit` | 2317 → 2316; the inequality changes on both sides to 2316·5024 ≤ 4121·2824. |
| Params: `wire_bytes_sum` | Original region sum = `S_BYTES` → = `WIDE_BYTES`, numerically still 2825. |
| Params: `KEYGEN_COMPS`, `keygen_comps_le_budget` | 392639 and its numerical inequality unchanged. Now this is the successful zero-tweak cost; it is no longer the cost on every hash. |
| Params: `WIDE_BYTES`, `TOP_TRIALS`, `TOP_MODULUS` | New: 2825, 32768 (including zero), 161. |
| Params: `WIDE_AUTH_TOP_HI_RADIX`, `COMPACT_TOP_BYTES`, `COMPACT_REGION1_BYTES` | New: 70 for the old codec, 12 for q′'s raw part, 64 for the five external raw carries. |
| Params: `auth_top_hi_radix_eq`, `top_modulus_inverse` | New: prove the ceiling formula for radix 111 and (22·128500) mod 161 = 1. |
| Params: `compact_wire_bytes_sum`, `verify_comps_allowance`, `verify_cycle_ceiling` | New: the compact regions sum to `S_BYTES`, the integer allowance equals `VERIFY_COMPS`, and the allowed cycle ceiling is 564800. These last two are contract arithmetic, not machine bounds. |
| WotsCode: private `dpHalfEval_2` | `dpHalfEval 53 51 10 11 471 = N_HTX_2` → `dpHalfEval 53 51 10 11 470 = N_HTX_2`, still proved by `decide +kernel`. No ranking algorithm or ordering change. |

The following WotsCode names did **not** require a source edit, but their values, domains, or propositions at layer 2 now mean the 470 codebook. This matters when a consumer specializes a generic theorem or supplies a concrete `Fin` index:

| Names | Consequence |
|---|---|
| `wotsValid`, `wotsValidX`, their two `DecidablePred` instances, private `listToWotsDigits_validX` | Valid sum 471 → 470; the at-most-one-51 rule is unchanged. |
| `dpCnt_total_eq`, `card_validWotsX`, `mitmPref_total` | Total, cardinality and final prefix at layer 2 are the new N (last prefix index 471 instead of 472). |
| `unrankWots`, `rankWots`, `unrankWotsEquiv` | New layer-2 digests/ranks under the same MitM order; equivalence domain is `Fin` of the new N, codomain the new valid subtype. |
| `unrankWots_validX`, `rankWots_unrankWots`, `unrankWots_inj`, `rankWots_lt`, `unrankWots_rankWots` | Same bijection laws, now for the retuned rank interval/validity. |
| `wots_x144_cap`, `htCarryT_mul_nHtx_le_merkle` | Same strict 144-bit and Merkle bounds, with the new T₂ and N. |
| `decodeHWotsCarry`, `decodeHWotsTarget` | New threshold K·T₂·N, remainder/rank modulo N, carry modulo T₂, decoded digits at layer 2. |
| `decodeHWotsCarry_some_iff`, `decodeHWotsTarget_some_iff`, `decodeHWotsCarry_hwBuild144`, `decodeHWotsTarget_isSome_iff` | Same decoding/packing laws on the new window, carry and ranks. |
| Private `decodeHWotsTargetToFun`, `decodeHWotsTargetInvFun`; `decodeHWotsTargetEquiv`, `card_decodeHWotsTarget_some` | New inverse maps/fibers; target count over 256 bits is the new N_ACC₂·2^112. |
| `carryShiftX`, `carryShiftFn`, `carryShift`, `carryShiftX_lt_cap`, `carryShiftX_lt144`, `carryShiftX_inv`, private `carryShiftFn_inv`, `carryShift_decodeHWotsTarget` | Layer-2 carry permutation, its support and corresponding laws now use T₂=35824 and the new rank window. |

### Codec.lean

Existing live names:

| Names | Old → new |
|---|---|
| `Sig`, `bit_offsets_total` | `Bytes S_BYTES` → `Bytes WIDE_BYTES`; end offset = 8·`WIDE_BYTES`. Represented type and equality still 22600 bits. |
| `Encodable`, `smallRadList`, `smallRadList_length`, `smallRadList_prod_eq`, `smallDigitsOf_valid` | Originally defined/proved directly using live constants → specialized to the exact old Wide table. Same accepted records, digits, 181-entry length and product; use `CompactEncodable` and `compactSmallRadList` externally. |
| `authTopStrip_rem_lt` | Original upper bound named `AUTH_TOP_HI_RADIX * 2^104` → `WIDE_AUTH_TOP_HI_RADIX * 2^104` (same number). `authTopStrip` still returns (q,r). |
| `auth0Strip`, `auth0Reconstruct`, `auth0Strip_carry_lt`, `auth0Reconstruct_strip`, `auth0Reconstruct_inMerkle` | Unchanged bodies/types in source; stripping, reconstructing and their laws use 35824 in layer 2 instead of 35297. |
| `auth0Strip_rem_lt` | Layer-2 instance of the bound/proof changes from y/35297 < 253·2^104 to y/35824 < 249·2^104. |
| `encodeSig`, `decodeSig`, `decodeSig_encodeSig`, `decodeSig_encodable`, `encodeSig_decodeSig` | Direct live codec/proofs → specializations of the shared proofs to `wideRadices`; identical Wide width, accepted set, encoding and inverse laws. |
| Private `decodeSig_of_parts`, `encodeSig_mkDecodedSig` | Fixed live codec → same fieldwise reconstruction/re-encoding with an explicit `WireRadices` argument. |
| Private `smallRadList_getD_step1`, `smallRadList_getD_chains`, `smallRadList_getD_merkle` | Fixed table → lookup in an arbitrary `WireRadices.radList`; HI₁/HI_A tail digits do not depend on its head. |

New declarations:

| Names | New statement or meaning |
|---|---|
| `CompactSig` | External `Bytes S_BYTES`. |
| `WireRadices` (`mk`, `ctr`, `top`, `auth0`), `wideRadices`, `portRadices` | Counter and carry digit bounds, instantiated separately for legacy and port packing. |
| `EncodableFor`, `WireRadices.radList`, `WireRadices.radList_length`, `smallDigitsOf_validFor` | Common staging-record invariant, corresponding table, its 181-digit length, and validity of all extracted digits under that table. |
| `compactSmallRadList`, `compactSmallRadList_length`, `compactSmallRadList_prod_eq`, `compactSmallRadList_prod_lt` | The port table specified in the JSON, its length 181, its exact factorization above, and P < 2^1336. |
| `encodeSigFor`, `decodeSigFor` | Same live Wide bit layout with a supplied radix table for SMALL167. |
| `decodeSigFor_encodeSigFor`, `decodeSigFor_encodable`, `encodeSigFor_decodeSigFor` | Decode after encode on encodable records when the radix product fits; every decode is encodable; re-encode every decode to the identical input. |
| `compactWide`, `expandCompact` | Remove/insert the zero spacer at byte 2565 of a **staged** port buffer. These are bit operations only. |
| `compactWide_getLsbD`, `expandCompact_getLsbD` | Bit k before the spacer stays k; the suffix moves eight bits, with inserted bits false. |
| `compactWide_expandCompact`, `expandCompact_compactWide_getLsbD` | Compact after expand is identity on all raw strings; expand after compact clears just the spacer. |
| `ParsedSig.toCompact`, `ParsedSig.stageTop`, `ParsedSig.unstageTop` | Replace just the top field by q/161, by 256·q′, or by the staging value /256, respectively. |
| `unstageTop_stageTop`, private `stageTop_unstageTop` | Unstaging a staged record is identity; conversely on records whose spacer is zero. |
| `CompactEncodable`, `encodable_stageTop_iff` | The actual external ranges (including q′ < 111·2^96) are exactly the port staging ranges after shifting q′. |
| `encodeCompactSig`, `encodeCompactOpening`, `decodeCompactSig` | Encode an external q′ record; encode a full-q signer record by first projecting it; decode to a q′ record after checked SMALL167 decoding. |
| `decodeCompactBytes`, `encodeCompactSig_length`, `decodeCompactBytes_exact_length`, `decodeCompactBytes_wrong_length` | Arbitrary-size input API; exactly 2824 output bytes; correct lengths delegate and every other length rejects. |
| Private `encodeSigFor_top_bit`; `stageTop_high_digit`, `encodeCompactSig_top_bit`, `encodeCompactSig_top_raw` | Work-buffer top-bit access; digit 4 is q′/2^96; raw bits 20520+i are bits i of q′ for i<96, and the whole slice is q′ mod 2^96. |
| `encodeCompactOpening_top_fields` | Directly on a signer's full q, the raw slice and SMALL digit 4 are respectively (q/161) mod 2^96 and (q/161)/2^96. |
| Private `expandCompact_top_bit`; `expandCompact_encodeCompactSig` | Inserted bits are zero; expanding a compact encoding is exactly the port-radix encoding of the staged record. |
| `decodeCompactSig_encodeCompactSig`, `decodeCompactSig_encodeCompactSig_of_compactEncodable`, `decodeCompactSig_encodeCompactOpening` | Identity on compact-encodable records (also under the pilot's encodability lemma name); for a full signing record recover `some p.toCompact` when the projection is encodable. |
| Private `decodedTop_aligned`, `mapUnstage_some` | A staged decode of an expansion has top field divisible by 256; inversion of a successful unstage map supplies that staging record. |
| `encodeCompactSig_decodeCompactSig`, `decodeCompactSig_encodable`, `decodeCompactSig_eq_some_iff` | Every successful decode re-encodes to the same wire and is in range; conversely these two facts characterize success. |
| `expandCompact_small`, private `decodeSigFor_eq_none_iff`, `decodeCompactSig_eq_none_iff` | Byte 2657 becomes byte 2658; a staged decoder rejects iff SMALL ≥ its product; correct-length external input rejects iff its SMALL167 is ≥ **compact** P. |
| `authTopDigit`, `authTopQuotient`, `authTopRestore` | d = 22(x+160r) mod 161, q = 161q′+d, then the old Nat range check on 128500q+r before conversion to Node. |
| `authTopDigit_lt`, `authTopDigit_eq_mod`, `authTopDigit_unique` | d < 161; if x ≡ Tq+r, d=q mod 161; d is the only digit below 161 consistent with x,r. |
| `authTopQuotient_spec`, `authTopQuotient_unique`, `authTopQuotient_div`, `authTopQuotient_congr` | Explicit bounded-digit decomposition; equal q′ and compatible x,r imply equal full q; dividing the restored q gives q′; the reconstructed integer has x's residue even before the range check. |
| `authTopStrip_compact_lt`, `compactEncodable_toCompact_of_opening` | Every in-range opposite half fits the compact field; projection of a full port record carrying that half fits all external ranges. |
| `authTopRestore_strip`, `authTopRestore_eq_none_iff`, `authTopRestore_some_iff` | Agreeing halves restore exactly y; rejection iff the candidate is ≥ M; for r<T success iff y is in range with precisely q′, r, and x's residue. |
| `compactWire_of_opening` | For a successful decode and restoration, re-encoding the full restored opening must give that very wire. No second wire for an accepted opening. |

### Scheme.lean

| Live name | Old → new |
|---|---|
| `buildL3HeapM` | `OC (L3Heap × Option (BitVec 256))` → `OC (PadResult (L3Heap × L3RootOutput computeRoot))`. Build ordinary levels; first matching spine freezes its three nodes; exhaustion never hashes a root. |
| `keygenIdeal` | `OC PublicKey` (defaulted missing root) → `OC (Option PublicKey)`: none on exhaustion, some low 128 bits of the final ordered hash on success. |
| `signAttemptM` | `OC (Sum Nat Sig)` → `OC (Sum Nat CompactSig)`: full q from frozen opposite half → `encodeCompactOpening` on success. WOTS rejection remains the failed layer. |
| `signTryLoopMemo`, `signTryLoopPlain` | Final `OC (Option Sig)` → `OC (Option CompactSig)`. Both grind for the actual frozen opposite half mod 128500; same memo keys, fuel and retry policy. |
| `signIdealWithFuel`, `signIdealPlainWithFuel`, `signIdeal`, `signIdealPlain` | `OC (Option Sig)` → `OC (Option CompactSig)`. Search once up front; only success proceeds to salt and retries, with the exact winning heap. |
| `verifyHtLayerM` | Third argument precomputed `Node` → `topCarry : Nat`; unchanged return type. Lower indices/climbs unchanged. Top: eight joins, restore/check y, order by lf/256, then raw final hash. |
| `verifyIdeal` | Signature input `Sig` → `CompactSig`; decode q′, carry r through BGS and lower layers to the late check. Same raw-low-128-bit key comparison. |
| `signHtLayerM` | Unedited source/type: layer 2 now uses the retuned rank, target and cap; layer 3 reads the supplied frozen siblings. |
| `bgsGuardRed`, `bgsVerifyFtsM` | Documentation only: corrected stale node radices and BGS verifier count (525). No behavioral change. |

| New name | Meaning |
|---|---|
| `PadResult` (`exhausted`, `found`) | Terminal structural exhaustion or success with payload; distinct from a message/WOTS failure or the successful no-root case. |
| `L3Spine` (`mk`, `tweak`, `interval`, `parent`, `right`) | First winning t and the values at (height,index)=(6,7),(7,3),(8,1). |
| `L3Spine.lookup`, `L3Heap.freeze` | Override precisely those coordinates, and materialize the overrides in stored levels. Existing readers `L3Heap.topLeft/topRight/topSib/auth0/authMid` keep their types and bodies. |
| `searchL3NonzeroM`, `searchL3SpineM` | Variable-fuel first hit, fixed frames at parent indices 3 and 1, heights 6 and 7. Wrapper tests t=0 free, then 1…32767; both halves compared as whole naturals mod 161. |
| `L3RootOutput`, `l3RootM` | Successful payload Unit for false, raw BitVec 256 for true; only true queries the root of the ordered frozen halves. |
| `withSigningHeap`, `signingOutput` | Both signers share the tagged build→salt→loop; only the external map collapses `.exhausted` and `.found none` to none. |

### SchemeTopSearch.lean

Entire module new on live. The pilot's fixed-address search lemmas use modulus 161 here; the physical split at leaf 256 is unchanged. The three `irreducible_def` declarations also generate the named equations listed below.

| New name | Statement or meaning |
|---|---|
| `searchL3NonzeroM_zero_eq`, `searchL3NonzeroM_succ_eq`, `searchL3SpineM_eq` | Monadic equations for exhausted fuel, the next pair of queries, and the free ordinary trial. |
| `l3Candidate`, `eval_searchL3NonzeroM_succ`, `eval_searchL3NonzeroM_zero` | Pure oracle observation of one candidate and one-step evaluation equations. |
| `eval_searchL3NonzeroM_spec` | By induction on variable fuel: exhaustion means every trial missed; success gives the first in-range candidate, its actual labels, agreement, and absence of earlier hits. |
| `eval_searchL3SpineM_found` | At full fuel every winner (including zero) has tweak <32768 and its right half agrees with the ordinary left half mod 161. |
| `ordinaryL3BuildM`, `ordinaryHeapEval`, `ordinaryHeapEval_def`, `eval_ordinaryL3BuildM` | The pre-search monadic build, opaque observed ordinary levels, unfolding equation, and evaluation bridge. |
| `l3SearchResult`, `l3SearchResult_def`, `eval_searchL3SpineM_ordinary` | Opaque stopped result for a hash/seed, its equation, and the bridge from the scan on the ordinary heap. |
| `finishL3`, `buildL3HeapM_eq`, `eval_buildL3HeapM` | Factor build into ordinary build, search and finish; evaluate through named observations. |
| `eval_finishL3_exhausted`, `eval_finishL3_found`, `eval_buildL3HeapM_from_search` | Separate terminal/success continuations and the tagged result of the real build, with frozen pair on success. |
| `frozenHeapEval`, `frozenHeapEval_def`, `eval_buildL3HeapM_of_found`, `eval_buildL3HeapM_of_exhausted` | Opaque observed updated heap, its named equation, and build equations under named success/exhaustion hypotheses. |
| `keyOutput`, `keygenIdeal_eq`, `eval_keyOutput_found` | Optional key continuation, factorization of keygen, and value from a found raw root. |
| `l3NonzeroTrials`, `l3CommitCharge` | Number of nonzero candidates visited (32767 on exhaustion, t on a hit); one final-hash charge for a successful root request, zero on exhaustion. |
| `signingFinish`, `withSigningHeap_eq`, `eval_signingFinish_found` | Tagged signing continuation, its factorization, and its value from the winning heap and salt answer. |
| `eval_signingPreamble`, `eval_signingPreamble_search` | Scalar evaluation of the common preamble, first by build result and then by opaque search result; exhaustion returns none before the salt. |

## Consequences for dependent modules

These are source-level predictions, not compiler diagnostics. The first table identifies interfaces or numerical conclusions that no longer describe the port. Paths below are relative to the candidate directory except for the two explicitly marked submission files. These files are unchanged in the definitions port.

| File | Expected failure / reason |
|---|---|
| SchemeCorrect.lean | Unconditional ordinary build/key theorems no longer hold; prove the frozen paths, opposite-half message target, compact opening and late recovery conditional on a winner, retaining ordinary tree facts as the baseline. |
| SchemeCounts.lean | Fixed-cost build/keygen and the old early top check must become 392638 + 2·nonzero trials + final-root charge, eight top joins plus a possible last join, and a 2316 verifier bound. |
| BudgetWitnesses.lean | Its independent certificates for S, verifier count, SMALL product, N/accepted range, SR2 numerator and retry rows describe the old row (including U₀=20130). |
| BudgetsInfra.lean | The keygen case of the ideal program adds a redundant `some`; old numerical bridges refer to the old witness row. |
| BudgetsQueries.lean | The heap query predicate must traverse both joins per nonzero candidate, stopped recursion and the conditional final query. |
| BudgetsSign.lean | Continuations expect Wide successes and a fixed successful heap; price the stopped preamble and use the new layer-2/retry witnesses. |
| BudgetsCapCore.lean | The honest verification bridge assumes an unconditional key and unconditionally reached signing loop. |
| BudgetsCompleteness.lean | A failed signature need not be a message-loop failure; structural exhaustion happens before salt and must be accounted for separately. |
| Budgets.lean | Fixed keygen cost and the old size, cycle, sign/verify and budget witnesses do not discharge the new contract. |
| CapReduce.lean | The memo/plain reduction must transport both branches of the stopped preamble and the same frozen heap on success. |
| SecHonest.lean | The canonical paths, half-pair, key and message carry used to be ordinary, and honest signing returned Wide bytes. |
| SecTransfer.lean | The fixed-cost keygen simulation and total-key/signature interface must preserve misses, exhaustion and compact results. |
| SecExtract.lean | Extraction starts from a Wide decoder/early top node; recover q after eight joins and use compact re-encoding to identify the wire. |
| SecDetachedA.lean | Enumerated signing responses use Option Sig where the adversary receives Option CompactSig. |
| SecDetachedB.lean | Planted signer responses still construct a Wide encoding. |
| SecDetachedC.lean | The experiment wraps a total keygen and invokes verification/disclosure for the old interface. |
| SecSignSecrets.lean | The replay signer exposes Wide bytes and its honest-key lemma supplies an unconditional key. |
| SecProjO2Factor.lean | Factored signing responses need the compact type and must refer to the selected path. |
| SecProjO2Couple.lean | Lazy signing answers have the old Wide type in the coupling. |
| SecProjHTape.lean | The tape signer builds Wide bytes and needs the target from the frozen opposite half. |
| SecProjHLock.lean | Projected adversary signing answers have the old Option Sig type. |
| SecFinish.lean | The final certificate's 565000 cycle ceiling and security/failure premises are for the live scheme. |
| Machine/Images.lean | The proved literal signature size is 2825; the old images do not implement the new contract. |
| Machine/L3HeapProof.lean | Build returns an unconditional ordinary heap/root pair; the postcondition now needs the stopped scan, three overrides and either outcome. |
| Machine/KeygenProof.lean | Successful exit, fixed counts and unconditional output no longer simulate the optional key and actual query trace. |
| Machine/SgIdealInv.lean | Its unconditional heap projection, parsed signer and final encoding miss the structural failure and compact output. |
| Machine/HtSignProof.lean | The success factorization produces encodeSig; the signing boundary now uses encodeCompactOpening. |
| Machine/SgPackSigCommon.lean | S_BYTES no longer bounds a Wide read and Encodable uses the old packing table; use port/staged invariants. |
| Machine/PackSigProof.lean | The old final byte/buffer equality is for Wide output and omits quotient division and compaction. |
| Machine/SignProof.lean | Entry must handle the tagged build before salt and write exactly 2824 compact bytes. |
| Machine/VfCommonHelpers.lean | Initial verifier memory identifies external input with Wide Sig instead of CompactSig. |
| Machine/VfDivmodLimbsProof.lean | Its raw S_BYTES slice is identified with a Wide signature; distinguish external suffix from the expanded work buffer. |
| Machine/VfUnpackSigSmall.lean | The old SMALL decoding uses the historical table and assumes the Wide suffix boundary. |
| Machine/VfUnpackSigR2.lean | Region-2 byte bounds are relative to the old Wide input, not the compact input. |
| Machine/VfUnpackSigR0c.lean | Region-0 chain/high-digit reconstruction uses the old input and old SMALL decoder. |
| Machine/VfUnpackSigR0m1.lean | Region-0 Merkle/step1 reconstruction similarly assumes the Wide input and decoded digits. |
| Machine/VfUnpackSigProof.lean | Compose expansion with the port table, return q′, and reject precisely the new SMALL overflow. |
| Machine/VfHtVerifyLayer.lean | The layer argument is the saved message residue; the last layer can reject during late reconstruction. |
| Machine/VfHtVerifyProof.lean | Its orchestration carries an already reconstructed node instead of r through the four calls. |
| Machine/VfStartStages.lean | The start stages decode Wide and reject top carry early, so their branch order and cost no longer match. |
| Machine/VerifyProof.lean | Entry width, rejection point, final root and cycle ceiling describe the old verifier. |
| Machine/Refines.lean | Drop the extra keygen some-map; retarget output/call/cost refinement to stopped build, compact I/O and 564800 cycles. |
| submission/Solution.lean | Exported size/cycle statements and byte images refer to the 2825-byte submission. |

Other follow-on work: these files may elaborate in isolation against historical data or generic interfaces. Their statements/uses need checking when the preceding consumers and machine images are ported.

| File | Dependency or reason to revisit |
|---|---|
| PRTail.lean | Reuse the unchanged rejection exponents with the new accepted range and distinguish structural failure from the WOTS tail. |
| SecCircuit.lean | A canonical site needs enough information to replay candidate queries through the first hit. |
| SecFrame.lean | Relate the same structural query input to its original answer, including misses. |
| SecDisclosed.lean | The selected labels enter the path; misses were queried but need not be authenticated. |
| SecPatch.lean | Repeated candidate inputs and misses need consistent raw-answer replay. |
| SecOverlay.lean | The selected/frozen secrets must agree with the stopped structural transcript. |
| SecOverlayLaw.lean | Transport the overlay law over that stopped transcript. |
| SecProjO2Site.lean | Per-site mass estimates must account for selection on a residue modulo 161. |
| SecProjO2Main.lean | The adversary run needs the updated responses and the conditional site bounds. |
| SecProjHGen.lean | The message-target family now uses residues of selected opposite halves. |
| SecProjHClose.lean | The closing equality must use compact replies and the selected transcript. |
| SecProjHBound.lean | Apply caps under the correct structural-success event and bound exhaustion separately. |
| Machine/ImagesData.lean | Keygen/verify bytes need the scan/exhaustion exit, new WOTS tables, compact decode and late restore. |
| Machine/ImagesSign.lean | Signer image needs the frozen-build exit, new grinder row and compact quotient packing. |
| Machine/LayoutKeygen.lean | Extracted routine offsets refer to the ordinary build/final hash in the old image. |
| Machine/LayoutSign.lean | Regenerate the layout for stopped key setup, changed constants and the compact packer. |
| Machine/LayoutVerify.lean | Regenerate the layout for compact input, late restore and updated unranking. |
| Machine/Rodata.lean | HT_META[2], reciprocal, counter/carry and SMALL data have different port values. |
| Machine/MemPreds.lean | Connect heap memory with the three winning labels and distinguish external and work-buffer widths. |
| Machine/SgHtSignGrind.lean | Check the layer-2 grinder against the new cap, carry, reciprocal and rank metadata. |
| Machine/SgHtSignLayer.lean | The composed layer simulation depends on the retuned grind and the selected top paths. |
| Machine/SgTrialCommon.lean | Trial invariants refer to the signer simulation and cap/packing data used by the old image. |
| Machine/SgAttemptStep.lean | Retarget the accepted attempt's result to compact output on the winning heap. |
| Machine/SgTrialLoop.lean | Retarget the machine attempt loop and result correspondence to the new signer. |
| Machine/SgWotsSplitBsearch.lean | Concrete layer-2 split evaluation uses sum 471. |
| Machine/SgWotsUnrankSplit.lean | The machine's layer-2 unrank split uses 471; update the specialized row. |
| Machine/SgWotsUnrankProof.lean | The top-level specialized unrank must use V=470 and the new rank domain. |
| Machine/VfUnrankWotsSb.lean | The verifier split/bounds specialize layer 2 with the old sum. |
| Machine/VfUnrankWotsProof.lean | Its unrank setup and final correspondence use the old layer-2 sum. |
| Machine/SgWotsDpProof.lean | Recheck concrete row and cost bounds with the new caller; a generic upper bound of 471 can still be used. |
| Machine/VfWotsDpProof.lean | Recheck row setup/cost for the verifier's new sum; rounded storage bounds need not decrease. |
| Machine/SgPackSigFields.lean | Existing Wide geometry can be used for staging, with a staged port record rather than the old full opening. |
| Machine/SgPackSigR0.lean | The port staging proof needs the digits from the port table even where raw bit positions are unchanged. |
| Machine/SgPackSigHorner.lean | The Horner suffix must pack the new counter/high radices, including 111 and 249. |
| Machine/VfUnpackSigLoops.lean | Feed the unpack loops expanded port bytes and the port table, not the external CompactSig as a Wide buffer. |
| Machine/VfHtVerifyHelpers.lean | The top authentication list can no longer include a final sibling before x has been computed. |
| Machine/VfHtVerifyClimbLoop.lean | The top iteration must stop at its half-root without reading the missing sibling. |
| Machine/VfHtVerifyClimb.lean | Split the old climb at eight joins, then restore/check y and issue the ordered ninth hash on success. |
| submission/claim.json | The accepted claim describes the old images. The new claim requires their actual A, a certificate and S/C of 2824/564800. |

The ordinary leaf/level build, BGS, lower subtree logic, and Merkle frame constructors themselves are reusable. An import failure alone is not evidence that each transitive importer needs a source change.

## Validation and remaining build check

- Independent Python codec model: checked 256 deterministic valid wires, comparing direct 12-byte packing with the staged port layout; checked canonical re-encoding, legacy Wide round trips, maximal high digits/counters, SMALL=P−1/P/P+1 and the all-ones suffix, short/long input, and carry/digit bounds. With prefix byte i = (37i+11) mod 256 and little-endian SMALL=P−1, the 2824-byte wire has SHA-256 `5cb5f3713e157e644004e41096c92bfdefa75662d301fd1253c4c7d70cd300cd`.
- Checked restoration for all 161×161 residue pairs, including x < r, the q′ 96-bit boundary, and y=M−1, M and M+1. Only the first of those three y values is accepted.
- Independent SHA-256 replay with the live frame bytes and zero secret: first matching tweak **10**, public key **a1e6d982b8b63fd228185be2b9b1d400**, **392659** keygen blocks. Every one of the 416 selectable leaves reconstructs that key from its frozen path and compact opening. The same frame code reproduced the published pilot tweak 416 and key, using that pilot's gate/radices.
- Scripted oracle outcomes exercised the free t=0 hit, first nonzero hit, last hit at 32767 and full exhaustion (no root on exhaustion). The tests model the arithmetic, paths, byte layout and stopping rule; they are not end-to-end machine runs or Lean proof checks.
- Static checks matched the edited source's parameter values, region sizes, radix head and product to the JSON; checked the declaration ledger against the original files, and found no proof placeholders or conflict markers in the five modules.
- No Lean executable, Lake executable or pinned dependency build is installed here. The target `lake build ShrincsGolfCandidate.M167_2832.SchemeTopSearch` imports Scheme, Codec, WotsCode and Params. These checks establish neither a downstream build nor a certificate.
