Working notes from the build of the 2,831-byte pilot definitions; kept for their technical detail.

# Definitions for the 2,831-byte pilot

The edited Lean files are in the 2,832-byte entry's `submission/ShrincsGolfCandidate/M167_2832/`. The declarations in `Params.lean` and `Codec.lean` live in `ShrincsGolfCandidate.M167_2832`; the scheme declarations live in its `Scheme` namespace. Below, `OC α` means `OracleComp HashSpec α`. No accepted file outside these three was edited.

**Wire convention:** `Sig`, `encodeSig`, and `decodeSig` still mean the accepted **Wide** format. The external signature is `CompactSig = Bytes S_BYTES`. In particular, a proof relating `readBuffer ... WIDE_BYTES` to `encodeSig` is about the Wide work buffer; at the entry/exit boundary use `S_BYTES` and the compact codec. `ParsedSig` has the same fields for both formats. The signer knows the full top quotient; the compact decoder returns it with its low byte cleared.

## Changed accepted declarations and types

Arguments omitted from a type below are unchanged. The **type change** column compares the elaborated meanings across the two versions, including changed reducible constants.

| File | Accepted name | Old → new statement or meaning | Type change |
|---|---|---|---|
| Params | `S_BYTES` | 2,832 → 2,831 external bytes. | No: `Nat`. |
| Params | `m167Sizes` | Its unchanged body `⟨S_BYTES⟩` now declares 2,831 bytes. | No: `Sizes`; the indexed input/output types derived from its value change. |
| Params | `wire_bytes_sum` | The four original region sizes sum to `S_BYTES` → `WIDE_BYTES`. Still the same numerical equality to 2,832. | Source RHS changed; definitionally identical across versions. |
| Params | `verify_comps_le_limit` | Same statement text; RHS changes from `4121 * 2832` to `4121 * 2831`. | **Yes** (proposition). |
| Params | `KEYGEN_COMPS`, `keygen_comps_le_budget` | Still 392,639 and its numerical budget inequality. This is the zero-tweak successful cost, formerly the cost of every keygen. | No; the former universal cost theorem is in SchemeCounts. |
| Params | `VERIFY_COMPS` | Still 2,322, the full-path verifier maximum; shorter paths can reject. | No. |
| Codec | `Sig` | `Bytes S_BYTES` → `Bytes WIDE_BYTES`. Still 22,656 bits; no longer the external signature. | No change to the represented type. |
| Codec | `bit_offsets_total` | `BIT_OFF_SMALL + SMALL_BITS = 8 * S_BYTES` → same sum equals `8 * WIDE_BYTES`. | Source RHS changed; same numerical proposition. |
| Codec | `encodeSig` | Builds exactly the same bits, now sized with `WIDE_BYTES`. | No: `ParsedSig → Sig`. |
| Codec | `decodeSig_encodeSig` | Same Wide identity on `Encodable` records; its index-bound proofs now unfold `WIDE_BYTES`. | No. |
| Scheme | `buildL3HeapM` | Ordinary heap and optional raw root → search once, fail or return the frozen heap and the requested result. | **Yes:** `OC (L3Heap × Option (BitVec 256))` → `OC (PadResult (L3Heap × L3RootOutput computeRoot))`. |
| Scheme | `keygenIdeal` | Always returned a key using an optional-root default → returns `none` on exhaustion, otherwise `some (pkRootOf raw)` from the frozen halves. | **Yes:** `OC PublicKey` → `OC (Option PublicKey)`. |
| Scheme | `signAttemptM` | Same BGS and four WOTS attempts, using the supplied frozen heap. Success now compacts the full record; rejection is still the failed layer. | **Yes:** `OC (Sum Nat Sig)` → `OC (Sum Nat CompactSig)`. |
| Scheme | `signTryLoopMemo` | Same target function, exclusions, counters and cap, with the frozen opposite half as its input and a compact success. | **Yes:** final `OC (Option Sig)` → `OC (Option CompactSig)`. |
| Scheme | `signTryLoopPlain` | Same plain retry logic; frozen target and compact success. | **Yes:** final `OC (Option Sig)` → `OC (Option CompactSig)`. |
| Scheme | `signIdealWithFuel` | Ordinary upfront build and unconditional salt PRF → run memo loop only after a successful frozen build. | **Yes:** `OC (Option Sig)` → `OC (Option CompactSig)`. |
| Scheme | `signIdealPlainWithFuel` | Same change to the plain analysis signer; identical stopped build for the same secret and oracle. | **Yes:** `OC (Option Sig)` → `OC (Option CompactSig)`. |
| Scheme | `signIdeal` | Full-fuel memo entry now returns the pilot signature or failure. | **Yes:** `OC (Option Sig)` → `OC (Option CompactSig)`. |
| Scheme | `signIdealPlain` | Full-fuel plain entry now returns the pilot signature or failure. | **Yes:** `OC (Option Sig)` → `OC (Option CompactSig)`. |
| Scheme | `verifyHtLayerM` | Precomputed opposite top node → saved message residue. At layer 3 climb eight joins, recover/bounds-check the opposite half, order by `lf / 256`, issue the original raw root query. | **Yes:** third argument `authTop : Node` → `topCarry : Nat`; result unchanged. |
| Scheme | `verifyIdeal` | Decode Wide and reconstruct before BGS → decode compact, carry the residue through BGS/layers 0–2 and reconstruct only in layer 3. | **Yes:** signature argument `Sig` → `CompactSig`; still returns `OC Bool`. |

The Wide decoder, its image/re-encoding lemmas, and all lower-layer and BGS definitions retain their accepted meanings. No second version of the signer, verifier, or keygen was left under the old names. `L3Heap.{level,topLeft,topRight,topSib,auth0,authMid}` and `signHtLayerM` need no interface or source change: they now receive the already patched levels. For live leaves 0–255 the opposite top half is the winning right half; leaves 256–383 see its changed parent as a height-7 sibling, and leaves 384–415 see the tweaked interval at height 6. No search runs in a retry or in a lower tree.

## Added declarations

Every row in the following tables is new (no accepted precursor under that name). Private proof helpers are included.

| File | Name | Statement or meaning |
|---|---|---|
| Params | `WIDE_BYTES` | 2,832, the fixed internal codec width. |
| Params | `TOP_TRIALS` | 32,768 total candidates, counting zero. |
| Params | `compact_wire_bytes_sum` | Region 0 + (Region 1 − one byte) + Region 2 + SMALL174 = `S_BYTES`. |
| Params | `verify_comps_allowance` | The contract's integer compression allowance at the pilot width is exactly `VERIFY_COMPS` (2,322). |
| Params | `verify_cycle_ceiling` | `S_BYTES * VERIFICATION_CYCLES_PER_BYTE = 566200`; arithmetic limit only. |
| Codec | `CompactSig` | `Bytes S_BYTES`, the 22,648-bit external type. |
| Codec | `compactWide` | Drop Wide bits [20520,20528), retaining the order of all other bits. |
| Codec | `expandCompact` | Insert eight zero bits at the same offset. |
| Codec | `compactWide_getLsbD` | Compact bit k comes from Wide k before bit 20520, else from Wide k+8. |
| Codec | `expandCompact_getLsbD` | Expanded bits come from k, false, or k−8 in the three respective intervals. |
| Codec | `compactWide_expandCompact` | Deleting the inserted byte is the identity on every compact bit string. |
| Codec | `expandCompact_compactWide_getLsbD` | Expand after deleting a Wide byte clears just those eight bits. |
| Codec | `encodeCompactSig` | Encode the full record with `encodeSig`, then delete the byte. |
| Codec | `decodeCompactSig` | Expand with zero, then use the actual Wide decoder and its SMALL174 check. |
| Codec | `decodeCompactBytes` | Decoder for `Bytes n` with arbitrary n; check length before decoding. |
| Codec | `encodeCompactSig_length` | The organizer's byte list for any compact encoding has length 2,831. |
| Codec | `decodeCompactBytes_exact_length` | At `S_BYTES`, the length-checked interface equals `decodeCompactSig`. |
| Codec | `decodeCompactBytes_wrong_length` | At every other length it returns `none`. |
| Codec | `clearTopQuotient` | Replace q by `(q / 256) * 256`. |
| Codec | `ParsedSig.clearTopByte` | Clear that byte of `authTopRem`; preserve every other field. |
| Codec | `CompactEncodable` | `Encodable p ∧ p.authTopRem % 256 = 0`: the precise range of compact decoding. |
| Codec | `clearTopQuotient_div104` (private) | Clearing the low byte preserves the quotient's SMALL high digit above bit 103. |
| Codec | `clearTopQuotient_testBit` (private) | A cleared quotient has zero bits below bit 8 and the original bits above. |
| Codec | `smallDigitsOf_clearTopByte` (private) | The entire SMALL digit list survives clearing the quotient byte. |
| Codec | `encodable_clearTopByte` | Clearing preserves Wide encodability. |
| Codec | `expandCompact_encodeCompactSig` | Expanding a compact encoding equals Wide-encoding the record with the byte cleared. |
| Codec | `decodeCompactSig_encodeCompactSig` | Compact round trip of every Wide-encodable p yields exactly `some p.clearTopByte`. |
| Codec | `decodeCompactSig_encodeCompactSig_of_compactEncodable` | On the canonical compact records this round trip is `some p`. |
| Codec | `encodeCompactSig_decodeCompactSig` | Re-encoding any successful compact decode reproduces the identical input wire. |
| Codec | `decodeCompactSig_encodable` | Every successfully decoded record is compact-encodable. |
| Codec | `decodeCompactSig_eq_some_iff` | Decoding raw to p iff p is compact-encodable and its compact encoding is raw. |
| Codec | `expandCompact_small` (private) | SMALL174 at compact byte 2657 equals SMALL174 at expanded byte 2658. |
| Codec | `decodeSig_eq_none_iff` (private) | Wide decoding rejects iff the SMALL174 slice is at least `smallRadList.prod`. The proof splits on the checked digits of an arbitrary Wide input, as in `Codec.lean:1010–1014`. |
| Codec | `decodeCompactSig_eq_none_iff` | At the required length, rejection iff the unsigned SMALL174 value is ≥ `smallRadList.prod`. |
| Codec | `authTopRestore` | Recover the low quotient byte as `99*(x + 255*r) mod 256` (i.e. `99*(x−r) mod 256`), add to q₀, then use the Wide reconstruction's Nat radix check. |
| Codec | `topLowByte_strip` (private) | Congruent halves give the missing byte of `y / 83531` from x and `y % 83531`. |
| Codec | `authTopRestore_strip` | Clearing an in-range opposite half's quotient and restoring with the agreeing half returns that opposite half exactly. |
| Codec | `authTopRestore_eq_none_iff` | Late restoration rejects iff the unreduced integer is ≥ `MERKLE_RADIX`, including equality. |
| Scheme | `PadResult` (`.exhausted`, `.found value`) | Explicit terminal structural-search result, separate from ordinary signing rejection. |
| Scheme | `L3Spine` (`.mk`, fields `tweak`, `interval`, `parent`, `right`) | First winning t and the labels at (height,index) = (6,7), (7,3), (8,1). |
| Scheme | `L3Spine.lookup` | Override only those three coordinates, returning the supplied ordinary label everywhere else. |
| Scheme | `L3Heap.freeze` | Install that lookup in the stored levels. All path and top-half readers share it. |
| Scheme | `searchL3NonzeroM` | Fuel-bounded first-hit scan. Each t uses ordinary D XOR t and the two fixed left siblings; both queries run and are charged on every nonzero trial, including a miss. |
| Scheme | `searchL3SpineM` | Test ordinary Y and L mod 256 with no new queries; on a miss start at t=1 with 32,767 trials. |
| Scheme | `L3RootOutput` | Successful build payload is `Unit` for false, `BitVec 256` for true. A missing requested root is unrepresentable. |
| Scheme | `l3RootM` | Return unit without hashing, or query `wireH 3 0 0 8` on the ordered frozen pair. |
| Scheme | `withSigningHeap` | Shared signing preamble: `.exhausted` stops before the salt; `.found none` is loop failure; `.found (some sig)` is success. |
| Scheme | `signingOutput` | Map the detailed signing result to the organizer's optional signature at the boundary. |

## Consequences for dependent modules

These are source-level predictions, not compiler diagnostics. Most imports will stop at an earlier failure until that dependency is ported. Each line names the reason for a direct conflict or a now-invalid proof; `Machine/` is relative to the same candidate directory.

| File | Reason |
|---|---|
| SchemeCorrect.lean | `eval_buildL3HeapM_spec` and `eval_keygenIdeal` assume unconditional ordinary roots. Keep `htTreeNode` as baseline; use the winner for `canonL3Heap`, `htRoot3Raw`, and the layer-3 half-pair from `htCanonCur`; prove frozen-path evaluation, quotient restoration, and honest acceptance on success. |
| SchemeCounts.lean | Replace fixed build/keygen totals with 392,638 + 2·(nonzero trials actually tried) + (one iff a root hash ran); replace early top rejection and 9-step climb with 8 steps and at most one last join. |
| BudgetsInfra.lean | `idealProgram .keygen` currently wraps an already optional result in `some`. |
| BudgetsQueries.lean | `OnlyQueries` for the heap must traverse both joins of the stopped scan and both terminal branches. |
| BudgetsSign.lean | Its continuations accept `Sum Nat Sig`, and its preamble prices/destructures an always-successful fixed-cost heap. |
| BudgetsCapCore.lean | The honest bridge supplies a total public key and unconditional keygen success to verification. |
| BudgetsCompleteness.lean | Can no longer infer a message-loop failure from every failed signature; account for structural exhaustion once for the key. |
| Budgets.lean | Fixed keygen cost, unconditional reached signing, Wide verify input, and the old byte-count witness no longer prove the contract. |
| CapReduce.lean | Memo/plain disagreement must be transported through the common stopped preamble, using a frozen heap on success. |
| SecHonest.lean | The canonical top witnesses, key, message target, and returned signature are stated with ordinary labels, total keygen, and Wide encoding. |
| SecTransfer.lean | The call-floor/refinement proofs use the fixed keygen count, total key and old signing/verification interfaces; retain costs of misses and failures. |
| SecExtract.lean | Backward extraction takes a Wide signature and a pre-reconstructed top node; it now needs the compact projection and the recovered quotient after the eight joins. |
| SecDetachedA.lean | Its enumeration of signing responses in the adversary domain uses `Option Sig` (Wide). |
| SecDetachedB.lean | Planted signer responses use `Option Sig` and `encodeSig` for external bytes. |
| SecDetachedC.lean | Its experiment still identifies keygen with `some <$> keygenIdeal` and relies on the accepted verifier/disclosure law. |
| SecSignSecrets.lean | The replay signer returns a Wide encoding and its honest-key bridge returns an unconditional pk. |
| SecProjO2Factor.lean | Factored signing responses have Wide type and must come from the frozen, stopped transcript. |
| SecProjO2Couple.lean | The lazy signing simulation couples Wide responses to a signing oracle that now returns compact bytes. |
| SecProjHTape.lean | The tape signer builds Wide bytes; its target/replay must agree with the selected halves. |
| SecProjHLock.lean | The projected adversary's signer answer has type `Option Sig` instead of `Option CompactSig`. |
| SecFinish.lean | The certificate still accepts `C ≤ 566400`; it also needs the security/failure bounds for a possibly exhausted search. |
| Machine/Images.lean | `signature_bytes = 2832` was `rfl`; the size is now 2,831 and the literal images still implement the accepted scheme. |
| Machine/L3HeapProof.lean | Its build postcondition describes an unconditional heap/root pair, with neither search queries, frozen labels, nor exhaustion. |
| Machine/KeygenProof.lean | The old successful exit, output, fixed count, and call simulation no longer match the tagged build and optional key. |
| Machine/SgIdealInv.lean | The heap invariant takes `res.1`; the parsed signer twin and encoding map assume an unconditional ordinary heap and Wide success. |
| Machine/HtSignProof.lean | The four-layer factoring lemma equates `signAttemptM` success with `encodeSig`, now the wrong wire type. |
| Machine/SgPackSigCommon.lean | Width guards used to simplify Wide bit access use `S_BYTES`; use `WIDE_BYTES` inside the packer. |
| Machine/PackSigProof.lean | The final SMALL byte needs the Wide width; the old final buffer equality only describes the pre-compaction buffer. |
| Machine/SignProof.lean | Entry simulation must stop before salt on exhaustion; the accepted output proof reads 2,832 unspliced bytes. |
| Machine/VfCommonHelpers.lean | Initial external verify memory uses a `Sig` where `Input ... .verify` now takes compact bytes. |
| Machine/VfDivmodLimbsProof.lean | The sub-buffer helper equates an `S_BYTES` read to a Wide `Sig` and reads the old suffix offsets. |
| Machine/VfUnpackSigSmall.lean | Its SMALL extraction hypotheses use `S_BYTES` for the expanded Wide buffer. |
| Machine/VfUnpackSigLoops.lean | Its invariant preserves a Wide `Sig` using an external-width memory read. |
| Machine/VfUnpackSigR2.lean | Its carry, randomizer, and mid-bit proofs read Wide offsets from an `S_BYTES` buffer. |
| Machine/VfUnpackSigR0c.lean | Its chain reconstruction relates a Wide raw to the now-shorter memory read. |
| Machine/VfUnpackSigR0m1.lean | Its Merkle/step1 reconstruction has the same Wide/raw memory-type mismatch. |
| Machine/VfUnpackSigProof.lean | Must expand compact input before applying the Wide shards and their `decodeSig` result. |
| Machine/VfHtVerifyLayer.lean | Its layer theorem supplies an already reconstructed node; the new third argument is a residue and the top layer can reject late. |
| Machine/VfHtVerifyProof.lean | Its four calls and associated state pass an early node instead of the saved message residue. |
| Machine/VfStartStages.lean | Start-stage bridges use Wide decode and early top reconstruction, so the accepted cases and query bound no longer line up. |
| Machine/VerifyProof.lean | The entry input, rejection order, final join, and cycle ceiling describe the old verifier. |
| Machine/Refines.lean | Remove the extra keygen `some` map in output/call/cost refinement; use stopped costs, compact sign/verify outputs and the 566,200 cycle ceiling. |
| submission/Solution.lean | The exported signature-size and cycle statements still say 2,832 and 566,400; final algorithm bytes must match the eventual images. |

Other follow-on obligations from SPEC are not all immediate type errors. In particular, constants and proofs describing only the old image or an unconstrained planted model can still elaborate while being inapplicable:

| File | Reason for follow-on work |
|---|---|
| BudgetWitnesses.lean | Its independent `S_BYTES_CERT = 2832` and fixed keygen witness remain true about the baseline, not sufficient for the pilot. |
| SecCircuit.lean | A canonical site row alone does not record D, the tweak, and all queried inputs through the first hit. |
| SecFrame.lean | Framing/overlay agreements must relate searched inputs to their raw answers even for misses. |
| SecDisclosed.lean | Distinguish the selected path labels and half-pair from searched-but-unauthenticated misses. |
| SecPatch.lean | A queried miss or repeated candidate input must replay its original raw answer. |
| SecOverlay.lean | The frozen secrets and overlay must include the stopped structural query table. |
| SecOverlayLaw.lean | Integrate over those stopped transcripts to obtain the new overlay law. |
| SecProjO2Site.lean | The hidden/disclosed per-query mass argument has to account for selection on the shared byte. |
| SecProjO2Main.lean | Lift the new site rates and compact signing responses through the adversary execution. |
| SecProjHGen.lean | Define the message-target family from frozen opposite halves on successful builds. |
| SecProjHClose.lean | Close the projection with the new transcript and compact signing answers. |
| SecProjHBound.lean | Transfer the family/cap bounds conditional on structural success and account for exhaustion. |
| PRTail.lean | Pilot WOTS constants stay fixed; the tail argument used by the final budget/security bounds must apply after conditioning on the top search. |
| Machine/ImagesData.lean | The actual keygen/verify instruction images eventually have to include search, expansion, and late restoration. |
| Machine/ImagesSign.lean | The actual signing image must include the frozen-build exit and one-byte compaction. |
| Machine/LayoutKeygen.lean | Its extracted routine layout describes the old ordinary build and final hash. |
| Machine/LayoutSign.lean | Its extracted routines do not implement the new top preamble and compact pack boundary. |
| Machine/LayoutVerify.lean | Its extracted routines assume Wide input and the old early top reconstruction. |
| Machine/MemPreds.lean | Connect the heap memory predicate to stored winning labels and distinguish external and work-buffer widths. |
| Machine/VfHtVerifyHelpers.lean | Its top auth list includes an already available final sibling. |
| Machine/VfHtVerifyClimbLoop.lean | Its iteration/preconditions assume that sibling is in memory before climbing. |
| Machine/VfHtVerifyClimb.lean | Its top finish must stop at the half, restore/check y, then compose the last raw hash. |
| submission/claim.json | Intentionally still declares the accepted S/C/A; update only with the new images and certificate. |

There is no new rank table or lower search in the pilot. Ordinary leaf/level construction, BGS, WOTS, the lower subtrees and the frame constructors can continue to use the accepted routines. A blocked import by itself does not imply a source change in every importing file.

## Checks and limits

- Independent Python arithmetic and frame replay (not Lean execution): zero-secret SHA-256 keygen first hit **416**, pk **5f23898342d62d291e24b12435a9d48e**, 390,911 calls / 393,471 blocks. With a constant-zero oracle: first hit **0**, valid zero pk, 390,079 calls / 392,639 blocks.
- Compared every sibling, computed half, restored opposite half and final root for **all 416 live leaves** on each oracle with an independent recursive tree that substitutes only the interval output. Scripted checks included first nonzero hit, last hit at 32,767, exhaustion and repeated upper-join inputs.
- The SPEC patterned Wide prefix with SMALL174 = P−1 gives compact SHA-256 **779d89ea9a9f36edffd00363bb9aa8a14792dcbcf5a315239458d36dbc98a3b6**. Checked bit-by-bit deletion, equal re-encoding, SMALL=P, short/long inputs, all 256×256 quotient-byte/carry-byte combinations, and the M−1/M boundary.
- The repository's source-policy check passed. It checks the still-accepted claim's syntax/layout, not elaboration or certification. This checkout has no `lean`, `lake`, or pinned dependency build. The build target `ShrincsGolfCandidate.M167_2832.Scheme` imports Params and Codec; the downstream modules depend on it.

The second pass preserves the public statements. In `errors-1.txt`, line 1128 needed the low-bit rewrite before `2 ^ 8` normalized to 256; line 1134 needed congruence on digit 4, leaving the mapped tails intact. Lines 1215 and 1216 simplified the checked decoder on `expandCompact raw`, a `bitVecOfFn` of width 22,656. Both branches are now covered by the private Wide rejection lemma and the existing SMALL slice equality; neither the expanded vector nor the radix product needs to reduce. The two sequence-focus warnings were removed. Inspection of Scheme found no corresponding proof on a concrete signature or search: its four pilot verifier index proofs are closed inequalities against 4. Elaboration of the revised files remains unchecked here.
