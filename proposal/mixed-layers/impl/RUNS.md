# The 5,131-byte MIXED signature: implementation run (round 2, after review)

All 20 study-sized MIXED signatures were **5,131 bytes**. Each took **1,571 SHA-256 compressions** to verify, the count for a message plus context of at most 53 bytes (1,572 from 54 to 117 bytes, as for the draft, whose count also grows with the message). Generating the stateless tree took **267,263**. Deriving the full reference-format public key took **267,797**: the tree, plus 521 for the stateful companion and 13 for the new suite seed derivation. Signing averaged **1,631,393.05** against the model's 1,632,584.86, which is 0.64 expected standard errors low. All **23** unittest tests passed, with 0 failures, errors or skips, in 31.318 s (30.691 s in this repository's layout, [transcript](test-run.txt)). In the mutation check the unchanged copy passed and **all 10 mutants made the suite fail** ([mutants.py](mutants.py), [run](mutants-run.txt)).

## Changes after review

The reviewer's scripts and outputs are not in this repository; [README.md](README.md#review) summarizes the review. Where this section names a review file, it is kept as plain text.

| # | Finding | Status | What changed | Evidence |
|---|---|---|---|---|
| 1 | High: no test makes the fixed-sum check decisive | **Fixed in the tests**; the verifier is unchanged | (a) `ToySumForgery`: the review's attack, made deterministic. One victim signature on a 2-layer toy suite (top layer: 16 radix-256 chains, sum 1,400). The forger grinds a counter whose digits dominate the exposed ones and advances the opened chains, signing a fresh message. (b) Negative vectors [mixed-00-sum-L0.sig](vectors/mixed-00-sum-L0.sig) (radix 32) and [mixed-00-sum-L4.sig](vectors/mixed-00-sum-L4.sig) (radix 16). The signer re-opens one layer at the first counter whose digit sum exceeds the target. Each chain tip, the layer root and every other field stay unchanged. (c) [mutants.py](mutants.py) | The toy forgery reaches the victim's root when only the sum check is skipped; `verify` rejects it. On both vectors `verify` rejects; the replay without the sum check accepts. The `sum` mutant now fails 2 tests (the toy forgery and the negative vectors); in round 1 it passed all 15 (review file `mut-sum.txt`) |
| 2 | Medium: DRAFT and MIXED keys from one seed share one-time and few-time keys | **Fixed** | `derive_seeds`: MIXED expands the caller's 48 bytes with HKDF-SHA256. Salt is empty, the info string is `SHRINCS stateless mixed-5131 v1`, and L = 48. The output is split as sk_seed ‖ sk_prf ‖ pk_seed, so the companion's inputs are derived too. DRAFT keeps the draft's split unchanged | `test_suites_share_nothing_under_one_seed`. One seed gives keys that share no secret value and no pk_seed, sl_root or sf_root. No chain value opened in any MIXED layer (142 values) equals any of the 16 values of the DRAFT chain at the same address. MIXED FORS records 0–4 match neither the DRAFT secret nor the DRAFT tree root. This is the review's part c, widened from equal positions to all positions. The `suite derivation` mutant (round 1's identity) fails 7 tests. DRAFT is still byte-identical to `stateless.py` (5 cases, 9 supplied vectors) and to the draft's reference code ([reference-check.txt](reference-check.txt)) |
| 3 | Low: the public-key length check is never tested | **Fixed** | `test_public_key_length_shift_is_rejected`: the exact case, key pk ‖ msg[0] with message msg[1:]. Its bound message is the same byte string. Also a negative-vector entry | `verify` gives (False, 0); the replay without the length check accepts. The `public-key length` mutant now fails 3 tests; in round 1 it passed all 15 (review file `mut-publen.txt`) |
| 4 | Test scope | **Added** | Swapped certificates (L0↔L1, L1↔L2, L0↔L2, L3↔L4). Swapped counters (L0↔L1, L0↔L3, L3↔L4, L2↔L3). Swapped FORS records (0↔1, 3↔8). In every layer, the next valid counter with the chains kept and with the chains advanced where possible. The next randomizer that also passes the filter. Also a context/message boundary shift and an all-zero signature | All rejected (23/23 tests pass). With a second valid counter, each layer needs at least one chain to move backwards, a preimage |
| 5a | Grind hash layout | **Adopted** | 8 zero bytes before the counter, as in the draft's `H_grind`: `pk_seed ‖ 0^48 ‖ ADRS[22] ‖ child[16] ‖ 0^8 ‖ counter[2]` | Every metered count is unchanged: the input after the cached block is 48 bytes, one compression (was 40, also one). The counter is now the low half of message word 11, whose high half is zero, followed by the padding word. All MIXED signatures change |
| 5b | Signing can fail | **Stated** | Module notes, `SearchExhausted` and `sign` docstrings, and here | The study's lifetime bound for reserve2 is any exhaustion at 2⁻¹³⁹·⁵⁹⁸ over 2⁴⁰ signatures (its `abort 139.598153232`) |
| 5c | 1,571 has a condition | **Stated everywhere** | Message plus context at most 53 bytes. 1,572 at 54–117 bytes, then one more per 64 bytes | `test_verify_cost_and_padding_boundary` asserts both sides of the boundary on real signatures |

**Changes to the wire format and key derivation.** Exactly two, both MIXED-only:

1. **Grind hash.** The counter hash input gains 8 zero bytes between the child root and the counter (finding 5a). Field layout, sizes, routing, filter bits, tag and message binding are unchanged. Every stored MIXED signature changed because the counters changed.
2. **Key derivation.** A MIXED key is the HKDF-SHA256 expansion of the caller's 48 bytes (finding 2). Every MIXED public key changed. The public key format is unchanged: pk_seed ‖ sl_root ‖ sf_root, with the derived pk_seed. DRAFT keys, signatures and counts are byte-for-byte what they were.

**Suite selection, stated (finding 2).** A MIXED signature carries no suite marker. Both stateless suites begin with `ff`, and the draft's indicator byte has no free value: 255 means stateless, and every lower value is a stateful leaf height. The suite must therefore be fixed **outside the signature**, by the key type or leaf version that the public key is bound under. Only the length happens to tell the formats apart today: 5,131 (MIXED), 5,777 (DRAFT stateless) and 548–4,619 (stateful). A verifier must not infer the suite from the length. The derivation makes one seed safe to use in both suites; it does not make a signature identify its suite.

## Mutation check

[mutants.py](mutants.py) copies `mixed.py`, `test_mixed.py`, `experiment.py` and `vectors/` into a temporary directory inside this folder, which is removed afterwards. It lays the copy out as `proposal/` is, with links to the read-only `mixed-layers/model.py` and `shared-certificate/` beside it, then runs the whole suite, one child process per run and one run at a time: once unchanged, then once per mutant. Each mutant changes exactly one line, the script asserts this, and every valid signature still verifies under it. The script checks that the unchanged copy passes and that every mutant fails.

Run: exit 0 in 344.904 s; rerun in this repository's layout, exit 0 in 343.33 s ([mutants-run.txt](mutants-run.txt)), with the same verdicts, failing tests and failure counts. The unchanged copy passed all 23 tests. Counts in the last column include subtests.

| Mutant (one line) | Where | Removes | Suite fails | Tests that catch it | Failures / errors |
|---|---|---|---|---|---:|
| public-key length | `verify`, line 459 | the 48-byte key check | **yes** | negative vectors (49-byte key); key-length shift; framing (short key must give exactly (False, 0)) | 4 / 0 |
| context length | `verify`, line 459 | the 255-byte context check | **yes** | framing: a 256-byte context, where `_bound` raises ValueError | 0 / 1 |
| signature length | `verify`, line 459 | the 5,131-byte length check | **yes** | framing (truncated, extended); supplied DRAFT files under MIXED; suite separation (MIXED signature under DRAFT). Each fails by the end-of-signature AssertionError | 13 / 0 |
| tag | `verify`, line 460 | first byte must be `ff` | **yes** | bit flips (tag byte); negative vectors (tag) | 4 / 0 |
| filter | `verify`, line 464 | the 11 filter bits must be zero | **yes** | ungated control; 128 R flips; negative vectors (filter) | 4 / 0 |
| sum | `verify`, line 490 | counter digits must sum to the target | **yes** | toy forgery; negative vectors (sum, L0 and L4) | 4 / 0 |
| root | `verify`, line 501 | recomputed root must equal `sl_root` | **yes** | bit flips; second valid counter | 43 / 0 |
| suite derivation | `derive_seeds`, line 373 | the HKDF expansion for MIXED (round 1's identity) | **yes** | derivation known answer; suite separation; stored vectors; keygen cost; HMAC start; negative vectors; ungated control (7 tests) | 58 / 0 |
| sum, shared helper | `_fixed_word`, line 232 | the sum test, for signer and verifier together | **yes** | 12 tests, among them the toy forgery, the grind transcript, the stored vectors and the signing costs | 59 / 1 |
| filter, shared helper | `_gate`, line 196 | the filter test, for signer and verifier together | **yes** | 6 tests, among them the filter-bit encoding, the stored vectors and the negative vectors | 45 / 0 |

One verifier line is deliberately not mutated: `assert cursor == len(sig)`. While the length check stands it cannot fire, so deleting it is an equivalent mutant that no input distinguishes. Two mutants are caught by exceptions, not by a returned verdict. Under the context-length mutant, `_bound` raises ValueError on a 256-byte context, an error. Under the signature-length mutant, the end-of-signature assertion raises AssertionError, which unittest reports as a failure. The tests require exactly `(False, 0)`, so either exception fails them. A port in another language should keep both checks explicit: a one-byte length silently wraps, and a reader without the assertion would accept trailing bytes.

## Measured figures

32-byte messages, empty contexts, 20 independent seeded keys. SD is the sample standard deviation; SE is the model's standard error for a mean of 20. Predictions come from [model.py](../model.py) at the [reserve2 row](../results.txt), independently of the metering code. A dash means the model excludes the quantity or the column does not apply.

| Quantity | Measured mean | Sample SD | Measured min–max | Model mean | Acceptance per trial | Expected SE |
|---|---:|---:|---:|---:|---:|---:|
| Signature, bytes | 5,131 | 0 | 5,131–5,131 | 5,131 | — | — |
| Verification, blocks (message + context ≤ 53 B) | 1,571 | 0 | 1,571–1,571 | 1,571 (max 1,571) | — | — |
| Keygen: stateless tree, blocks | 267,263 | 0 | 267,263–267,263 | 267,263 | — | — |
| Keygen: companion, blocks | 521 | 0 | 521–521 | Excluded | — | — |
| Keygen: seed derivation, blocks | 13 | 0 | 13–13 | Excluded | — | — |
| Keygen: full public key, blocks | 267,797 | 0 | 267,797–267,797 | Stateless only | — | — |
| Signing, blocks | 1,631,393.05 | 7,981.26 | 1,623,967–1,659,307 | 1,632,584.86 | — | 1,849.53 |
| Message filter, trials | 1,836.30 | 1,991.82 | 26–8,865 | 2,048.00 | 0.000488281250 | 457.83 |
| Layer 0, trials | 411.25 | 394.55 | 34–1,740 | 522.13 | 0.001915234087 | 116.64 |
| Layer 1, trials | 522.65 | 580.09 | 7–2,185 | 522.13 | 0.001915234087 | 116.64 |
| Layer 2, trials | 478.00 | 451.28 | 14–1,982 | 522.13 | 0.001915234087 | 116.64 |
| Layer 3, trials | 474.85 | 357.15 | 13–1,215 | 511.74 | 0.001954123863 | 114.32 |
| Layer 4, trials | 358.10 | 348.08 | 35–1,568 | 511.74 | 0.001954123863 | 114.32 |

Measured minus model, in expected SEs: signing −0.64, filter −0.46, layers 0–4: −0.95, +0.00, −0.38, −0.32, −1.34. The round-1 sample, drawn under the old grind layout and the old keys, was −0.83 SE on signing; both rounds are reported, and neither is adjusted.

**What the meter counts.** Each SHA-256 call charges `blocks(n) = (n + 72) // 64` for the actual input after any cached midstate, including SHA padding. Unprefixed hashes charge for their entire input. The public-seed block and the signing HMAC's inner and outer pad blocks are cached; the three compressions that initialize those midstates at key generation are outside the convention, as in round 1. The suite seed derivation runs once per key and is counted in full, pad blocks included: HKDF-Extract over 48 bytes, 2 + 2. T(1) over 32 bytes, 2 + 2. T(2) over 64 bytes, 3 + 2. That is 13. Keygen, each sign and each verify start a fresh meter. A failed trial is charged when its hash runs, and the verifier reports the actual work up to rejection.

**Verification.** FORS costs 9 × 15 + 3 = 138; the XMSS authentication paths cost 42. In each lower layer the 26 chains have exactly 26 × 31 − 483 = 323 steps left. Binding their tips costs 7, and checking the counter costs 1 (48 bytes after the cached block). Each upper layer has 32 × 15 − 293 = 187 steps left, 9 for tips and 1 for the counter. Tree and counter work is fixed at 138 + 42 + 3 × (323 + 7 + 1) + 2 × (187 + 9 + 1) = 1,567. Reading the 11 filter bits adds no hash. With L = len(message) + len(context), the message digest costs blocks(66 + L) + 2. A valid signature therefore costs **1,567 + blocks(66 + L) + 2**: 1,571 for L ≤ 53, which covers the study's 32-byte message and empty context, and 1,572 for 54 ≤ L ≤ 117. The [padding vector](vectors/mixed-padding.sig) is a real, valid 32-byte message with a 22-byte context: 1,572. A rejected signature costs what was computed before rejection: 0 for framing, 4 for the filter, and so on.

**Key generation.** The top tree has 512 leaves, each with 32 derivations, 32 × 15 steps and a 9-block tip hash. With 511 joins this gives 512 × (32 × 16 + 9) + 511 = 267,263. The 48-byte public key also contains a real depth-zero stateful root: one 32-chain leaf at height 255, index 0, costing 32 × 16 + 9 = 521. The seed derivation adds 13. The study's 267,263 counts the stateless tree only, and so does ours; the full 267,797 adds the other two outputs.

**Signing.** No trees are cached. FORS takes 442,362 blocks. The lower XMSS trees cost 215,039 each and the next 267,263. The top costs 267,058, because signing needs its siblings but not its selected leaf's 187-step suffix, 9-block tip or 9 joins. With the 3-block HMAC this gives 1,621,803 before searches. With F filter draws and five layer draw counts Cᵢ, **each** measured signing count equalled 1,621,803 + 4F + ΣCᵢ; the tests also check the individual FORS, XMSS, HMAC and digest meter deltas. Mean draws are 2,048 for the filter, 522.129387 for a radix-32 layer and 511.738288 for a radix-16 layer. For geometric trials, V(p) = (1 − p)/p², and the expected signing SE is sqrt((16 V(p_filter) + 3 V(p_32) + 2 V(p_16))/20) = 1,849.53. The model's signing P99 is 1,662,197; 20 cases do not establish a population P99. **Signing can fail.** A search that exhausts 2³² randomizers or 65,536 counters raises `SearchExhausted`, and no signature is produced. The study bounds any such failure over a key's 2⁴⁰ signatures by 2⁻¹³⁹·⁶. DRAFT signing has no search.

## Wire and implementation decisions

These choices specify how to reproduce this suite where the proposal is silent. Changes in this round are marked **(round 2)**.

- **Parameter row and names.** We used “Smallest, tunable +2” in [REPORT.md](../REPORT.md), labelled `reserve2` in the ledger. Bottom to top: (8, 5 bits, 402+81) three times, then (9, 4 bits, 240+53) twice; FORS height 14, count 9, filter 11. The report's 5,115-byte headline is another design, and the model's `REVIEW` has the same geometry with only 9 filter bits. The draft calls its checksummed stateless format WOTS-TW; only the fixed-sum format is called WOTS+C here.
- **Suite selection and seeds (round 2).** The public key keeps the reference layout `pk_seed ‖ sl_root ‖ sf_root`. DRAFT splits the caller's 48 bytes as `sk_seed ‖ sk_prf ‖ pk_seed`, as the draft does. MIXED first applies HKDF-SHA256 (RFC 5869): salt empty, IKM the 48 bytes, info ASCII `SHRINCS stateless mixed-5131 v1`, L = 48. It then splits the output the same way. Every other suite should take its own label (`Parameters.seed_label`). The suite is fixed outside the signature, as stated above. Chain, tip and secret-derivation addresses keep their stateless roles (0, 1, 5). Separation comes from the keys, not from the addresses. We chose a derivation over an address field because it leaves DRAFT byte-identical and every metered count unchanged.
- **Bound message and filter search.** This uses the reference payload `00 ‖ u8(len(ctx)) ‖ ctx ‖ sf_root ‖ message` and the unmodified double hash `H_msg_sl`. The search starts at the first 16 bytes of HMAC-SHA-256, keyed by the (derived) `sk_prf`, over `opt_rand ‖ payload`. Absent optional randomness defaults to `pk_seed`. The enumeration is big-endian addition of 0, 1, … modulo 2¹²⁸, with at most 2³² attempts. Only the winning R is transmitted. DRAFT takes its first digest without a filter.
- **Digest bit allocation.** The reference's separate byte rounding is used. For MIXED, the first 126 bits of bytes [0,16) give the nine FORS marks, and the low two bits are discarded. The low 34 bits of [16,21) give the tree, and byte 21 is the bottom leaf. On each ascent the next layer's height of low tree bits gives its leaf (8, 8, 9, 9). The filter is the first 11 unused bits, MSB first: byte 22 must be zero, and the high three bits of byte 23 must be zero.
- **Address and counter (round 2: layout).** The grind takes unused stateless type 7. Its hash is `pk_seed ‖ zero[48] ‖ ADRS[22] ‖ child_root[16] ‖ zero[8] ‖ counter_be[2]`, truncated to 16 bytes. The address is `layer:u8 ‖ tree:u64be ‖ 07 ‖ keypair:u32be ‖ zero[8]`, so the full address binds the actual leaf. The 8 zero bytes follow the draft's stateful `H_grind`. They put the counter alone in the low half of a message word, followed by the padding word, at 48 bytes after the cached block: one compression, as before. Digits are read MSB first, including the two trailing zero bits for radix 32. The signer takes the **first** acceptable counter in 0…65535 inclusive and aborts on exhaustion. The verifier checks the supplied counter once and requires its sum, as in the draft's stateful verifier.
- **Field order and tree traversal.** The encoding is: tag (1), R (16), nine records each holding a secret (16) and 14 siblings (224), then five certificates. Each certificate is counter, chain values in increasing chain order, then siblings bottom first. The lower three are 2 + 416 + 128 bytes each and the upper two 2 + 512 + 144. Total: **1 + 16 + 9(16 + 224) + 3(2 + 416 + 128) + 2(2 + 512 + 144) = 5,131**. All indices and counters are big endian. The depth-first traversal uses the reference's absolute FORS positions and left/right join order.
- **Test population.** Cases `mixed-00` through `mixed-19` use separate SHAKE256-derived seeds, messages and optional randomness. The seed schedule is unchanged from round 1, but the keys differ through the derivation. Seeds were not selected on search outcomes. The padding vector, the filter control, the negative vectors and the toy suites are additional cases, excluded from the table.

## Regression, rejection and negative vectors

**DRAFT.** Five seeded cases give equal public keys and byte-identical signatures in `mixed.py` and `stateless.py`. They vary key, context (including 255 bytes), message and random or default opt_rand. Each verifier accepts the other's output with the same count, and all nine supplied DRAFT files verify. [reference_check.py](reference_check.py) reran three cases against the draft's reference code at its pinned revision, read-only. The public keys were equal, the reference verifier accepted every DRAFT signature from `mixed.py`, and on two cases the reference signer produced the same bytes. The reference verifier rejects a MIXED signature under the MIXED key and under the DRAFT key of the same seed ([reference-check.txt](reference-check.txt)).

**Negative vectors.** Each is listed under `negative_vectors` in the [manifest](vectors/manifest.json) with `expected: reject` and the one check that rejects it (`rejected_by`). A verifier without that check accepts it; `experiment.replay` proves this by disabling exactly that check. They are meant for porters: a port should reject all five.

| File | Rejected by | Construction | `verify` count |
|---|---|---|---:|
| mixed-00-sum-L0.sig | sum | layer 0 re-opened at counter 12, digit sum 487 > 483 | 143 |
| mixed-00-sum-L4.sig | sum | layer 4 re-opened at counter 126, digit sum 312 > 293 | 1,366 |
| mixed-00-filter.sig | filter | the message signed with the filter off: first randomizer, complete opening | 4 |
| mixed-00-tag.sig | tag | first byte `fe` instead of `ff` (the tag is not hashed) | 0 |
| mixed-00.sig with a 49-byte key | public-key length | key pk ‖ msg[0], message msg[1:]: the same bound message | 0 |

The reviewer's independent verifier, written from the wire description (a copy with only its grind line updated to the round-2 layout; not in this repository), accepts all five positive vectors at 1,571 or 1,572. It rejects every negative vector, each at the check named in its row. The reviewer's meter audit (unchanged; not in this repository) wraps `mixed.sha256` and counts real compressions. For vector 0, the real counts equal the meter for signing (1,625,656) and verification (1,571). For key generation it saw 267,784 against the meter's 267,797. The difference is the 13-compression seed derivation, which runs through `hmac.digest` and is invisible to that wrapper. 267,784 is exactly the tree plus the companion.

**Rejection tests.** In MIXED, 331 one-bit changes covering every field are all rejected, as are all 128 one-bit changes of R, 11 filter-bit checks and a complete ungated opening (rejected after 4 blocks). Also rejected: wrong messages, contexts, public keys and key components, a context/message boundary shift, an all-zero signature, and truncated, extended, short-key and long-context inputs (each exactly (False, 0)). So are the swaps, the second counters and the second randomizer from finding 4, the toy forgery and the 49-byte key. These tests establish agreement with the independent draft implementation and the local MIXED vectors, and that each listed check is needed. They do not establish independent MIXED interoperability beyond the reviewer's verifier, or the conjectured security bounds.

## Reproduction

[mixed.py](mixed.py) exposes `keygen(params, seeds) -> (key, KeygenWork)`, `derive_seeds(params, seeds)`, `sign(key, message, context, opt_rand) -> (signature, SigningWork)` and `verify(params, key.pub, message, signature, context) -> (bool, blocks)`. [experiment.py](experiment.py) holds the seed schedule, the check-by-check `replay`, the negative-vector constructions and the vector writer. [test_mixed.py](test_mixed.py) compares fresh signatures to the stored bytes; running the tests does not replace them. [mutants.py](mutants.py) runs the mutation check, and [reference_check.py](reference_check.py) takes the path of the draft's reference `shrincs.py`. In this repository, from the repository root:

```
python3 -B -u proposal/mixed-layers/impl/test_mixed.py
python3 -B -u proposal/mixed-layers/impl/mutants.py
python3 -B proposal/mixed-layers/impl/reference_check.py <reference checkout>/impl/shrincs.py
python3 -B proposal/mixed-layers/impl/experiment.py --write-vectors
```

The tests read `proposal/shared-certificate/stateless.py` and `proposal/mixed-layers/model.py`. The draft's reference code states no licence and is not copied here; `reference_check.py` imports it from the path given.

The command log below ran in the working directory where the implementation was written, from its root, in one Python process at a time, with Python 3.15.2 and the standard library. There `out/` is this folder; `inputs/stateless/` is `proposal/shared-certificate/`; `inputs/mixed-layers/` is `proposal/mixed-layers/`; `inputs/PROPOSAL-README.md` is `proposal/README.md`; `inputs/draft/SHRINCS-ab78e53e.md` is the specification at revision `ab78e53e`. `out-v1/` (the first version), `review/` (the review's scripts and outputs), the task statements `PROMPT.md` and `PROMPT-FIX.md`, and the review copies and their outputs are not in this repository. The rerun in this repository's layout comes first.

## Command log

Exit code and wall time including interpreter start; file edits used the editor and have no exit code.

Rerun in this repository's layout (December 10, 2026), from the repository root, one process at a time; each output was written outside the repository and copied here under the name shown:

```text
exit   wall s  command
   0   30.832  python3 -B -u proposal/mixed-layers/impl/test_mixed.py > test-run.txt 2>&1          # Ran 23 tests in 30.691s, OK; output identical apart from the time
   0  343.33   python3 -B -u proposal/mixed-layers/impl/mutants.py > mutants-run.txt 2>&1           # control passed; all 10 mutants make the suite fail
   0    5.52   python3 -B <copy>/impl/experiment.py --write-vectors                                  # in a scratch copy of mixed.py and experiment.py: vectors/ and manifest.json byte-identical to these
   0   15.0    python3 -B -u proposal/mixed-layers/impl/reference_check.py <reference checkout at ab78e53e>/impl/shrincs.py > reference-check.txt 2>&1   # ALL HOLD; identical to the first run apart from one time
```

The two notes in `vectors/manifest.json` on how to regenerate the vectors and import the module now name this repository's paths (`regenerate_from_repository_root`, and `proposal/mixed-layers/impl/mixed.py` in `recompute_one`); `experiment.py` writes them so, and no vector or other entry changed.

Round 2:

```text
exit   wall s  command
   0    <1     ls -la; cat PROMPT-FIX.md; ls -la out out-v1 review inputs
   0    <1     cat PROMPT.md out/mixed.py
   0    <1     cat out/test_mixed.py out/experiment.py
   0    <1     cat out/RUNS.md; tail -40 out/test-run.txt; ls -la out/vectors; head -60 out/vectors/manifest.json
   0    <1     cat review/check3_mutant_demos.py review/check3.out review/make_mutants.py; ls -la review/mut; head -50 review/mut-sum.txt; tail -20 review/mut-publen.txt
   0    <1     cat review/check4_regression_cross.py review/check4.out review/check2_fuzz.py review/check2.out; tail review/mut-tag.txt review/mut-filter.txt
   0    <1     grep -nE '^(FAIL|ERROR|OK|FAILED|Ran )' review/mut-*.txt; cat review/check5_params.py; head -40 review/indep.py; head -30 review/check1_vectors_and_meter.py
   0    <1     ls -R inputs/stateless inputs/mixed-layers inputs/draft; cat inputs/stateless/stateless.py
   0    <1     sed -n 960,1010p inputs/draft/SHRINCS-ab78e53e.md; grep -n -i 'indicator|0xff|...' inputs/draft/SHRINCS-ab78e53e.md
   0    <1     grep -n -i 'separate version|reuse|139|exhaust|lifetime|abort' inputs/mixed-layers/REPORT.md inputs/PROPOSAL-README.md inputs/mixed-layers/RUNS.md
   0    <1     sed -n 5,34p inputs/mixed-layers/REPORT.md; grep -n reserve2 inputs/mixed-layers/results.txt; grep -n 'def ' inputs/mixed-layers/model.py
   0    <1     sed -n '3000,3060p;3095,3185p' inputs/draft/SHRINCS-ab78e53e.md; grep -n 'FXMSS_HEIGHT|SF_SIGNATURE_SIZE_M' inputs/draft/SHRINCS-ab78e53e.md
   0    <1     ls <reference impl dir>; grep -n '^import|^def shrincs_|^FXMSS_SHAPE' shrincs.py   (interface only, read-only)
   0    <1     python3 -B -c '<HKDF-SHA256 against RFC 5869 test case 3>'          # PRK and OKM matched the RFC
   0    <1     python3 - <<'EOF' (exact-string patch of out/mixed.py)              # derivation, grind pad, docs; verify() untouched
   0    <1     python3 - <<'EOF' (exact-string patches of out/experiment.py, twice) # replay, negative vectors, manifest
   0    <1     python3 -B -c '<ast.parse of both modules>'
   0    1.95   python3 -B - <<'EOF' (smoke: sample 0 keygen/sign/verify, replay, negative cases, no files written)
   0    5.552  python3 -B out/experiment.py --write-vectors
   0   31.465  python3 -B -u out/test_mixed.py > out/test-run.txt 2>&1
   0    <1     sed -n '/Measured cases/,/Model signing P99/p' out/test-run.txt
   0    <1     python3 -B -c '<mutants.mutate() on every mutant: unique, one line, compiles>'
   0  344.904  python3 -B -u out/mutants.py > out/mutants-run.txt 2>&1   # 11 suite runs, one at a time, in out/.mutants-*/ (removed)
   0    <1     python3 -B -c '<measured minus model, in expected SEs>'
   0    <1     mkdir out/review-copies; cp review/indep.py review/check1_vectors_and_meter.py out/review-copies/; python3 (one-line grind patch of the indep copy); heredoc out/review-copies/negatives_indep.py
   0    <1     grep/ps progress checks on out/mutants-run.txt during the run (read-only)
   0   20      python3 -c '<20 s busy-wait>'   # a mistake: ran beside the 'sum, shared helper' suite run; affects that run's wall time only (31.9 s against 30.9-31.9 s)
   0   14.846  python3 -B -u out/reference_check.py <reference checkout at ab78e53e>/impl/shrincs.py > out/reference-check.txt 2>&1
   0    0.062  python3 -B out/review-copies/negatives_indep.py > out/negatives-indep.txt 2>&1
   0    2.698  python3 -B out/review-copies/check1_vectors_and_meter.py > out/check1-copy.txt 2>&1
   0    0.058  find (workspace, reference dir) -name '*.pyc' -o -name __pycache__; find inputs review out-v1 <reference dir> -newer PROMPT-FIX.md; find out -type f   # none, none, the files listed above
```

Round 1 (kept as run; its vectors, keys and counters were replaced in round 2):

```text
exit   wall s  command
   0    <0.01  cat inputs/stateless/stateless.py
   0    <0.01  rg --files --hidden -g '!.git'
   0    <0.01  cat inputs/mixed-layers/REPORT.md inputs/mixed-layers/model.py inputs/mixed-layers/reproduce.py inputs/mixed-layers/results.txt
   0    <0.01  cat inputs/PROPOSAL-README.md inputs/mixed-layers/PROMPT.md inputs/stateless/REPORT.md
   0    <0.01  rg -n '^#|GRIND|filter|counter|compressions|opt_rand' inputs/draft/SHRINCS-ab78e53e.md
   0    <0.01  sed -n '99,177p;379,466p;562,602p;628,692p;824,855p;967,995p;1118,1145p;1189,1224p;1357,1406p;1553,1657p;2652,2691p;2875,2924p;3188,3200p' inputs/draft/SHRINCS-ab78e53e.md
   0    <0.01  sed -n '562,602p;628,689p;967,993p;1118,1144p' inputs/draft/SHRINCS-ab78e53e.md
   0    <0.01  rg -n -i 'filter|randomizer|nonce' inputs/mixed-layers -g '!candidates.tsv' -g '!results.txt'
   0    <0.01  cat inputs/mixed-layers/RUNS.md inputs/stateless/vectors/manifest.json
   0    <0.01  python3 --version
   0    4.912  python3 -B out/experiment.py --write-vectors
   0   31.995  python3 -B -u out/test_mixed.py > out/test-run.txt 2>&1
   0    <0.01  cat out/test-run.txt
   0    <0.01  cat out/vectors/manifest.json
   0    <0.01  rg --files --hidden --no-ignore --sort path -g 'out/**' -g '*.pyc' -g '!.git'
```
