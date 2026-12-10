# What witness-paid verification buys a stateless signer

**CHECKED —** With the draft reuse margin, the shortest witness-paid signatures found are **4,925 bytes at 1×** and **4,265 at 4×**. Block parity reaches 5,099 and 4,505 bytes at those budgets. The signing P99 restricts all three regimes. Beyond 1.5×, block parity and the draft verifier caps select the same byte lengths at every sampled budget, though their verifiers do different work.

**DERIVED —** Against the 5,777-byte draft, V2 saves 852 to 1,512 bytes at the draft reuse floor. At the zero floor it saves 898 to 1,558. The last budget step still buys 96 and 98 bytes respectively at the zero and draft floors.

**ESTIMATED —** At the draft reuse floor, moving from 1× to 1.25× under V2 returns 475 bytes per extra signing second on a Pi Zero 2 W and 119 on an RP2350. Moving from 3× to 4× returns 42 and 11. This scales each device’s measured draft time by the change in actual mean compressions; the complete five-device comparison follows the frontier.

**CHECKED — Reproduction before the sweep.** The original search, with the floor applied only to reuse, found both published V0 byte minima. A separate traversal found a witness at each size and none shorter. The table uses the published representatives of those equal-size designs. Independent counts of wire fields, tree work, reuse and the probabilities on both sides of P99 agree.

| Floor (bits) | Bytes | Filter bits | Verify avg / max | Sign mean | Sign P99 | Keygen | Actual reuse margin |
| --- | --- | --- | --- | --- | --- | --- | --- |
| +0.000000 | 5,115 | 13 | 1,570 / 1,570 | 1,523,529.865 | 1,641,678 | 133,631 | +0.784194575 |
| +2.237718 | 5,131 | 11 | 1,571 / 1,571 | 1,632,584.865 | 1,662,197 | 267,263 | +2.338979384 |

**CHECKED — Baseline and caps.** The draft costs 1,577.614523 / 2,792 verify compressions, 1,707,228.877095 mean signing compressions, 1,707,286 at P99 and 292,351 for stateless keygen. Budgets multiply the requested rounded mean (1,707,229), the discrete P99, and the stateless keygen separately. The draft’s unrounded reuse margin is +2.237718224 bits; every winner at the requested +2.237718 also clears that unrounded floor.

**CITED — Bitcoin comparison.** One input, two outputs, depth-1 P2MR: 90 witness bytes beyond the signature and 550 WU for the rest. P2TR key path: 616 WU and 6,493 such payments in 4,000,000 WU. Tapscript credits 50 plus witness bytes and charges 50 per signature check. A worst-case block can already require about 80,000 Schnorr checks. The supplied compression equivalents per Schnorr check are 599 with SHA-NI, 197 without and 127 in the draft.

**DERIVED — Pricing a signature of S bytes.** Its payment weighs S + 640 WU; let N = ⌊4,000,000 / (S + 640)⌋. V0 keeps both draft verifier caps. V1 tests N × Vmax ≤ 6,493 × 197. V2 tests 50 × Vmax ≤ 127 × (S + 140); there is no intermediate rounding of the witness’s purchasing power. Neither V1 nor V2 caps average verification. A filled block costs N × Vmax / rate Schnorr-equivalents. This models identical complete payments and leaves the remaining weight unused.

**CHECKED — Reading the three tables.** Bytes and mean / P99 (millions of compressions) are for the selected witness; × is the allowed work, not its measured consumption. “Unlocks” lists caps whose individual removal admits a strictly shorter signature at the same floor with every other cap kept. A = average verification; B = block parity; W = witness budget; P = signing P99. Two letters separated by a comma are two separate ways to improve. There were no other inclusion-minimal combinations. **DERIVED:** parentheses after bytes give the saving over the preceding row at the same floor, starting from the draft. [The full ledger](frontier.tsv) includes both verifier costs, keygen, floor and block conversions.

**CHECKED — V0: draft average and maximum verification.**

| Budget | 0 floor: bytes (step) | Mean / P99, M | Draft floor: bytes (step) | Mean / P99, M | Unlocks at either floor |
| --- | --- | --- | --- | --- | --- |
| 1× | 5,115 (−662) | 1.524 / 1.642 | 5,131 (−646) | 1.633 / 1.662 | A, P |
| 1.25× | 5,019 (−96) | 1.849 / 1.908 | 5,035 (−96) | 2.064 / 2.123 | A, P |
| 1.5× | 4,939 (−80) | 2.285 / 2.522 | 5,019 (−16) | 1.964 / 2.436 | A, P |
| 2× | 4,777 (−162) | 3.290 / 3.320 | 4,809 (−210) | 3.209 / 3.327 | A, P |
| 3× | 4,505 (−272) | 4.777 / 4.895 | 4,585 (−224) | 4.580 / 4.698 | A, P |
| 4× | 4,409 (−96) | 5.981 / 6.099 | 4,505 (−80) | 4.875 / 5.348 | A, P |

**CHECKED — V1: block parity at 197.**

| Budget | 0 floor: bytes (step) | Mean / P99, M | Draft floor: bytes (step) | Mean / P99, M | Unlocks at either floor |
| --- | --- | --- | --- | --- | --- |
| 1× | 5,099 (−678) | 1.382 / 1.412 | 5,099 (−678) | 1.407 / 1.525 | B, P |
| 1.25× | 4,923 (−176) | 2.011 / 2.070 | 4,987 (−112) | 1.929 / 2.047 | B, P |
| 1.5× | 4,907 (−16) | 1.911 / 2.383 | 4,939 (−48) | 2.226 / 2.285 | B, P |
| 2× | 4,777 (−130) | 3.289 / 3.319 | 4,809 (−130) | 3.209 / 3.327 | B, P |
| 3× | 4,505 (−272) | 4.776 / 4.894 | 4,585 (−224) | 4.580 / 4.698 | B, P |
| 4× | 4,409 (−96) | 5.981 / 6.099 | 4,505 (−80) | 4.875 / 5.347 | B, P |

**CHECKED — V2: witness-paid at 127.**

| Budget | 0 floor: bytes (step) | Mean / P99, M | Draft floor: bytes (step) | Mean / P99, M | Unlocks at either floor |
| --- | --- | --- | --- | --- | --- |
| 1× | 4,879 (−898) | 1.644 / 1.703 | 4,925 (−852) | 1.669 / 1.699 | P |
| 1.25× | 4,733 (−146) | 2.064 / 2.123 | 4,749 (−176) | 1.997 / 2.115 | P |
| 1.5× | 4,621 (−112) | 2.474 / 2.533 | 4,685 (−64) | 2.325 / 2.354 | P, W |
| 2× | 4,507 (−114) | 3.174 / 3.292 | 4,539 (−146) | 3.239 / 3.357 | P |
| 3× | 4,315 (−192) | 4.666 / 4.784 | 4,363 (−176) | 4.320 / 4.793 | P, W |
| 4× | 4,219 (−96) | 5.751 / 6.696 | 4,265 (−98) | 6.371 / 6.490 | P, W |

**CHECKED — Where the savings stop.** No regime, at either floor, hits a byte plateau through 4×; the search does not locate a saturation point above 4×. V0’s average cap and V1’s parity cap each prevent shorter signatures at every sampled budget. Lifting just the mean or just keygen never buys a byte. P99 alone always can: the cheaper wire may belong to a different tree and filter, even when the displayed winner has headroom. Relaxing the draft reuse floor to zero buys bytes everywhere except V1 at 1×, where the wire is identical and the filter differs.

**CHECKED — What binds under V2 depends on the forest.** For ordinary or filtered FORS with T/C layers, removing the witness limit never improves the shortest wire. Across the compared families it does at 1.5×, 3× and 4×: the existing shape-filtered PORS comparator can use wide checksummed chains. With only the witness limit lifted, its byte lengths (zero / draft floor) are 1.5×: 4,609 / 4,657; 3×: 4,241 / 4,289; 4×: 4,209 / 4,257. At 1×, 1.25× and 2×, P99 is the sole unlock. [Shorter witnesses](sensitivity.tsv) document the cap-removal tests; none is used as a feasible row in its original cell.

**CHECKED — Why V2 can pass the old 4,971-byte result even at 1×.** The old single-cap search waived average verification while retaining the 2,792 maximum. The zero-floor V2 winner at 1× takes 8,841 in the worst case. It passes its witness budget and would fail that old maximum.

**DERIVED — A block example.** The 4× V2 winner at the draft floor weighs 4,905 WU (7.963× P2TR). A block fits 815 payments. With 9,495 compressions each, this is 12,918.9 / 39,281.3 / 60,932.5 Schnorr-equivalents at 599 / 197 / 127. It would fail V1’s parity test. Across all V2 winners the 127-rate range is 28,160–60,932 equivalents per block: below the cited worst-case load, but different from the load of a block of ordinary P2TR payments.

**CITED — Timing anchors.** For draft stateless signing, fastest build on one core: Raspberry Pi Zero 2 W 1.93 s; Pi Zero 3.91 s; ESP32-P4 4.89 s; ESP32-S3 5.79 s; RP2350 7.71 s.

**ESTIMATED — Bytes per extra second of signing.** For device time T and adjacent actual means μ₀, μ₁, use Δt = T × (μ₁ − μ₀) / μdraft, then (S₀ − S₁) / Δt. The draft time is the starting point for 1×. Entries are **bytes/s** when Δt is positive. A negative value marked **s** is time saved: the signature also shrinks, so there is no extra second to price. Each device is assumed to sustain its own original time per compression. A different mix of tree builds, chain walks, digit processing and counter trials can change cache use, branches and non-hash overhead; these are not measurements of new implementations. [Per-device means, signed time changes and higher-precision rates](marginals.tsv) are supplied separately.

**ESTIMATED — Marginal rates, +0.000000-bit reuse floor.** **DERIVED:** ΔB is the adjacent byte saving.

| Regime | To budget | ΔB | Pi Zero 2 W | Pi Zero | ESP32-P4 | ESP32-S3 | RP2350 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| V0 | 1× | 662 | −0.208 s | −0.421 s | −0.526 s | −0.623 s | −0.830 s |
| V0 | 1.25× | 96 | 260.8 | 128.7 | 102.9 | 86.9 | 65.3 |
| V0 | 1.5× | 80 | 162.3 | 80.1 | 64.0 | 54.1 | 40.6 |
| V0 | 2× | 162 | 142.6 | 70.4 | 56.3 | 47.5 | 35.7 |
| V0 | 3× | 272 | 161.8 | 79.9 | 63.9 | 53.9 | 40.5 |
| V0 | 4× | 96 | 70.5 | 34.8 | 27.8 | 23.5 | 17.7 |
| V1 | 1× | 678 | −0.368 s | −0.745 s | −0.931 s | −1.103 s | −1.468 s |
| V1 | 1.25× | 176 | 247.5 | 122.2 | 97.7 | 82.5 | 61.9 |
| V1 | 1.5× | 16 | −0.113 s | −0.230 s | −0.287 s | −0.340 s | −0.453 s |
| V1 | 2× | 130 | 83.4 | 41.2 | 32.9 | 27.8 | 20.9 |
| V1 | 3× | 272 | 161.8 | 79.9 | 63.9 | 53.9 | 40.5 |
| V1 | 4× | 96 | 70.5 | 34.8 | 27.8 | 23.5 | 17.7 |
| V2 | 1× | 898 | −0.071 s | −0.145 s | −0.181 s | −0.214 s | −0.286 s |
| V2 | 1.25× | 146 | 307.3 | 151.7 | 121.3 | 102.4 | 76.9 |
| V2 | 1.5× | 112 | 241.9 | 119.4 | 95.5 | 80.6 | 60.5 |
| V2 | 2× | 114 | 144.1 | 71.1 | 56.9 | 48.0 | 36.1 |
| V2 | 3× | 192 | 113.8 | 56.2 | 44.9 | 37.9 | 28.5 |
| V2 | 4× | 96 | 78.3 | 38.6 | 30.9 | 26.1 | 19.6 |

**ESTIMATED — Marginal rates, +2.237718-bit reuse floor.** **DERIVED:** ΔB is the adjacent byte saving.

| Regime | To budget | ΔB | Pi Zero 2 W | Pi Zero | ESP32-P4 | ESP32-S3 | RP2350 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| V0 | 1× | 646 | −0.084 s | −0.171 s | −0.214 s | −0.253 s | −0.337 s |
| V0 | 1.25× | 96 | 196.7 | 97.1 | 77.6 | 65.6 | 49.2 |
| V0 | 1.5× | 16 | −0.114 s | −0.230 s | −0.288 s | −0.341 s | −0.454 s |
| V0 | 2× | 210 | 149.1 | 73.6 | 58.9 | 49.7 | 37.3 |
| V0 | 3× | 224 | 144.5 | 71.3 | 57.0 | 48.2 | 36.2 |
| V0 | 4× | 80 | 240.0 | 118.5 | 94.7 | 80.0 | 60.1 |
| V1 | 1× | 678 | −0.340 s | −0.688 s | −0.861 s | −1.019 s | −1.358 s |
| V1 | 1.25× | 112 | 189.6 | 93.6 | 74.8 | 63.2 | 47.5 |
| V1 | 1.5× | 48 | 142.9 | 70.6 | 56.4 | 47.6 | 35.8 |
| V1 | 2× | 130 | 117.0 | 57.7 | 46.2 | 39.0 | 29.3 |
| V1 | 3× | 224 | 144.6 | 71.4 | 57.1 | 48.2 | 36.2 |
| V1 | 4× | 80 | 239.9 | 118.4 | 94.7 | 80.0 | 60.1 |
| V2 | 1× | 852 | −0.043 s | −0.087 s | −0.109 s | −0.129 s | −0.172 s |
| V2 | 1.25× | 176 | 475.2 | 234.6 | 187.5 | 158.4 | 118.9 |
| V2 | 1.5× | 64 | 172.5 | 85.2 | 68.1 | 57.5 | 43.2 |
| V2 | 2× | 146 | 141.2 | 69.7 | 55.7 | 47.1 | 35.4 |
| V2 | 3× | 176 | 144.0 | 71.1 | 56.8 | 48.0 | 36.0 |
| V2 | 4× | 98 | 42.3 | 20.9 | 16.7 | 14.1 | 10.6 |

**CHECKED — Finite search.** T is checksummed WOTS-TW; C is the draft-style fixed-sum WOTS+C with a two-byte counter. Tried bits per digit 1–8, including padded final digits, mixed formats, every legal integer target shift and bottom/top choice up to cost equivalence. C8 fails the counter screen. Used 3–17 layers of height 1–13, total height 32–77, at most 64 bits above the bottom; ordinary or filtered FORS height 1–20, count 1–159, filter 0–18. The three independently byte-rounded selector fields and the filter must fit 256 bits. For a fixed forest the least filter that passes the stated floor dominates all larger filters. This includes the homogeneous TW, padded-TW, T+gate, C and C+gate families. The old draft-only work pruning was replaced for this sweep. These are finite-grid minima, not a lower bound for arbitrary hash signatures or for parameters outside the implemented ranges.

**CHECKED — Other grids.** Searched the existing shape-filtered PORS with homogeneous checksummed layers, and direct ranked or ground ranked/dense/packed chains with ordinary FORS, in their native grids. At the broad primary byte/work cut the scan tested 11,696 PORS, 5,609 direct-rank and 120,888 ground-rank candidate combinations. None can even tie a primary cell with unlimited signing P99, no abort constraint and an optimistic PORS average verifier. Thus no assumption about the security transfer of rank carries is needed for the frontier. For cap-removal comparisons the script prices any remaining candidate with its actual discrete signing law. It keeps the original moment bound for ordinary FORS in the ranked grid and the exposed-leaf union bound for PORS; the PORS shape test costs honest draws but earns no extra reuse credit. Only original pairings are compared; in particular there are no mixed C/PORS or ranked/filtered-FORS hybrids.

**CHECKED — Exclusions.** The second study calls its linked rounds and unused-subtree variants cost projections: their coverage recurrence does not establish adaptive binding for the port, and subtree keygen itself uses estimated search work. The named PORS+FP has no opening/length ledger there; the priced PORS comparator is different. Shortened nodes and board entries lack the required security or padded-SHA accounting. No shared certificates, tree caches, multi-input packing or stateful signatures enter this one-input stateless comparison. See the [mixed study](../../mixed-layers/REPORT.md) and [comparator study](../stateless-costs/REPORT.md).

**CHECKED — Which equal-size witness.** At V0/1× the two published witnesses represent independently recovered byte minima. Elsewhere the tie criterion is least actual signing mean subject to all caps; remaining ties use deterministic traversal. Device rates follow these witnesses. In particular a looser P99 can select a smaller, *faster on average* witness. The TSV encodes each layer bottom first as [height, T or C, bits per digit, target offset]. Radix is 2ᵇ; for C the target is the rounded-up centre of the padded digit sum plus the signed offset. FORS and filter parameters follow separately.

**ESTIMATED — Conditions of the cost model.** Counts assume 16-byte nodes and seeds, 32-byte caller message, empty context and binding to the other root; cached public-seed/HMAC pad states, separate addressed hash roles (including a full-address stateless grind), no precomputed trees. A derivation, chain step or binary join costs one SHA-256 compression; binding n tips costs ⌈(22 + 16n + 9)/64⌉. The wrapper is 17 bytes. The signer pays three compressions for its keyed randomizer, four per public message trial, one per C trial, retains successful digests, and skips the unused top suffix, tip and joins. Only the stateless top tree is charged to keygen. The successful randomizer is sent; the message filter does not add bytes. All timings and block equivalents assume the specified operation mix or conversion rates; block counts include no separate overhead beyond the supplied shape.

**ESTIMATED — Conditions of the security and tail models.** Use 2⁴⁰ requests, independent uniform routes and indices, fresh independent raw grind attempts, pseudorandom seeds and ideal addressed-hash binding. For FORS, R ∼ Binomial(2⁴⁰, 2⁻ᴴ) and the raw coverage bound is 2⁻ᵍ E[(1 − (1 − 2⁻ᵃ)ᴿ)ᵏ]; the mixed model sums binomial masses and bounds the omitted tail. Require reuse exponent ≥128 plus the selected floor. Separately, the lifetime union of counter misses must be ≤2⁻¹²⁸: 2¹⁶ trials per C counter, 2³² per message search. Only reuse gets the extra floor. P99 is the least integer covering 99% of honest signatures under the study’s independent geometric draws including success, with four-compression message trials and the actual top suffix law; the negligible abort tail is screened separately. This is a classical parameter screen: fixed 128-bit targets still have zero reserve, the abort exponent is reliability, and neither the draft’s category target nor the screen proves adaptive or quantum security for these variants.

**CHECKED — Reproduction.** [Run ledger, search coverage and byte-for-byte instructions](RUNS.md).
