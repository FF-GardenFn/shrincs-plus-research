# What would it take to halve the stateless signature?

**CHECKED — No cell reaches 2,888 bytes.** At 2^20 signatures per key the minimum is **3,029 bytes**, in the mixed family at 8× and the 128-bit reuse floor. The witness-paid rule (V2) and unconstrained verification (VU) select the same witness. At the draft reuse floor the grid minimum is 3,077 bytes; even the most permissive stock cell is 3,409 bytes. There is no qualifying combination to price on hardware.

**DERIVED —** Half means floor(5,777/2) = 2,888 **signature** bytes. The closest design misses by **141 bytes** and retains 52.43% of the draft signature. Its payment weighs 3,669 WU, versus 6,417 WU for the draft. Halving the whole draft payment would require at most 2,568 signature bytes.

**CHECKED — Why it misses.** Reverse the search: keep the wire at or below 2,888 bytes, all three 8× work caps and the honest-failure screen, remove the reuse floor and maximize the reuse exponent. Even under VU it reaches only **120.669996 bits**. This is an upper bound within the grid because VU admits every verification rule and mixed includes stock. The shortfall from the lower floor is **DERIVED 7.330004 bits**. Removing verification alone cannot buy the missing bytes.

## The regression gates

**CHECKED.** Before any new grid search, [regress.py](regress.py) reconstructs the entire earlier [results.tsv](../results.tsv): all 40 V0 rows, both families and floors, both signing budgets, all five reference lifetimes. The exact TSV bytes match, including layer order, costs, tails, security and Bitcoin columns. At 2^40 the earlier run's two published V0/1× byte ties are retained only after admitting the published size and excluding every smaller size.

**CHECKED.** The same solver independently finds the following published 2^40 mixed rows at the draft floor, excludes a one-byte-shorter budget, and matches every layer, forest/filter parameter, mean/maximum verification, mean/P99 signing, keygen, reuse margin and abort exponent at the [frontier ledger](../../signing-frontier/frontier.tsv)'s precision.

| 2^40, draft floor | 1× bytes | 2× bytes | 4× bytes |
| --- | --- | --- | --- |
| V1, block parity | 5,099 | 4,809 | 4,505 |
| V2, witness-paid | 4,925 | 4,539 | 4,265 |

**CHECKED reference.** The draft is 5,777 bytes, verification 1577.614523404 average / 2,792 maximum, signing 1707228.877095319 mean / 1,707,286 P99, and stateless keygen 292,351 SHA-256 compressions. The exact draft reuse exponent at its own lifetime is 130.237718224034 bits. Thresholds use the unrounded model numbers. The published frontier used the rounded 1,707,229 signing mean and +2.237718 floor; retaining the exact earlier-run values here reproduces all six winners without changing a figure.

## Smallest signature in each cell

**CHECKED — bytes.** Every pair is **128-bit floor / draft floor**. Each multiplier applies simultaneously to signing **mean, P99 and keygen**; it is an allowance, not the winner's measured slowdown. The [full ledger](half.tsv) records one witness per cell: bottom-to-top heights, modes, widths, offsets, chain counts, integer targets, FORS and filter parameters, verification, signing, keygen, failure terms, reuse, caps at the actual wire, and payment and block costs.

### CHECKED — 2^20 signatures per key

| Family | Verification | 1× | 2× | 4× | 8× |
| --- | --- | --- | --- | --- | --- |
| stock | V0 | 3,937 / 4,001 | 3,793 / 3,793 | 3,569 / 3,665 | 3,473 / 3,569 |
| stock | V1 | 4,081 / 4,161 | 3,905 / 4,017 | 3,793 / 3,793 | 3,697 / 3,713 |
| stock | V2 | 3,825 / 3,873 | 3,665 / 3,665 | 3,553 / 3,601 | 3,441 / 3,441 |
| stock | VU | 3,825 / 3,873 | 3,633 / 3,633 | 3,441 / 3,521 | 3,409 / 3,425 |
| mixed | V0 | 3,527 / 3,607 | 3,397 / 3,397 | 3,205 / 3,221 | 3,061 / 3,077 |
| mixed | V1 | 3,591 / 3,671 | 3,397 / 3,397 | 3,205 / 3,253 | 3,061 / 3,141 |
| mixed | V2 | 3,431 / 3,495 | 3,287 / 3,333 | 3,189 / 3,205 | 3,029 / 3,077 |
| mixed | VU | 3,431 / 3,495 | 3,287 / 3,333 | 3,153 / 3,187 | 3,029 / 3,077 |

### CHECKED — 2^25 signatures per key

| Family | Verification | 1× | 2× | 4× | 8× |
| --- | --- | --- | --- | --- | --- |
| stock | V0 | 4,241 / 4,401 | 4,097 / 4,113 | 4,001 / 4,017 | 3,873 / 3,889 |
| stock | V1 | 4,897 / 4,897 | 4,817 / 4,833 | 4,321 / 4,321 | 3,985 / 4,097 |
| stock | V2 | 4,193 / 4,193 | 4,001 / 4,001 | 3,761 / 3,857 | 3,665 / 3,681 |
| stock | VU | 4,193 / 4,193 | 3,905 / 4,001 | 3,761 / 3,825 | 3,617 / 3,617 |
| mixed | V0 | 3,847 / 3,911 | 3,671 / 3,703 | 3,559 / 3,575 | 3,413 / 3,461 |
| mixed | V1 | 3,847 / 3,911 | 3,735 / 3,751 | 3,623 / 3,639 | 3,413 / 3,461 |
| mixed | V2 | 3,799 / 3,833 | 3,575 / 3,607 | 3,397 / 3,415 | 3,269 / 3,285 |
| mixed | VU | 3,799 / 3,833 | 3,575 / 3,607 | 3,397 / 3,415 | 3,251 / 3,285 |

### CHECKED — 2^30 signatures per key

| Family | Verification | 1× | 2× | 4× | 8× |
| --- | --- | --- | --- | --- | --- |
| stock | V0 | 4,993 / 5,057 | 4,465 / 4,545 | 4,177 / 4,273 | 4,081 / 4,097 |
| stock | V1 | 5,057 / 5,057 | 4,897 / 4,897 | 4,881 / 4,881 | 4,801 / 4,881 |
| stock | V2 | 4,513 / 4,721 | 4,321 / 4,337 | 4,081 / 4,097 | 3,953 / 3,985 |
| stock | VU | 4,513 / 4,609 | 4,273 / 4,289 | 3,985 / 4,081 | 3,889 / 3,905 |
| mixed | V0 | 4,249 / 4,313 | 4,039 / 4,071 | 3,767 / 3,831 | 3,639 / 3,655 |
| mixed | V1 | 4,249 / 4,313 | 4,039 / 4,071 | 3,767 / 3,831 | 3,703 / 3,719 |
| mixed | V2 | 4,107 / 4,169 | 3,849 / 3,897 | 3,671 / 3,705 | 3,495 / 3,543 |
| mixed | VU | 4,107 / 4,169 | 3,849 / 3,897 | 3,671 / 3,705 | 3,495 / 3,543 |

**CITED rules; DERIVED application.** V0 caps routine average and maximum verification at the draft values. With size B and maximum V, V1 requires ⌊4,000,000/(B+640)⌋ × V ≤ 6,493 × 197. V2 requires 50V ≤ 127(50+90+B). Both use worst-case verification, no average limit. VU caps neither. V0 and V1 are not nested: a shorter payment fits more copies in a block, so V1 can require fewer maximum compressions per signature than V0 allows. V1 and V2 use the candidate's actual B, including in a search below a larger byte limit.

## The closest design and its verification bill

**CHECKED.** At the 128 floor and 8×, 3,029 bytes use **11C7+0, 10C6-33**, bottom to top: fixed-sum layers at heights 11 and 10, with 19 / 22 chains and target sums 1191 / 653. Radices are 128 / 64. Total H=21. FORS uses 7 trees of height 17 and a 16-bit filter. Reuse is 128.669892075 bits; the union-bound exponent for any honest exhaustion in the key's lifetime is 212.998726804 bits. Signing costs **9,458,576.197 mean / 10,403,643 P99**, keygen **1,448,959**, verification **2,123 average / 2,123 maximum**. All these work counts are SHA-256 compressions.

**DERIVED.** One signature costs 3.54 / 10.78 / 16.72 Schnorr-equivalents at 599 / 197 / 127 compressions per Schnorr verification. A block fits 1,090 payments and costs 2,314,070 compressions, or **3,863.22 / 11,746.55 / 18,221.02** Schnorr-equivalents. At 197 this is 1.81× the P2TR block. The V2 maximum at this wire is 8,049 compressions; the V1 maximum is 1,173.

**ESTIMATED — device context for the nearest design only.** Multiply the thread's draft timings (CITED, fastest reported build on one core) by the actual mean-work ratio, **DERIVED 5.540309×**. Neither the 8× cap nor the P99 is a timing multiplier. These suites were not run on these devices.

| Device | Draft, s (CITED) | Nearest design, mean s (ESTIMATED) |
| --- | --- | --- |
| Raspberry Pi Zero 2 W | 1.93 | 10.69 |
| Pi Zero | 3.91 | 21.66 |
| ESP32-P4 | 4.89 | 27.09 |
| ESP32-S3 | 5.79 | 32.08 |
| RP2350 | 7.71 | 42.72 |

## What binds at the minimum?

**CHECKED.** For each tied rule and each floor, search *strictly below* its minimum with just the indicated change. A number is the size of one witness, not a new optimum; “none” excludes every shorter witness under that relaxation. [constraints.tsv](constraints.tsv) gives the witness parameters and costs at ledger precision. Removing the counter floor deliberately permits unreliable signers, and removing the reuse floor deliberately admits insecure designs.

| Change | V2: 128 / draft | VU: 128 / draft |
| --- | --- | --- |
| Waive signing mean | none / none | none / none |
| Waive signing P99 | 3,027 / 3,061 | 3,027 / 3,061 |
| Waive keygen | 3,013 / 3,075 | 3,013 / 3,075 |
| Double mean and P99; keygen fixed | 3,027 / 3,073 | 3,027 / 3,073 |
| Waive verification | none / none | already free / already free |
| Waive reuse floor | 3,013 / 3,061 | 3,025 / 3,061 |
| Waive counter reliability | 2,999 / 3,061 | 2,999 / 3,061 |

**CHECKED.** At the 3,029-byte minimum, P99 signing, keygen, reuse and counter reliability each exclude a shorter alternative. Removing mean signing by itself buys no bytes; removing V2 verification also buys none. These are tests of alternative designs, not statements that the selected witness saturates each cap.

**CHECKED — half-wire witness.** The best reuse at or below 2,888 bytes occurs already at 2,869 bytes (12C7+0, 9C7-61; H=21; FORS a/k/g=16/7/15). Its exponent is 120.669995513, including the filter once; mean signing is 12,745,780.929, P99 13,218,312, keygen 1,248,767, maximum verify 2,666. Searching again at the next larger representable reuse exponent finds no witness. This diagnostic still passes the lifetime exhaustion requirement. It fails both reuse floors.

## Verification of every unconstrained winner

**CHECKED average / maximum work columns; DERIVED block columns.** Each cell is a pair in **128 floor / draft floor** order. The work columns are compressions per signature, and the last three are *maximum* Schnorr-equivalents per filled block, rounded to the nearest whole equivalent. The block uses the particular winner's own size and payment count; the two members of a pair can have different counts. [half.tsv](half.tsv) retains the integer block work and nine-decimal conversions.

| Lifetime | Family | Work | Verify avg | Verify max | Block at 599 | Block at 197 | Block at 127 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2^20 | stock | 1× | 4,411.348 / 4,414.348 | 7,821 / 7,824 | 11,686 / 11,573 | 35,532 / 35,188 | 55,116 / 54,583 |
| 2^20 | stock | 2× | 7,439.088 / 7,439.088 | 13,199 / 13,199 | 20,625 / 20,625 | 62,712 / 62,712 | 97,278 / 97,278 |
| 2^20 | stock | 4× | 7,427.088 / 7,432.088 | 13,187 / 13,192 | 21,575 / 21,164 | 65,600 / 64,353 | 101,758 / 99,823 |
| 2^20 | stock | 8× | 7,425.088 / 7,426.088 | 13,185 / 13,186 | 21,726 / 21,661 | 66,059 / 65,863 | 102,469 / 102,166 |
| 2^20 | mixed | 1× | 3,911.000 / 3,362.000 | 3,911 / 3,362 | 6,412 / 5,427 | 19,495 / 16,503 | 30,241 / 25,599 |
| 2^20 | mixed | 2× | 3,349.000 / 5,097.029 | 3,349 / 7,017 | 5,692 / 11,785 | 17,306 / 35,833 | 26,845 / 55,583 |
| 2^20 | mixed | 4× | 7,409.088 / 6,280.059 | 13,169 / 10,120 | 23,172 / 17,655 | 70,457 / 53,682 | 109,292 / 83,271 |
| 2^20 | mixed | 8× | 2,123.000 / 1,601.000 | 2,123 / 1,601 | 3,863 / 2,876 | 11,747 / 8,745 | 18,221 / 13,564 |
| 2^25 | stock | 1× | 5,821.797 / 5,821.797 | 10,368 / 10,368 | 14,314 / 14,314 | 43,525 / 43,525 | 67,514 / 67,514 |
| 2^25 | stock | 2× | 9,858.117 / 9,864.117 | 17,538 / 17,544 | 25,765 / 25,218 | 78,342 / 76,677 | 121,523 / 118,940 |
| 2^25 | stock | 4× | 4,406.348 / 9,853.117 | 7,816 / 17,533 | 11,848 / 26,197 | 36,025 / 79,655 | 55,881 / 123,559 |
| 2^25 | stock | 8× | 7,438.088 / 7,438.088 | 13,198 / 13,198 | 20,689 / 20,689 | 62,908 / 62,908 | 97,582 / 97,582 |
| 2^25 | mixed | 1× | 6,336.029 / 5,146.000 | 8,256 / 5,146 | 12,418 / 7,680 | 37,760 / 23,353 | 58,572 / 36,225 |
| 2^25 | mixed | 2× | 2,528.000 / 2,844.000 | 2,528 / 2,844 | 4,001 / 4,468 | 12,165 / 13,585 | 18,870 / 21,072 |
| 2^25 | mixed | 4× | 5,101.029 / 3,910.000 | 7,021 / 3,910 | 11,604 / 6,436 | 35,283 / 19,570 | 54,731 / 30,356 |
| 2^25 | mixed | 8× | 6,284.059 / 5,094.029 | 10,124 / 7,014 | 17,375 / 11,932 | 52,830 / 36,281 | 81,949 / 56,278 |
| 2^30 | stock | 1× | 3,359.188 / 7,236.246 | 6,017 / 12,919 | 7,795 / 16,435 | 23,701 / 49,971 | 36,765 / 77,514 |
| 2^30 | stock | 2× | 12,283.146 / 12,284.146 | 21,883 / 21,884 | 29,737 / 29,629 | 90,420 / 90,091 | 140,258 / 139,747 |
| 2^30 | stock | 4× | 9,863.117 / 9,869.117 | 17,543 / 17,549 | 25,304 / 24,815 | 76,940 / 75,452 | 119,348 / 117,039 |
| 2^30 | stock | 8× | 9,857.117 / 9,858.117 | 17,537 / 17,538 | 25,852 / 25,765 | 78,605 / 78,342 | 121,930 / 121,523 |
| 2^30 | mixed | 1× | 6,373.000 / 3,039.000 | 6,373 / 3,039 | 8,958 / 4,216 | 27,239 / 12,819 | 42,252 / 19,885 |
| 2^30 | mixed | 2× | 4,594.000 / 5,150.000 | 4,594 / 5,150 | 6,833 / 7,575 | 20,778 / 23,031 | 32,230 / 35,726 |
| 2^30 | mixed | 4× | 6,328.029 / 5,138.000 | 8,248 / 5,138 | 12,764 / 7,891 | 38,812 / 23,995 | 60,204 / 37,220 |
| 2^30 | mixed | 8× | 3,362.000 / 3,365.000 | 3,362 / 3,365 | 5,427 / 5,371 | 16,503 / 16,330 | 25,599 / 25,330 |

## Assumptions and scope

- **CITED — suites.** [Earlier model](../REPORT.md), [mixed study](../../../mixed-layers/RUNS.md), [frontier rules](../../signing-frontier/README.md), and [draft](../../../spec/SHRINCS.md). Keep 16-byte nodes, independent uniform 128-bit secret seeds/keys, a 32-byte message, empty context and binding to the companion root. The 17-byte wrapper is a path byte and a 16-byte randomizer. Fixed suite per key, domain-separated roles/seeds and full stateless grind addresses including the keypair index; no extra suite tag or cross-suite seed reuse.
- **CITED — families.** Stock is ordinary FORS, checksummed WOTS-TW with one common radix, and free layer count and individual heights. Mixed includes stock, allows independent T or fixed-sum C widths/targets per layer, two-byte counters on C and ordinary or message-filtered FORS. Zero-pad the last partial base digit; compute the actual checksum law. Do not grind a stock message to shorten verification. No ranked/dense encoding, PORS, linked or shared certificates, subtree search, shortened nodes, stateful changes, tree caching or script changes.
- **CITED — costs.** Count SHA-256 compressions after cached public hash prefix and HMAC-pad states; do not cache trees. For n chains, tip cost is ceil((22+16n+9)/64); level height h and radix w cost 2^h(wn+tip+1)−1 for a full tree. Build the top tree for stateless keygen; exclude common companion-key work. FORS reveals one secret plus a full path per tree. Verification counts four message blocks, tips, suffixes, joins and one hash per C counter. Signing omits the unused top suffix, joins and tip, pays three for the keyed randomizer, four per filter trial and one per C trial, success included with digest retained.
- **CITED model; CHECKED tails.** Independent geometric trials for honest signing, with the true top checksum distribution (or constant fixed-sum suffix). P99 is the least integer with Pr(work > P99) ≤ 0.01. The cost calculation uses untruncated geometric draws while screening finite-range exhaustion separately. Neither P99 nor mean is an adversarial signing bound; maximum verification charges the full allowed suffix.
- **CITED security model.** Count every signature made under a key, including restored/concurrent copies and unpublished signatures; no stateless usage counter enforces q. Independent uniform routes and FORS selectors; at a fixed target R ∼ Binomial(q,2^−H). Per raw attempt, reuse probability is 2^−g E[(1−(1−2^−a)^R)^k]. The g disjoint filter bits do not thin the honest address count. Repeated upper addresses authenticate the same child root. Reuse bits are minus log₂ of this probability, not overall forgery bits. Ideal addressed preimages, tip/tree binding, PRF/randomizer keys and repeating one exposed C word each retain the fixed 128-bit screen; the full 256-bit digest gives at least 256−log₂ q against any prior full digest, with no added security credit. These separate screens are not summed into an overall bound on forgery.
- **CITED reliability.** Sum (1−p)^65536 over actual C layers including multiplicity, add (1−2^−g)^(2^32) if filtered, and multiply by q. Require the lifetime union to be ≤ 2^−128 at either reuse floor. Fresh outputs within a grind; no independence between signatures is needed for that union. Infinity in the TSV means no such failure, or no applicable verification cap in a cap column.
- **CITED Bitcoin and timing inputs.** One-input, two-output, depth-one payment, 90 extra witness bytes at one WU each, 550 other WU; P2TR weighs 616 WU. Floor the number of identical payments in 4,000,000 WU with no coinbase/overhead reserve or other transactions. A tapscript input buys 50 + witness bytes, at 50 per sigcheck. The thread's 599 / 197 / 127 rates are alternative conversions, not hardware timings established by this study. The [thread figures](../../signing-frontier/README.md) for devices are scaled only by mean compression count; traversal, grinding overhead, caching, accelerators and platform differences need not scale linearly.
- **CHECKED search boundary.** Search positive H up to 80 (64 address bits above the bottom), heights 1–16, and positive layer counts up to 25 under a priced wire bound. The work in the sibling subtrees alone excludes height 16 at 8× and height 17 at 16×. There is no imposed H ≥ log₂ q: address reuse is priced explicitly. Search all affordable, digest-fitting positive FORS heights/counts and g; round selector, tree and bottom fields separately to bytes before assigning the filter. Use g=0 in stock; for mixed, at a given forest the smallest g meeting the floor dominates larger g. C offsets extend in both directions to the lifetime-dependent counter bound. Chain widths 1–8 are the published grid and the [implemented suite limit](../../../mixed-layers/impl/mixed.py#L58); some winners use width 8. We also tested the half-size conclusion beyond this edge: even an optimistic bound allowing every wider affordable checksummed radix leaves **0** eligible wider-forest cases at 2,888 bytes, VU/8×/128 (see [width_bound.py](width_bound.py)). This extra exclusion concerns the half-size target; table minima are for the implemented widths.
- **CHECKED optimization and precision.** Enumerate layer multisets, top choices and admissible bottoms. At fixed top/forest allocate heights by cheapest tree increments; use verification bounds and integer offset allocation, then score each admitted witness. For every minimum, require a witness at its wire and exclude every wire up to one byte less. Prefer minimum signing mean among byte ties with deterministic enumeration; the two inherited published V0 regression ties are the stated exception. Compare unrounded caps/floors. Positive binomial summation uses a conservative 2^−340 tail allowance, with mode-relative weights at high occupancy. The checker separately evaluates the supplied high-precision Decimal closed form and checks the discrete signing-tail bracket; no value is fitted to a reference.

These are finite-family minima under one classical cost, reuse and reliability model. They are not a security proof, a general signature-size lower bound, standardized suites, a quantum claim, a fee forecast or measured timings for a new implementation. [RUNS.md](RUNS.md) gives the replay commands.
