**CHECKED — 5,115 bytes is the smallest signature in the searched family that meets all five draft cost limits.** From bottom to top use three height-8 layers with 26 radix-32 chains targeting sum 483 (+81), then height 9 and height 8 with 32 radix-16 chains targeting sum 293 (+53). Use nine height-14 FORS trees, each revealing one secret. The message filter requires 13 independent digest bits to be zero. Verification costs **1,570** on every valid signature. The FORS reuse margin is **+0.784195 bits**; the lifetime signing-failure bound clears by **11.598 bits**. The smallest margin including the fixed hash width is **0 bits**.

**DERIVED —** 5,777 − 5,115 = **662 bytes saved (11.46%)**. Subtracting the costs below gives headroom of 7.615 average and 1,222 maximum verification compressions, 183,699 mean and 65,608 99th-percentile signing compressions, and 158,720 key-generation compressions. There are **zero** designs with a literal one-bit reserve on every term, and **zero** with two: a 16-byte secret or hash target has only 128 bits. Increasing the forest reserve cannot change that ceiling.

**CHECKED — costs and full parameters.** Work is in SHA-256 compressions. P99 is the smallest integer budget covering 99% of honest signatures. Means are rounded here; the search compares unrounded costs. WOTS+C is the fixed-sum one-time signature: the signer varies a counter until the digits reach their target. In the table, X and Y are respectively the radix-32 and radix-16 formats above; a prefix is the height. T is the draft’s 35-chain, radix-16 checksummed format. X₀ uses X with offset zero. The forest column gives height / tree count / filter bits. The last two rows impose the stated reserve on both *tunable* bounds: reuse and lifetime failure.

| Design | Layers, bottom first | Forest | Bytes | Verify avg / max | Sign mean | Sign P99 | Stateless keygen | Reuse margin, bits |
|---|---|---|---:|---:|---:|---:|---:|---:|
| Draft | 5 × 9T | 13/10/0 | 5,777 | 1,577.615 / 2,792 | 1,707,229 | 1,707,286 | 292,351 | +2.237718 |
| Smallest dominating | 3 × 8X, 9Y, 8Y | 14/9/13 | **5,115** | **1,570 / 1,570** | 1,523,530 | 1,641,678 | 133,631 | +0.784195 |
| Review | 3 × 8X, 2 × 9Y | 14/9/9 | 5,131 | 1,571 / 1,571 | 1,626,441 | 1,634,213 | 267,263 | +0.338979 |
| Lane B | 5 × 8X₀ | 13/10/15 | 4,987 | 2,247 / 2,247 | 1,452,197 | 1,924,727 | 215,039 | +0.180817 |
| Smallest, tunable +1 | 3 × 8X, 2 × 9Y | 14/9/10 | 5,131 | 1,571 / 1,571 | 1,628,489 | 1,643,427 | 267,263 | +1.338979 |
| Smallest, tunable +2 | 3 × 8X, 2 × 9Y | 14/9/11 | 5,131 | 1,571 / 1,571 | 1,632,585 | 1,662,197 | 267,263 | +2.338979 |

**DERIVED — checking the review.** Its wire is 17 + 16(9×15 + 42 + 3×26 + 2×32) + 5×2 = 5,131 bytes. Verification spends 4 on the message, 138 on FORS, 42 on tree joins, and 3×(323+7+1) + 2×(187+9+1) on chain steps, tips and counter checks: 1,571. The top tree costs 512×(32×16+9+1)−1 = 267,263. Lane B’s average verification premium is 2,247/1,577.615 − 1 = 42.43%.

**CHECKED — signing and security.** Counts assume a 32-byte message, empty context, cached hash prefixes, no cached trees, and omission of the unused top root. For the review, start at 1,621,803 compressions; add four per message trial and one per layer-counter trial. Independent geometric trial counts include success. The final radix-32 digit has two zero padding bits. Mean trials are 512 for the filter, 522.129 per X and 511.738 per Y. Two independent discrete calculations give the P99 above. The draft instead varies with the top checksum; its checksum digits are not uniform.

FORS reveals one secret per tree. Under independent uniform addresses and indices, a fresh target address has R prior visits, R ∼ Binomial(2⁴⁰, 2⁻ᴴ), with H the total height. The [SPHINCS+ target-subset analysis](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#informal-description-1) gives raw coverage probability 2⁻ᵍ E[(1−(1−2⁻ᵃ)ᴿ)ᵏ] for height a, count k and g independent filter bits. The filter is charged once per raw attempt. For the review the **0.338-bit claim is correct for lane B’s conservative moment bound**; direct weighting rounds to **0.339**.

| Review accounting, CHECKED unless marked | Exponent in bits | Margin over 128 | Scope / assumption |
|---|---:|---:|---|
| FORS reuse, conservative / direct | 128.337972 / 128.338979 | +0.337972 / +0.338979 | Direct ungated exponent 119.338979, plus 9 |
| Addressed chain/FORS preimage, tree join or tip binding | 128 | 0 | One prescribed 16-byte target, ideal addressed hash |
| Secret derivation / randomizer keys | 128 | 0 | Uniform secret seeds; pseudorandom derivation and message randomizer |
| WOTS+C repeat of one exposed digit string | 128 | 0 | Per fresh raw addressed hash. Filtering leaves about 119 bits of admitted strings; hitting the filter and that string costs a full target guess |
| Full message digest, DERIVED | 256 / ≥216 | +128 / ≥88 | One ideal 32-byte target / any of 2⁴⁰ prior full outputs; covered by subset accounting, no extra credit |
| X / Y counter exhaustion, lifetime | 139.671 / 143.940 | +11.671 / +15.940 | At most 3 / 2 searches per request; 65,536 attempts per search |
| Message-filter exhaustion, lifetime | 12,113,997.131 | +12,113,869.131 | At most 2³² attempts per request |
| Any exhaustion, lifetime | 139.598 | +11.598 | Sum of the three failure bounds; an honest failure, not a forgery |

The specification gives no concrete combined advantage for these roles. The minimum is a parameter screen, not an exponent for the sum of forgery advantages.

**CHECKED — address change.** No radix or height field is needed: the [stateless address](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#stateless-adrs-format) already “Specifies the layer in the SLH-DSA hypertree.” Fix the formats per key suite and separate versions if seeds can be reused. Consume the next layer’s height when splitting the tree index. But the [type table](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#adrs-types) lists `SF_WOTS_C_GRIND` as “Stateful”, and [the grind hash](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#h_grind) says “Notice we only use the first 10 bytes of `ADRS`.” Its “remaining 12 bytes are always zero padding.” Stateless WOTS payloads include “4 bytes: key pair index”. Assign a fresh stateless grind type; hash the full address including that index, the 16-byte child root and the two-byte counter. This fits one compression after the cached prefix. Retain separate chain, tip and secret-derivation roles.

**CHECKED — frontier.** Each row relaxes only the named cost. At each displayed wire size the increase shown is the least needed under the other four caps. Savings and increases are DERIVED against the unrounded draft. [Full configurations and costs](results.txt) are included.

| Cost allowed to rise | Bytes | Bytes saved | Cost at this point | Increase required |
|---|---:|---:|---:|---:|
| None | 5,115 | 662 | See dominating row | 0 |
| Max verify alone; mean sign alone; keygen alone | 5,115 each | 662 each | Same design suffices | 0; no extra bytes saved |
| Average verify, intermediate | 5,099 | 678 | 1,704 | 126.385 (8.01%) |
| Average verify, intermediate | 5,003 | 774 | 1,837 | 259.385 (16.44%) |
| Average verify, smallest | 4,971 | 806 | 2,242 | 664.385 (42.11%) |
| Signing P99, smallest | 5,067 | 710 | 1,821,287 | 114,001 (6.68%) |

**CHECKED — search scope.** The search mixes checksummed and fixed-sum chains, integer offsets and heights independently. It prunes using bytes, the cheapest possible verification, minimum tree work, address capacity and counter exhaustion. Equal lower-layer permutations cost the same once the bottom address fits; the top is tested separately. No shorter geometry survived even with optimistic offsets. [RUNS.md](RUNS.md) gives the ranges and pruning checks. The result covers fixed 16-byte values, ordinary or filtered FORS, and the proposal’s counter width. It excludes ranked encodings, linked forests, shared signatures and tree caching.

**For the maintainer.** The 5,115-byte option buys smaller signatures, cheaper routine verification and much cheaper key generation. Spending 16 more bytes on the 5,131-byte design with an 11-bit filter puts its reuse margin slightly above the draft’s, with all five costs still lower. Only the draft uses the FIPS 205 algorithms, already with custom parameters. The 128-bit classical and 64-bit quantum figures are the draft’s category targets. Fixed-sum chains draw on the [published WOTS+C/SPHINCS+C analysis](https://eprint.iacr.org/2022/778). **CONJECTURE:** its security guarantees transfer to these mixed layers, offsets, new address type and filter. The costs justify specifying and reviewing that change; neither the primitive widths nor the reuse calculation prove the combined classical or quantum target.
