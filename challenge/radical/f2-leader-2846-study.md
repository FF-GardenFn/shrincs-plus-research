**CHECKED: 2,845 bytes:** The current signature has no unused byte. Even a perfect encoder for the signatures that the current Lean codec must round-trip needs **22,767.500699 bits**. A 2,845-byte signature has **22,760 bits**. There is also a separate obstacle: the verifier must drop from **2,334 to 2,333 compressions**.

**ESTIMATE: verifier table:** At a fixed signature size of 2,846 bytes, trimming the verifier’s WOTS table saves **10,048 program bytes**, taking **A from 156,643 to 146,595**, with no increase in the verifier’s cycle bound. A simpler fallback saves **9,200 bytes**. Neither option requires a change to the signature scheme. The sizes below are byte counts; no replacement certificate was compiled.

**CHECKED: 1. Where the signature bits go.** The wire layout and encoder and decoder give these inclusive byte offsets:

| Bytes | Bits shipped | Contents |
|---|---:|---|
| 0–2,039 | 16,320 | Low 120 bits of 136 chain nodes: 50 few-time-signature nodes and 86 WOTS nodes |
| 2,040–2,579 | 4,320 | Low 120 bits of 36 ordinary Merkle nodes: 4 few-time-signature nodes and 32 authentication nodes |
| 2,580–2,594 | 120 | Low 120 bits of the salt |
| 2,595–2,611 | 136 | Bit 120 of each of the 136 chain nodes; exactly 17 bytes |
| 2,612–2,671 | 480 | Low 96 bits of each of five authentication **quotients**, after division |
| 2,672–2,845 | 1,392 | One mixed-radix integer |
| **Total** | **22,768** | **2,846 bytes** |

**CHECKED: tail.** The exact number of values reserved by the tail is the product below. These are shared bits in one integer; rounding each line up separately gives the wrong answer.

| Tail fields | Exact factor | Bits, log₂ of factor |
|---|---|---:|
| High digits of the 136 chain nodes, 36 Merkle nodes and salt | `139^173` | 1,231.576806 |
| Salt bit 120 | `2` | 1.000000 |
| High parts of the five quotients | `43886 × 44908 × 54093 × 56611 × 1758` | 73.167826 |
| Four counter remainders | `26570 × 25965 × 21556 × 20597` | 58.087740 |
| Joint counter-quotient rank | `choose(269,4) = 213338251` | 27.668567 |
| **Product** | | **1,391.500939** |

**CHECKED.** The stated slack is therefore **0.499061 bits**. To remove a byte, the tail must fit in 1,384 bits: it needs another **7.500939 bits**, a reduction by a factor of **181.1372**. The only packing loss identified here is the split between the five low 96-bit fields and their high parts. Put `M = 139 × 2^120`. The exact quotient ranges have sizes `Q = ceil(M/D)`, for `D = 53139, 51930, 43112, 41194, 12×110558`. Packing each whole `Q`, instead of reserving `2^96 × ceil(Q/2^96)` values, saves **0.000240016 bits in total**. That gives the 22,767.500699-bit lower bound above. It applies because WireCodec.decode_encode requires recovery of **every** structurally valid signature with in-bounds counters. A typical-signature entropy estimate cannot replace that requirement. Collecting this fraction alone would touch `WireLayout`, `Wire`, and both machine quotient/tail codecs, for **zero bytes**.

**CHECKED: salt and authentication nodes.** A chain node and the salt each have `139 × 2^121` possible values; an ordinary Merkle node has `139 × 2^120`. The signer XORs its salt-search counter into an independently derived low word. This leaves no known counter bits to strip out of the salt. The security proof also charges for guessing the salt twice: foldSalt, charge_fits. The four bottom siblings are reconstructed as `q × T + label`. The top sibling is reconstructed as `(12q + b) × 110558 + messageLabel`, with the verifier trying `b = 0,…,11`. Those 12 possibilities are already omitted from the wire. There is no transmitted four-bit slot for them. The message gate already has `110558 = floor(2^27/1214)` labels at its present gate multiplier. See DigitsCarry.

**CHECKED: are the WOTS labels maximal?** Yes **at the present signing success rate**; no if the signer is allowed to search longer. Let `N` be the number of digit strings in the layer with the required sum. The parameters and exact counts of hash answers give:

| Layer | `w, L, target sum` | `T` | `Kr = floor(2^128/N)` | `Kt = floor(2^64/T)` | Mean trials for one specified label |
|---|---|---:|---:|---:|---:|
| 0 | 36, 23, 360 | 53,139 | 97,866 | 347,141,347,667,617 | 53,139.3913 |
| 1 | 43, 22, 403 | 51,930 | 95,639 | 355,223,263,502,976 | 51,930.0162 |
| 2 | 54, 21, 448 | 43,112 | 79,398 | 427,879,571,203,134 | 43,112.4812 |
| 3 | 70, 20, 506 | 41,194 | 75,867 | 447,801,720,486,224 | 41,194.1682 |

**CHECKED.** Each accepted `(rank,label)` has probability `Kr × Kt / 2^192`: the low 128 bits contribute `Kr` choices, the next word contributes `Kt`, and the last word is free. The proof requires that probability to be at most `1/(139 × 2^120)`, hence **`Kr × Kt × 139 ≤ 2^72`**. This limits the number of hash answers per pair, not `T` by itself. Holding `Kt` fixed, `floor(2^64/Kt) = T` in all four layers. More strongly, let `p = N × Kr × Kt / 2^192` be success for a specified label. For **any** way of dividing the hash answer into labels, `T′` disjoint labels each succeeding with probability at least `p` require `T′p ≤ 1`. The floors of the last column are exactly the current four `T`s.

**CHECKED.** A joint integer does work mathematically. For `X = lo128`, use `rank = X % N`, `label = (X / N) % T′`, and accept `X < N × T′`. One low-128 value per pair fits the security charge; two do not. The largest `T′` is then `Kr`. Across four layers that buys **3.524119 gross bits**, or **3.524093 bits in the actual rounded authentication fields**. But success for a specified label falls to `N/2^128`, about **54.3%** of the baseline rate. Scaling the counter ranges to restore their present search coverage consumes essentially the same bits. Using more hash words does not evade `T′p ≤ 1`. Neither the rank nor the label is a separate field on the wire. The affected proofs would start at `Digits.wotsValidAns/wotsRank/wotsPayload`, `DigitsCarry.card_wotsRankPayload/card_wotsAcceptAns`, `Completeness`, `Budgets`, and the machine `SignDigest*` and `VerifyAccRank*` routines. The current signing moment bound is already **65,110 against 65,536**.

**CHECKED: counters and the compression cap.** The four counters are `q[l] × step[l] + r[l]`, with **sum of the four `q`s at most 265**, not equal to 265. Simplex.lean ranks these tuples bijectively. Together the remainders and rank cost **85.756307 bits**. Re-evaluating the existing completeness inequality permits `Kq = 262`, saving **0.065086 bits**; 261 misses that bound. Even using a sharper sum of four geometric tails with the file’s worst bucket rejection probability, `0.606530535`, gets to 252 and saves only **0.287498 bits**. To get the byte from the simplex alone requires **70 or below**. At 70, the first layer alone exceeds the allowance at a fixed position with probability about `2^-51.22`, far above the required `2^-128`.

**CHECKED.** At 2,845 bytes the compression cap is `floor(4121 × 2845 / 5024) = 2333`. The current accepted-path bill is **1** message hash + **540** few-time-signature compressions + **4** WOTS digest hashes + **24** endpoint compressions + **36** ordinary Merkle merges + **12** top trials + **1,717** chain steps = **2,334**. The chain steps are `360 + 403 + 448 + 506`. Keeping the other work requires a target-sum total of **1,716 or less**. For example, `360 → 359` frees one compression, but changes `N`, its gates and the signing bounds; it does not free a signature bit by itself. Alternatively `12 → 11` top trials frees one compression but **costs 0.125668 wire bits**: the top high range grows from 1,758 to 1,918. See VerifyBgsIdeal and VerifyHtCost.

**ESTIMATE: signature change.** The alternative is to retry a **different authenticated position** when the WOTS counters overflow. There is a concrete arithmetic target: `Kq = 68`, `K_bf = 11` saves **7.570383 net bits**, puts the tail at **1,383.930556 bits**, and lowers verification to **2,333 compressions**. Those numbers are **CHECKED**; changing those two constants alone **does not work**. The first layer at a fixed position already overflows with probability about `2^-49.77`. The open work is to bound retries despite positions sharing upper trees, and to pay for repeated signing work. This touches `Spec.signStructF/findFtsCtrF`, `Simplex`, `DigitsCarry`, `WireLayout/Wire`, `Completeness`, `Budgets`, the security proof for signing queries, and both machine images. The study found no certificate-ready change to `S`.

**CHECKED: 2. What the 156,643 program bytes are.** The image definitions and byte-size theorems count four bytes per instruction plus the exact shipped data length.

| Image | Instructions | Code bytes | Data bytes | Total |
|---|---:|---:|---:|---:|
| Keygen | 419 | 1,676 | 0 | 1,676 |
| Sign | 2,537 | 10,148 | 2,264 | 12,412 |
| Verify | 1,821 | 7,284 | 135,271 | 142,555 |
| **Total** | **4,777** | **19,108** | **137,535** | **156,643** |

**CHECKED.** Under the score formula in the question, the current score is **190,991,983,587**. `NOTE.md`’s **190,991,985,219** is 1,632 too high; the image total agrees with `claim.json`.

**CHECKED: the verifier’s table is already folded.** `unrank_wots` at `0x22d4` calls `cumulative` at `0x2aa0`. Its entry for row `k`, column `b` is the number `F(k,b)` of strings of `k` digits whose sum is **at most** `b`. The sibling study started with 200,000 bytes of **exact-sum** counts and 27,936 bytes of split prefixes. This verifier has **no split-prefix table**. With `m = k(w−1)`, it returns zero below zero and `w^k` at or above `m`. In between it stores column `i = min(b, m−1−b)`. On the reflected side it returns **`w^k − F(k,i)`**. Folding it a second time as if the two entries were equal would return wrong ranks. See count_reflect and the row layout and lookup.

**CHECKED: physical layout.** Verifier data starts at `0xfdef90`. The first **1,232 bytes** are other constants. At `0xfdf460` are **4 × 23 × 32 = 2,944 bytes** of row descriptors. In each descriptor, `+0` is a 32-bit byte offset into the entries, `+4` the 32-bit first stored column, `+8` the 32-bit entry width in bytes, `+12` four padding bytes, and `+16/+24` the low/high 64-bit words of `w^k`. The entries start at `0xfdffe0`, are little-endian, and have no padding between entries. A **16-byte guard** follows them because the reader uses aligned 64-bit loads that can extend beyond the logical entry. Of 92 descriptor slots, 82 are live: row zero in each layer and six above the layer lengths are unread.

| Layer | Width in bytes for each live row, in order `k=1,2,…` | Stored cells | Entry bytes | With its 736-byte directory |
|---|---|---:|---:|---:|
| 0 | 1 2 2 3 4 4 5 6 6 7 7 8 9 9 10 11 11 12 13 13 14 15 | 2,768 | 23,243 | 23,979 |
| 1 | 1 2 2 3 4 4 5 6 6 7 8 9 9 10 11 11 12 13 13 14 15 | 3,123 | 26,808 | 27,544 |
| 2 | 1 2 3 3 4 5 5 6 7 8 8 9 10 10 11 12 13 13 14 15 | 3,902 | 34,831 | 35,567 |
| 3 | 1 2 3 3 4 5 6 7 7 8 9 10 10 11 12 13 13 14 15 | 4,957 | 46,197 | 46,933 |
| **Total** | | **14,750** | **131,079** | **134,023** |

**CHECKED: exactly which columns are read.** The routine visits suffix rows `k = L−1,…,1` and writes the last digit directly. With sum `s` left, it first probes `b = s − max(0,s−m)`. It then probes `s−mid` while searching the digit interval from `max(0,s−m)` up to, but excluding, `min(w,s+1)`. Across all ranks the raw columns of row `k` are exactly `max(0,V−(L−k)(w−1)) … min(V,m)`, inclusive. For the columns that need stored entries, put `a = max(0,V−(L−k)(w−1))` and `z = min(V,m−1)`. The exact **physical** interval is:

`min(a,m−1−z) … min(z,m−1−a,floor((m−1)/2))`, inclusive.

**CHECKED.** The old bound starts up to one column too early and keeps going to the row midpoint even when the target sum makes that midpoint unreachable. For example, layer 3, row 19 stores **436…655 at 15 bytes each**; it reads only **437…506**, and those entries fit in **14 bytes**. We recomputed all **14,750** shipped values from digit counts and checked the access ranges covering **21,643** attainable `(layer,k,b)` combinations, including full-row returns. Only **14,067** distinct stored cells are needed.

**CHECKED: replacement sizes.** Layer columns below are physical entry bytes; the 32-column option includes its additional group descriptors there. All options keep the existing 2,944-byte directory, 1,232-byte prefix, and 16-byte guard. The proposed `A`s include all three images.

| Layout | Layer 0 | Layer 1 | Layer 2 | Layer 3 | New `A` | Saved |
|---|---:|---:|---:|---:|---:|---:|
| Trim upper ends only; keep current widths | 22,785 | 26,029 | 32,456 | 40,609 | **147,443** | **9,200** |
| Exact ends and smallest whole-byte width per row | 22,668 | 25,878 | 32,358 | 40,451 | **146,919** | **9,724** |
| Also share rows 1 and 2 across layers | 22,580 | 25,773 | 32,225 | 40,451 | **146,593** | **10,050** |
| **Same, with two extra end-padding bytes** | 22,580 | 25,773 | 32,225 | 40,451 | **146,595** | **10,048** |
| Choose a width separately for every 32 stored columns | 21,556 | 24,446 | 30,326 | 37,187 | **139,079** | **17,564** |

**CHECKED.** Sharing works because the stored parts of rows 1 and 2 in layers 0–2 are byte-for-byte prefixes of the corresponding layer-3 rows; their descriptors can point there. The row checker does not require separate allocations. The two padding bytes in the shared-row layout keep the exclusive data end at the existing **`0xfffff7`**. Its verifier data is **125,223 bytes**, and its verifier image is **132,507 bytes**.

**CHECKED: instructions and cycles for the shared-row layout.** The routine is `cumulative`, named in AutoLayout; its actual words are in Images.lean. The directory moves to `0xfe1ba0`, the entries to `0xfe2720`. These are the two address pairs to change **inside that routine**:

| PCs | Old | Proposed replacement |
|---|---|---|
| `0x2ab8`, `0x2abc` | `lui x11,0xfdf` / `addi x11,x11,1120` | `lui x11,0xfe2` / `addi x11,x11,-1120` |
| `0x2af8`, `0x2afc` | `lui x16,0xfe0` / `addi x16,x16,-32` | `lui x16,0xfe2` / `addi x16,x16,1824` |

**CHECKED.** Keep the first-column load at `0x2ae4`, width load at `0x2ae8`, offset load at `0x2af4`, and the existing narrow and wide data readers. There are **26** places in the verifier that construct addresses in the old data region, including the two above; the other constants must move too. The loader data base becomes `0xfe16d0`, and the ordinary verifier stack frame moves from `0xfdee80` to `0xfe15c0` if it follows the loader as in the baseline. This is why the change is more than editing two loads.

**CHECKED.** The actual top-level proof arithmetic is **35,328 decode + 533,000 accepted path + 219 assembly + 1 final HALT = 568,548**. The accepted-path allowance is 126,000 for the few-time signature and 407,000 for the hypertree. That leaves **652 cycles** against 569,200, or **452** against 569,000 if the same costs were carried to 2,845 bytes. The reported sample maximum of 504,408 is not the proved bound. See VerifyGlue.refinement, VerifyAssemble, and VerifyProof. The row trims need **zero additional worst-case cycles**: moving an entry can change its alignment on a particular input, but the existing 73-cycle lookup bound already covers both cases.

**CHECKED: how the 17,564-byte alternative fits the same cycle allowance.** Split each exact row into groups of 32 columns, with one width per group. The 480 groups use **3,840 bytes** of descriptors and **109,675 bytes** of values. Store an absolute group-directory pointer at row offset `+0`; each eight-byte group descriptor holds an absolute 32-bit data pointer and a 32-bit width. Replace the 13 instructions at `0x2ae4…0x2b14` with the following, in order. This uses the same four scratch/result registers, the same **13 instructions and 16 model cycles** as the present address block, and branches to the existing wide reader.

```asm
lw    x15,4(x12)
sub   x11,x11,x15
srli  x15,x11,5
slli  x15,x15,3
lwu   x16,0(x12)
add   x15,x16,x15
lwu   x10,4(x15)
lwu   x16,0(x15)
andi  x11,x11,31
mul   x11,x11,x10
add   x11,x16,x11
addi  x16,x0,8
bltu  x16,x10,0x2b70
```

**ESTIMATE: ranking by bytes saved for proof work.**

1. **Exact row trim, shared low rows, two padding bytes: 10,048 bytes.** Change `VerifyAccHtCdfRows.lowerBound`, `firstIndex`, `lastIndex`, and `index_bounds`. The tighter caller fact is already nearly verbatim in `VerifyAccHtUnrankMath.lookup_bound` and `VerifyAccHtCdfTable.lookup_for_digit`. Re-run `checked0`–`checked3`, which feed `row_spec` and `lookup_eq_cumulative`. Budget **20–60 lines of substantive bounds work**, plus **roughly 150–300 mostly mechanical lines** for addresses, lengths, and images across the verifier. Those include `Images`, `AutoLayout`, `VerifyInputs`, `VerifyStart`, `VerifyDecodeTables`, `VerifyAccHtCdfMemory`, `CdfLookup.entry_location/address`, `Solution.algorithm_bytes`, and `claim.json`. Generated hex is excluded.
2. **Upper trim only: 9,200 bytes.** This requires the fewest changes to the bounds. Set `lastIndex` to `min(upperBound,(maximum−1)/2)`, keep `firstIndex` and every width, and shorten `index_bounds`. About **10–25 substantive lines**, plus the same kind of relocation. It also preserves the old data end. The reported clean build took 27m17s; the proposed variant still needs a full build, export, and axiom check.
3. **32-column groups: 17,564 bytes.** Best byte count checked here, but only **7,516 bytes more** than the shared-row layout. Allow **another 180–350 substantive lines**: make `size`, `entryAddress`, `entry`, `rowChecks`, and `checkEntries_spec` group-aware; prove the second descriptor load in `CdfLookup.address`; pass the selected width through `CdfRun.run`. The reflection theorem and the narrow/wide readers can be reused.

**CHECKED: 3. Other savings.** There is **no second copy of the big WOTS table in the signer**, and no kilobyte of shipped zero stack. The longest zero runs in the signer and verifier data are 68 and 97 bytes. The signer already builds its large factorial, inverse and valuation arrays in RAM. There is a real shared few-time-signature table: four shapes × five rows × 17 two-byte entries = **680 bytes per image**. A byte-for-byte comparison checked the sign and verify copies. Rebuilding the signer’s copy alone saves at most 680 bytes before generator code. A static control-flow pass also found only **164 bytes** outside the reachable instruction graph across all three images, chiefly unused `memcpy`/`memset` routines.

**CHECKED: one separate saving over 1,000 bytes.** The signer ships a **1,104-byte Pascal triangle**, at sign-data offsets `1120…2223`, address `0xfffb80`: 276 little-endian 32-bit coefficients `choose(k,j)` for `0 ≤ j ≤ k ≤ 22`. The address is `base + 4 × (k(k+1)/2 + j)`. The sign-side `cumulative` at `0x3594` reads it with `lwu x18,0(x6)` at `0x3630`; see SignHtCompleteRodata.choose and SignWotsCumulativeLoad.load. A call reads `j = 0…min(k,floor(b/w))`. Across actual calls only **187 of 276** cells are read, so just trimming unused cells saves **356 bytes**.

**ESTIMATE.** Remove the entire triangle by keeping `choose(k,j)` in `x6`: start at 1, then multiply by `k−j` and divide by `j+1` when the loop continues. **CHECKED:** this reproduces every shipped coefficient; the largest intermediate is **7,759,752**. The old row-address setup has enough instruction slots for the update: initialize `x6` at `0x35bc`, reuse `0x35dc…0x35e8` for the update, replace the load at `0x3630` with `mv x18,x6`, and redirect the continuation at `0x36b8`. With no code growth, sign data becomes **1,160 bytes**, the sign image **11,308 bytes**, and standalone **A = 155,539**. It adds no compressions or verifier cycles; the extra signer work is bounded by **50,470 cycles** over the four unrankings. The proof work is in `SignWotsCumulativeFrame.TablesAt`, `SignWotsCumulativeRun.LoopAt/loop`, `CumulativeEnter`, `CumulativeLoad`, `CumulativeStep.advance`, and `SignHtCompleteRodata/Tables`: roughly **100–250 substantive lines** plus relocation. It is a useful follow-up, but the verifier row trim buys about nine times as many bytes.
