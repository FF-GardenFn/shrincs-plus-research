**At the original signing mean and 2,792-compression ceiling, the smallest stock signature found was 5,777 bytes.** CHECKED: with both verifier limits, a checksum-free one-time signature and a message filter reach **4,987 bytes**. That captures **790 of the 2,974 bytes** separating the proposal from the board (26.6%). A linked forest reaches **3,638 bytes** on the same cost screen: **2,139 bytes saved** (71.9%), **835 bytes still to go**. With only the absolute verifier cap it reaches **3,318 bytes**. Those forest savings are conditional on newer security accounting. No result here establishes 2,803 bytes at the proposal’s costs and security. The specification’s “about 15%” is an **ESTIMATED** comparison; the priced checksum-free combination saves 13.7%.

**Calibration (CHECKED).** One compression processes one SHA-256 block. Counts include the path indicator, randomizer and binding to the other public root. The message is 32 bytes with empty context. The public-seed and keyed-hash midstates are available; no tree is cached across signatures.

| Item | Reproduction from the stateless parameters |
|:--|:--|
| Wire | 1 + 16 + 16[10(13+1) + 5(35+9)] = **5,777 B** |
| Verify | Message hash 4; few-time forest (FORS) 140+3; five layers of 9 tree joins, 10 tip compressions and 45–510 chain steps: **467–2,792**. The checksum constrains the extrema. |
| Sign | Randomizer 3 + message hash 4 + FORS 245,753 + 5 × 292,351 − (9 + 10 + 267.122905) = **1,707,228.877**, rounding to **1,707,229**. Omit the unused top root. |
| Stateless keygen | A full top tree: 512(35 × 16 + 10) + 511 = **292,351**. Adding the depth-five stateful tree reproduces the published composite **309,054**. |
| Security | At 2⁴⁰ requests, a fresh address has visits R ~ Binomial(2⁴⁰, 2⁻⁴⁵). SPHINCS+ interleaved target-subset resilience gives E[(1−(1−2⁻¹³)ᴿ)¹⁰] ≈ `2^(-130.238)`. The 16-byte output caps the classical target at **128 bits**; **64 quantum bits** is the specification’s category target, not a quantum proof from this calculation. |

**Reading the grids.** Each cell is **bytes / maximum verification / mean signing / stateless keygen**, then parameters. All grid arithmetic is **CHECKED**; subtree search work is **ESTIMATED**. Means round only for display. The limits are alternatives; keygen is reported, not capped. CHECKED: 2,792/5,777 = 0.483295828. At 1× the stock minimum is **6,193** with both literal limits, **5,777** with the actual proposal ratio. Also imposing the original keygen ceiling keeps stock at **5,777** even at 4× with the actual ratio and absolute cap. Both **4,987** and **3,638** meet that keygen ceiling.

A tree entry is layers × height, or layers : total height : top height for a balanced mix of two heights. Tᵇ (printed T4, etc.) is a checksummed one-time signature with radix 2ᵇ. Cᵇ replaces the checksum with a two-byte counter: hash the child root and counter until the digit sum hits its target. “+offset” raises that target from its centre. FORS parameters are tree height / count / message filter bits. A filter requires that many zero bits; the signer varies the transmitted randomizer, paying for each trial. Verification tests it once.

**SLH-DSA algorithms; custom parameters (all winners use T4).**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,777** / 2,792 / 1,707,229 / 292,351<br>5×9 · T4 · 13/10/0 | **5,457** / 2,287 / 3,321,565 / 584,703<br>4×10 · T4 · 15/10/0 | **5,137** / 2,267 / 6,250,206 / 1,169,407<br>4×11 · T4 · 16/8/0 |
| 0.483/B | **5,825** / 2,796 / 1,596,637 / 292,351<br>5×9 · T4 · 12/11/0 | **5,457** / 2,287 / 3,321,565 / 584,703<br>4×10 · T4 · 15/10/0 | **5,137** / 2,267 / 6,250,206 / 1,169,407<br>4×11 · T4 · 16/8/0 |
| 0.82/B | **5,777** / 2,792 / 1,707,229 / 292,351<br>5×9 · T4 · 13/10/0 | **5,457** / 2,287 / 3,321,565 / 584,703<br>4×10 · T4 · 15/10/0 | **5,137** / 2,267 / 6,250,206 / 1,169,407<br>4×11 · T4 · 16/8/0 |

**Checksummed extension: also allow a final digit padded with zeros, as in SHRINCS.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,777** / 2,792 / 1,707,229 / 292,351<br>5×9 · T4 · 13/10/0 | **5,457** / 2,287 / 3,321,565 / 584,703<br>4×10 · T4 · 15/10/0 | **5,137** / 2,267 / 6,250,206 / 1,169,407<br>4×11 · T4 · 16/8/0 |
| 0.483/B | **5,825** / 2,796 / 1,596,637 / 292,351<br>5×9 · T4 · 12/11/0 | **5,457** / 2,287 / 3,321,565 / 584,703<br>4×10 · T4 · 15/10/0 | **5,137** / 2,267 / 6,250,206 / 1,169,407<br>4×11 · T4 · 16/8/0 |
| 0.82/B | **5,537** / 4,438 / 1,698,612 / 231,679<br>5×8 · T5 · 14/11/0 | **5,441** / 4,432 / 2,359,344 / 463,359<br>5×9 · T5 · 10/14/0 | **4,897** / 3,580 / 5,475,892 / 926,719<br>4×10 · T5 · 16/9/0 |

**Checksummed signature with filtered FORS.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,553** / 2,778 / 1,686,746 / 292,351<br>5×9 · T4 · 13/9/10 | **5,057** / 2,262 / 3,305,178 / 584,703<br>4×10 · T4 · 14/9/17 | **4,865** / 2,250 / 6,184,667 / 1,169,407<br>4×11 · T4 · 16/7/15 |
| 0.483/B | **5,825** / 2,796 / 1,501,415 / 292,351<br>5×9 · T4 · 10/13/2 | **5,057** / 2,262 / 3,305,178 / 584,703<br>4×10 · T4 · 14/9/17 | **4,865** / 2,250 / 6,184,667 / 1,169,407<br>4×11 · T4 · 16/7/15 |
| 0.82/B | **5,553** / 2,778 / 1,686,746 / 292,351<br>5×9 · T4 · 13/9/10 | **5,057** / 2,262 / 3,305,178 / 584,703<br>4×10 · T4 · 14/9/17 | **4,865** / 2,250 / 6,184,667 / 1,169,407<br>4×11 · T4 · 16/7/15 |

**WOTS+C, the named checksum-free technique, with ordinary FORS.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,387** / 2,273 / 1,616,041 / 215,039<br>5×8 · C5 · 14/11/0 | **5,067** / 2,252 / 2,396,328 / 430,079<br>5×9 · C5 · 13/10/0 | **4,633** / 2,779 / 6,779,369 / 1,448,959<br>4×10 · C6+64 · 15/10/0 |
| 0.483/B | **5,387** / 2,273 / 1,616,041 / 215,039<br>5×8 · C5 · 14/11/0 | **5,067** / 2,252 / 2,396,328 / 430,079<br>5×9 · C5 · 13/10/0 | **4,777** / 1,848 / 5,210,163 / 860,159<br>4×10 · C5 · 16/9/0 |
| 0.82/B | **5,213** / 4,273 / 1,578,930 / 181,119<br>6×7 · C6+28 · 14/10/0 | **4,987** / 3,742 / 2,794,613 / 362,239<br>5×8 · C6 · 15/10/0 | **4,633** / 3,035 / 6,779,034 / 1,448,959<br>4×10 · C6 · 15/10/0 |

**SPHINCS+C-style combination: WOTS+C and filtered FORS.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **4,987** / 2,247 / 1,452,197 / 215,039<br>5×8 · C5 · 13/10/15 | **4,747** / 2,232 / 2,609,318 / 430,079<br>5×9 · C5 · 14/8/14 | **4,233** / 2,786 / 6,762,904 / 1,448,959<br>4×10 · C6+56 · 14/9/17 |
| 0.483/B | **4,987** / 2,247 / 1,452,197 / 215,039<br>5×8 · C5 · 13/10/15 | **4,747** / 2,232 / 2,609,318 / 430,079<br>5×9 · C5 · 14/8/14 | **4,489** / 1,830 / 4,407,343 / 860,159<br>4×10 · C5 · 14/9/17 |
| 0.82/B | **4,973** / 4,066 / 1,532,137 / 181,119<br>6×7 · C6+60 · 14/9/9 | **4,587** / 3,717 / 2,778,226 / 362,239<br>5×8 · C6 · 14/9/17 | **4,233** / 3,010 / 6,762,647 / 1,448,959<br>4×10 · C6 · 14/9/17 |

**Named PORS+FP.** The specification cites a paper but supplies no opening algorithm, distribution of proof lengths or cost ledger for that variant. The local PORS study prices a different construction.

| Verification ceiling | 1× | 2× | 4× |
|:--|:--|:--|:--|
| All three | not priced | not priced | not priced |

The comparator below opens a subset in one tree and shares its authentication paths. P means height / subset size / maximum internal joins / independent filter bits. Short openings have checked zero fill. The reuse bound gives away all previously exposed leaves; it takes no second security credit for selecting short proofs.

**Shape-filtered PORS with checksummed signatures; comparator, not PORS+FP.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,281** / 2,768 / 1,677,688 / 292,351<br>5×9 · T4 · P15/11/108/3 | **4,881** / 2,258 / 3,176,049 / 584,703<br>4×10 · T4 · P17/11/123/0 | **4,641** / 2,241 / 6,719,752 / 1,169,407<br>4×11 · T4 · P17/9/104/5 |
| 0.483/B | **5,553** / 2,303 / 1,662,361 / 292,351<br>4×9 · T4 · P17/14/169/6 | **4,881** / 2,258 / 3,176,049 / 584,703<br>4×10 · T4 · P17/11/123/0 | **4,641** / 2,241 / 6,719,752 / 1,169,407<br>4×11 · T4 · P17/9/104/5 |
| 0.82/B | **5,281** / 2,768 / 1,677,688 / 292,351<br>5×9 · T4 · P15/11/108/3 | **4,881** / 2,258 / 3,176,049 / 584,703<br>4×10 · T4 · P17/11/123/0 | **4,641** / 2,241 / 6,719,752 / 1,169,407<br>4×11 · T4 · P17/9/104/5 |

R or G gives chain count / radix / remaining steps. R decodes a child root’s integer rank into a unique fixed-sum digit tuple. G tries counters until a rank fits; the accepted digest also supplies low bits of a sibling (a *dense label*). Counters are packed in their actual ranges. The round forest links small trees with chains on their edges. Its g is the message filter width; s counts sites where unused leaves let both half-roots agree on a byte.

**Fixed-sum ranks without a counter; ordinary FORS.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,345** / 2,656 / 1,680,650 / 277,247<br>5×8 · R25/43/481 · 13/12/0 | **4,945** / 2,741 / 3,411,445 / 655,359<br>5×9 · R24/53/502 · 12/11/0 | **4,641** / 2,356 / 6,815,192 / 1,261,567<br>4×10 · R24/51/532 · 16/9/0 |
| 0.483/B | **5,361** / 2,537 / 1,577,505 / 283,647<br>5×8 · R25/44/457 · 12/13/0 | **4,977** / 2,397 / 3,209,785 / 592,895<br>5×9 · R25/46/434 · 13/10/0 | **4,705** / 2,152 / 6,204,939 / 1,108,991<br>4×10 · R25/43/481 · 16/9/0 |
| 0.82/B | **5,265** / 4,314 / 1,559,110 / 214,911<br>6×7 · R22/76/679 · 13/11/0 | **4,897** / 2,887 / 3,399,127 / 630,783<br>5×9 · R24/51/532 · 13/10/0 | **4,641** / 2,356 / 6,815,192 / 1,261,567<br>4×10 · R24/51/532 · 16/9/0 |

**Ranked chains with optional grinding, dense labels and packing; ordinary FORS.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **5,110** / 2,551 / 1,680,660 / 260,863<br>5×8 · G22/46/460 · 13/12/0 | **4,662** / 2,692 / 3,386,108 / 562,687<br>5×9 · G21/52/493 · 13/10/0 | **4,453** / 2,200 / 6,532,401 / 1,125,375<br>4×10 · G21/52/493 · 16/9/0 |
| 0.483/B | **5,126** / 2,417 / 1,705,755 / 243,967<br>5×8 · G22/43/433 · 12/13/0 | **4,742** / 2,262 / 3,066,958 / 499,199<br>5×9 · G22/44/407 · 13/10/0 | **4,453** / 2,112 / 6,616,425 / 1,146,879<br>4×10 · G21/53/471 · 16/9/0 |
| 0.82/B | **5,015** / 3,943 / 1,653,997 / 177,535<br>6×7 · G20/69/617 · 14/10/0 | **4,662** / 2,692 / 3,386,108 / 562,687<br>5×9 · G21/52/493 · 13/10/0 | **4,422** / 3,612 / 6,618,953 / 1,016,831<br>5×9 · G18/110/678 · 13/10/0 |

**Linked round forest; choice of one-time signatures. Cost projection.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **3,318** / 2,574 / 1,660,275 / 115,839<br>5:37:7 · G23/39/393 · g15 | **2,949** / 2,041 / 3,225,661 / 439,807<br>4:37:9 · G23/37/360 · g15 | **2,693** / 2,789 / 6,094,048 / 859,647<br>4:37:9 · G19/88/548 · g15 |
| 0.483/B | **3,638** / 1,754 / 1,634,227 / 77,183<br>5:37:7 · G27/22/228 · g15 | **3,141** / 1,513 / 2,963,451 / 390,143<br>4:37:9 · G26/29/228 · g15 | **3,077** / 1,485 / 6,813,455 / 388,095<br>4:37:9 · G25/30/221 · g15 |
| 0.82/B | **3,318** / 2,574 / 1,660,275 / 115,839<br>5:37:7 · G23/39/393 · g15 | **2,949** / 2,041 / 3,225,661 / 439,807<br>4:37:9 · G23/37/360 · g15 | **2,821** / 2,281 / 4,558,622 / 551,935<br>4:37:9 · G21/51/421 · g15 |

**Linked rounds with subtree searches required. Cost projection; keygen is a mean.**

| Verification ceiling | 1× signing | 2× signing | 4× signing |
|:--|:--|:--|:--|
| 2,792 | **3,331** / 2,575 / 1,655,171 / 116,349<br>5:38:7 · G23/39/393 · g11/s3 | **3,026** / 1,974 / 3,218,016 / 385,533<br>4:38:9 · G24/31/343 · g11/s3 | **2,708** / 2,790 / 6,825,744 / 860,157<br>4:38:9 · G19/88/548 · g9/s1 |
| 0.483/B | **3,651** / 1,755 / 1,590,303 / 77,693<br>5:38:7 · G27/22/228 · g11/s3 | **3,154** / 1,514 / 3,232,488 / 390,653<br>4:38:9 · G26/29/228 · g11/s3 | **3,106** / 1,499 / 5,913,460 / 606,205<br>4:39:9 · G25/47/224 · g5/s3 |
| 0.82/B | **3,331** / 2,575 / 1,655,171 / 116,349<br>5:38:7 · G23/39/393 · g11/s3 | **3,026** / 1,974 / 3,218,016 / 385,533<br>4:38:9 · G24/31/343 · g11/s3 | **2,834** / 2,322 / 4,934,005 / 541,693<br>4:38:9 · G21/50/431 · g11/s3 |

**Actual board entry and twice-hashed short nodes, at proposal security.** CHECKED: the 2,803-byte entry has a reported maximum of 2,299 and keygen of 394,955 in its block oracle. Literal per-byte caps allow 1,353 and 2,298; the board’s exact rate allows 2,299. Its 3,744,996 signing budget bounds an exponential moment, not a measured mean. Its classical forgery allowance is Q/2¹²⁷ for Q oracle calls. The entry’s frames, signing mean and a category-1 analysis of shorter labels are unavailable. The unfinished 2,822-byte design’s 2,314 verifier blocks become 4,608 if its complete frames are fed literally to padded SHA-256. Its family floor does not transfer.

| Verification ceiling | 1× | 2× | 4× |
|:--|:--|:--|:--|
| All three | not priced | not priced | not priced |

**Single changes, in order of practical priority.** Matched comparisons keep the original five height-nine layers, unless the row names another control. Δ is new minus old; a negative signing cost saves work. “B/100k” is bytes saved per 100,000 *added* signing compressions. New verifier logic is listed separately: a decoder can add no hashes and still cost consensus code and cycles. These gains cannot be added across controls.

| Priority and control | B saved | Δ mean sign | B/100k | Δ max verify | Added verifier work |
|:--|--:|--:|--:|--:|:--|
| 1. WOTS+C at radix 16 | 230 | −125,083 | saves work | −1,350 | One counter hash and sum test per layer; the stateful path already uses this rule. |
| 2. Filter 10 digest bits; remove one height-13 FORS tree | 224 | −20,483 | saves work | −14 | One bit-mask test. Alone this example misses the strict rate. |
| 3. Dense labels, given a ground rank | 9 | 0 | no added hashes | 0 | Splice 15 bits per layer. On the supplied F5 control, widening *existing* labels saves only 9 **bits**, or 1 wire byte; its decoder budgets up to 18,694 extra cycles over four layers. |
| 4. Pack those same counter ranges | 1 | 0 | no added hashes | 0 | Divide and range-check. No gain from repacking already full-width binary fields. |
| 5. Direct rank at radix 16: 35→34 chains | 80 | −43,463 | saves work | −1,500 | New bounded-tuple decoder; hard to justify for this gain alone. |
| 6. Filter shared PORS paths: 136→108 joins | 448 | +117,881 | 380 | −28 | Proof-shape count, traversal and canonical fill. |
| 7. Replace FORS by linked rounds | 1,376 | +391,430 | 352 | +385 | Largest single saving; 3.57 bytes per extra verifier compression, plus round routing, digit decoding and guards. |
| 8. Grind ranks: 27→24 radix-32 chains | 225 | +79,103 | 284 | −445 | Rank validity check and counter; before carrying sibling bits. |
| 9. Widen direct ranks: radix 16→25 | 400 | +460,675 | 87 | +625 | Same decoder concept; longer chains in every rebuilt leaf. |
| 10. Search one unused subtree, halves already built | 1 | +510 | 196 | 0 | Recover the other half’s byte; +510 mean top keygen. ESTIMATED. No grid cell improves over unsearched rounds. |
| 11. Hash twice at heights seven and eight | 0 | +28 | 0 | +10 | Keep 128 bits. If both heights lose a bit, **1 B** packs out, but security is CONJECTURE. The board’s 37 such bits are only 4.625 bytes of fields. |

For verifier simplicity, a digest mask comes first, then the counter and sum test. Rank tables and round routing are the expensive additions. For bytes per added signing compression, the shared-path filter leads the linked rounds; the rounds win on total bytes saved.

**What the search establishes.** CHECKED means the scripts reproduce a cost or bound under its stated assumptions. These are smallest *found*, not lower bounds. We searched equal layer heights for SLH-style designs and balanced heights for rounds; all layers share one chain format. The finite ranges are in [RUNS.md](RUNS.md). No discretionary padding or challenge keygen, cycle or signing-tail limit was imposed. Bounded searches can fail; the stock stateless path has no such failure.

Only the stock algorithm inherits the SLH-DSA analysis, and its parameters are still custom. Its hardware needs parameter support. WOTS+C has published analysis; this stateless adaptation is no longer FIPS 205. FORS rows assume pseudorandom independent selections and addressed-hash binding. The search bounds coverage by E[Rᵏ]/2ᵃᵏ. Filtered rows also assume fresh digest trials. Fixed sums prevent one word from dominating another; that alone is not a security proof. The round calculation checks the supplied coverage recurrence at the actual live population. **CONJECTURE:** adaptive binding and quantum security transfer to the research designs. Neither the recurrence nor the board certificate establishes that transfer.
