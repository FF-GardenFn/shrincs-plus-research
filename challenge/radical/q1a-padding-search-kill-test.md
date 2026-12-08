# The 2,826-byte padding search with fixed public rewiring

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

The calculation scripts are in `q1a-work/`.

**ALIVE at 2,826 bytes with the fixed public rewiring described below.** The modified machine bounds, retry proof and security proof remain open. If “keep every physical slot” also requires every leaf to keep its original *parent path*, the verdict is **DEAD on line 2**: all three original left halves contain zero padding.

**1. PASS: 614,400 openings.** paths.py tested 256 synthetic trees of each shape, every live leaf, equally many openings from either side. The two lower layers recovered the ordered pair consumed by the next layer. At the top, \(83531^{-1}\bmod 65536=54115\), so the decoder recovered \(q_{\rm low}=54115(x-r)\bmod65536\), then the exact sibling and root. Codec.lean:85 · Scheme.lean:766

| Layer | Measured mean candidates | Measured mean extra compressions |
|---|---:|---:|
| 0: 992 live | 531.676 | 2,648.379 |
| 1: 992 live | 526.707 | 2,623.535 |
| 3: 416 live | 542.473 | 1,621.418 |

Both baseline half-roots served as candidate zero. Add 10, 10 and 6 respectively for gross joins. For fresh draws the exact mean is \(256+\sum_{i=0}^{255}65536/(65536-i)=512.499345\ldots\) candidates. At depths 5, 5 and 3, that gives **6,662.49 gross compressions**, including 1,537.50 at the top.

**2. PASS: 22,608 bits; 2,318 compressions.** The small-radix product \(P\) stays fixed: \(21216+\lceil\log_2P\rceil=22608\) bits, unrounded 22,607.206289. That is exactly **2,826 bytes**, and \(\lfloor4121·2826/5024\rfloor=2318=2322-4\). Codec.lean:176 · SchemeCounts.lean:331

There is **no adjustable pad in the accepted entry**. It hashes `wirePrfHt(layer,tree,lf,0,skSeed)`, splits the answer into two 128-bit seeds, and hashes those endpoints with the six-block `wireWotsLeaf`: two calls, seven compressions. All pads are suffixes. Scheme.lean:456 · Scheme.lean:480 · Scheme.lean:532

For 992 leaves, swap the connections of `[496,512)` and `[992,1008)`. For 416, swap `[224,256)` with `[416,448)` and `[208,224)` with `[448,464)`. Every signing leaf and hash frame keeps its number; some ancestors change. For an entirely unused subtree with ordinary root \(D\), enumerate \((D+t)\bmod M\), \(M=167·2^{120}\). This **new** rule needs no HASH to generate the candidate label. The key remains the low 128 bits of the final indexed join; its value for the same secret generally changes. Scheme.lean:512

**3. OPEN: 17,045 cycles available before edits.** The exported bound is 566,400. After BGS the components sum to \(69,252+1+337,000+11=406,264\), rounded to 406,300. After the message hash they give \(406,300+92,000+463=498,763\), rounded to 499,000. Including unpacking, control, message preparation, HASH and HALT gives **\(49,000+1+1+22+130+499,000+1=548,155<565,200\)**, including rejection. VfUnpackSigProof.lean:168 · VerifyProof.lean:251 · VerifyProof.lean:638

Four steps return **520 HASH cycles**, or 604 in the linear chain bound. With zeroed low fields and the inverse in a register, each ordinary restoration takes two shifts and OR; the top takes SUB, MUL, two shifts and OR: **14 arithmetic cycles total**, zero HASH. The changed unpacking, routing and deferred range check still need a universal machine bound.

**4. OPEN: paper moment bounds <63,403 signing and <63,584 keygen, against 65,536.** Set \(A=\sum_{0\le d<w,\ d\ne w-2}x^d\). Extracting \([x^V](A^L+Lx^{w-2}A^{L-1})\) gives **4184097878861381001060710923175456** ranks at 417 and **5551920277167164864037762667422226** at 462. The fixed-carry hit probability is \(p=100462N/2^{144}\): **2,641.351** extra mean trials across four uncapped searches, **2,641.308** conditional on four capped successes. The top signing prefix also gains one compression. WotsCode.lean:44 · Scheme.lean:426

For \(z=2^{16/B}\), let \(G(a,p)=pa/[1-(1-p)a]\). The fresh depth-\(c\) search has gross moment factor \(G(z^c,1/256)\prod_{i=0}^{255}G(z^c,1-i/65536)\). At WOTS cap \(R\), the tilted success and failure masses are \(G(z,p)(1-h^R)\) and \(h^R\), with \(h=z(1-p)\). bounds.py uses rational upper bounds at both budgets, 3,744,996 and 395,263. It recomputes the 20-rejection recurrence. Hölder with exponent 41 covers repeated identical searches: one upfront build plus two per attempt. The transfer obligation is to prove that the digest/retry schedule has the same law conditional on the structural oracle, using the fixed-target fiber counts.

Allow **32 trials per left insertion and 32,768 new right trials**; return charged failure on exhaustion. Intermediate path collisions cost less than \(4·40961(1/M+2^{-184})<2^{-100}\) per new trial. Left exhaustion is at most \(256·256^{-32}\); right exhaustion is below \((256/257)^{32768}<2^{-184}\). Union over fewer than \(2^{29}\) fixed trees covers every message. At unchanged WOTS caps the revised fresh weights are `(30313,30313,283,1)`; the rejection term is below \(2^{-172}\), combined failure below \(2^{-149}\). Modified termination below \(2^{36}\) remains to prove.

**5. OPEN: one selected target per physical site.** Frame decoding, unchanged BGS sites, fixed-target fibers and the fresh-answer bound \(m=1/M+2^{-184}\) survive. Selection preserves each marginal, but a compatible hidden pair has mass up to \(2^{16}m^2\approx2^{-238.77}\). Knowing one residue raises the other half’s point mass by **16 bits**. That is a real guessing advantage; it does not establish a 16-bit forgery advantage. The accepted proof discloses both top halves but uses independence for hidden pairs.

Rejected right roots cannot have the winning residue; discarded left duplicates can. Rejections leave cached oracle rows without creating authenticated targets. Charging \(k\) rows as targets loses \(\log_2 k\) proof bits; their actual adaptive forgery effect is unknown. Under RULES.md:123, all honest calls and repeats count toward \(Q\), across \(2^{40}\) requests. Canonical restoration adds **zero** encoding choices: each accepting compressed opening expands uniquely. There is no n1 cross-slot multiplier of 112 or 208 targets (6.81 or 7.70 bits).

**6. OPEN: 2,826 is the smallest in this grid.** On one/two/three trees, eight bits give **2,831/2,830/2,829** bytes, requiring **0/1/2** fewer verifier blocks; sixteen give **2,830/2,828/2,826**, requiring **1/3/4**. With original ancestry, one-sided eight-bit search on all three reaches **2,829**; direct sixteen-bit search already exceeds the mean budget on one tree. Lowering a forest round sum also saves compressions but changes coverage. Precomputing the verifier DP tables saves cycles only.

**7. OPEN: three new program images.** Change Params/WotsCode, Scheme/SchemeCorrect, Codec, all three Machine refinements, SchemeCounts, budgets/completeness, security and the final certificate. Security is the longest new argument. First replace the single-canonical-query overlay for **one searched pair**: include rejected inputs revisited after disclosure and bound the combined query charge against the accepted \(1/M+2^{-179}\).
