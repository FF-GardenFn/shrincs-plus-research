# Other signature families under the contract

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

This study tests whether the contract permits a signature of 1,500 to 2,000 bytes.

---

**CHECKED: The search found no 1,500–2,000-byte construction.** The closest accepted result in the export is **2,853 bytes**. Combining the two pending board changes and retuning one digest sum gives **2,851 bytes**. The best construction found here that replaces the board’s few-time forest is **3,556 bytes**. The latter two are numerical designs, not new certificates. There is a **2,673-byte lower bound for a specified four-layer model** below; it is not a lower bound for all stateless hash signatures.

The searches used Python. Below, `F/` expands to `leader-2854-accepted/submission/ShrincsGolfCandidate/F5_2871/`. **CHECKED** means read from the cited source or computed; **CONJECTURE** marks a proposed construction or implementation bound; **OPEN** marks an obligation the export does not discharge.

### 1. Few-time layers

**CHECKED.** There is no contractually fixed number of “coverage bits per signature.” The bound is on a fresh **pair**, including a different signature on an old message, and \(Q\) counts all oracle **calls**, including honest and repeated calls. Work budgets count **64-byte blocks**. The board makes a particular split: binding gets approximately \(0.8\,2^{-127}\), coverage \(0.2\,2^{-127}\). Its raw message-hash gate passes with probability \(2^{-16.09395}\), so conditional coverage must be at most \(2^{-113.22797}\). Its proved upper bound is \(2^{-113.22824}\). Sources: `leader-2854-accepted/ShrincsGolf/Security.lean:64`, `leader-2854-accepted/ShrincsGolf/Oracle.lean:45`, `F/Rates.lean:18`, `F/OccComplete.lean:2178`, `F/OccComplete.lean:2269`, `accepted 2,854-byte entry:37`.

**CHECKED: comparison at the same \(2^{37}\) positions and \(2^{40}\) requests.** The table retains the board’s outer-layer costs. Bytes are the forest alone, rounded up; parentheses give the **whole** signature, packed once. \(V\) excludes the one public message-hash block. Signer work is forest construction **plus \(G\)**, the number of message-hash trials. The last column gives \(-\log_2\) of the per-raw-query coverage probability or upper bound. Replacement rows are **CONJECTURE** as full schemes.

| Forest; best parameters found in this comparison | Nodes sent | Bytes (whole) | \(V\) blocks | Signer blocks | Coverage bits; binding constraint |
|---|---:|---:|---:|---:|---|
| FORS, 13 trees of height 14, no grind | 195 | 3,122 (5,096) | 199 | 638,967 + 1 | 134.79; authentication paths |
| Ground FORS, 11 trees of height 14, 15 grind bits | 165 | 2,642 (4,615) | 168 | 540,664 + \(G\) | 129.85; signing larger trees |
| Forced fixed last FORS index: 11 live trees, 14 forced bits + 1 gate bit | 165 | 2,642 (4,615) | 168 | 540,664 + \(G\) | 129.85; omitting the fixed tree spends the same grind |
| Interleaved FORS, 16 colours, 11 index bits, 13 gate bits | 192 | 3,074 (5,048) | 207 | 98,303 + \(G\) | 129.42; worst dispersed leaves |
| Forced sibling pair in interleaved FORS, 16 colours, 12 index bits, one equal-row pair | 196 | 3,138 (5,112) | 211 | 196,607 + \(G\) | 136.57; the pair has only one independent index |
| PORS, \(2^{17}\) leaves, choose 12, octopus path, 11 gate bits | 172 | 2,754 (4,728) | 183 | 393,215 + \(G\) | 129.33; worst octopus |
| PORS, \(2^{17}\) leaves, choose 13, 4 gate bits, force at most 151 internal merges | 152 | 2,434 (4,408) | 164 | 393,215 + \(G\) | ≥130.20; signing moment pays for the shape |
| HORST, \(2^{17}\) leaves, choose 12, send all 16 crown nodes | 184 | 2,946 (4,920) | 183 | 393,215 + \(G\) | 129.33; fixed crown and lower paths |
| Flat HORS, \(2^{15}\) endpoints, choose 15, 18 gate bits | 32,768 | 524,290 (526,264) | 8,208 | 73,729 + \(G\) | 129.57; **fails** the 16 KiB admission limit |
| Nine height-10 trees with a 3-chain radix-16 OTS at each leaf, 14 gate bits | 117 | 1,876 (3,849) | 300 | 460,794 + \(G\) | ≥129.55; computing all leaf keys |
| Nine trees with 10 ordinary levels and two chain-decorated levels, radix 5, sum 6, 17 gate bits | 117 | 1,876 (3,849) | 246 | 479,226 + \(G\) | ≥129.37; signing moment |
| **Exported BGS**, 12 linked rounds, gate 1,919 | **55** | **882 (2,854)** | **445** | **580,991 + \(G\)** | **≥129.32219**; coverage and verifier both nearly exact |

**CHECKED: search arithmetic.** The parameter search covered binary heights through 19, FORS counts through 110, PORS counts through 100, and 0–18 independent gate bits, rejecting selectors that did not fit the 256-bit oracle answer. The replacement models use 129-bit secret/chain openings and 128-bit Merkle nodes. For \(k\) FORS trees of \(t=2^a\) leaves, the costs are \(k(a+1)\) nodes, \(k(a+1)+z\) verifier blocks and \(k(3t-1)+z\) build blocks, where \(z=\lceil(8+16k)/64\rceil\) hashes the roots. For the whole-size comparison the remaining deterministic signer cost is 2,881,639; the comparison retains its four retry factors and includes the top sibling bits when the replacement did not implement the board’s gate carry (`F/Spec.lean:1564`, `F/Spec.lean:1581`, `F/Budgets.lean:417`).

**CHECKED.** For FORS the calculation averages \([1-(1-1/t)^r]^k\) over \(r\sim\mathrm{Binomial}(2^{40},2^{-37})\). Substituting the mean \(r=8\) misses the expensive tail. Unconditioned PORS uses inclusion–exclusion: the term for \(j\) specified target leaves missed is \([1-2^{-37}(1-\binom{t-j}{k}/\binom tk)]^{2^{40}}\). The shape-ground PORS row instead bounds the prior union by \(rk\): a raw uniform target is covered with probability at most \(\binom{\min(t,rk)}k/\binom tk\). The calculation does **not** multiply that bound by the shape probability a second time. The shape passes on 0.000132922 of subsets; with the independent gate, the honest pass rate is 0.000008308. The shape count follows from occupied prefixes: \(x\) live parents generating \(y\) live children have \(\binom{x}{y-x}2^{2x-y}\) arrangements. An octopus with \(I\) internal merges sends \(I+1\) nodes including its openings and costs \(I+k\) verifier blocks. Shorter proofs need checked, canonical padding.

**CHECKED: what BGS is.** A subtree index records two nibbles; an edge shifts in the next nibble. There are 64 initial subtrees, then 256, reused across paths. Eleven rounds have depth four and the last has depth three. A signature opens a hash-chain state on each sibling edge; the verifier finishes that sibling chain **and** advances its own branch before merging. Rounds 5 and 11 add a secret guard. Round 0 uses caps \((5,6,8,10)\), sum 11; the nine ordinary rounds use \((5,6,6,4)\), sum 9; the guards use \((5,5,6,7,9)\), sum 11, and \((6,7,9,11)\), sum 14. That is 47 edge states, two guards and six top siblings: **50 chain-format and five Merkle-format nodes**. It is closest to interleaved, chain-decorated FORS with constant-sum openings. Its saving comes from one round authenticating the next subtree root; twelve independent FORS paths do not do that. Sources: `F/BgsCode.lean:14`, `F/OccOwner.lean:31`, `F/Spec.lean:431`, `F/Spec.lean:509`, `2,871-byte F5 base note:65`. The accepted gate is **1,919**; 1,390 in the specification header is stale.

### 2. One-time layers

**CHECKED: search.** For \(l\) chains of radix \(w\), with exactly \(v\) remaining verifier steps, the available words number \(C=[x^v](1+\cdots+x^{w-1})^l\). The coefficient was computed as an integer. A ranked 128-bit digest can accept exactly \(\min(C,2^{128})\) words for a fixed sibling label. Below, \(e=\lceil(64+129l)/512\rceil\), \(V=1+v+e\), and the signer builds a full leaf for \(lw+e\) blocks plus its digest trials. Bytes include the counter when needed, before any sibling-bit rebate. Rates are **nodes, verifier blocks per 128 raw digest bits**. The ground rows allow about 16 bits of search; that does not turn their accepted tuples into 128 bits of entropy.

| Encoding / operating point | Nodes | Bytes | \(V\) | Signer blocks | Nodes/bit, \(V\)/bit; binding constraint |
|---|---:|---:|---:|---:|---|
| Ranked fixed sum: \(l,w,v=17,145,991\) | 17 | 277 | 997 | 2,470 + \(G\) | .133, 7.789; verifier |
| Ranked fixed sum: \(21,55,449\) | 21 | 342 | 456 | 1,161 + \(G\) | .164, 3.562; 457-block allowance |
| Ranked fixed sum: \(24,38,280\) | 24 | 390 | 288 | 919 + \(G\) | .188, 2.250; 289-block allowance |
| Tiny radix: \(59,4,76\) | 59 | 955 | 92 | 251 + \(G\) | .461, .719; wire |
| Binary chains: \(116,2,55\) | 116 | 1,874 | 86 | 262 + \(G\) | .906, .672; wire |
| No grind, ranked fixed sum: \(24,69,449\) | 24 | 387 | 457 | 1,663 + 1 | .188, 3.570; rebuilding leaves |
| Ordinary Winternitz: 35 base-13 message digits, two base-25 signed checksum digits | 37 | 597 | 443 | 515 + 1 | .289, 3.461; worst checksum |
| Ground checksum: 32 base-16 digits, require remaining sum 145 | 32 | 519 | 155 | 521 + \(G\) | .250, 1.211; retries and wire |
| Paired Lamport: chosen secret and other public hash per bit | 256 | 4,112 | 194 | 577 + 1 | 2.000, 1.516; authenticating the public vector |
| Fixed-weight subset: 64 of 132; commit all endpoints | 132 | 2,120 | 99 | 298 + 1 | 1.031, .773; wire |
| Two independent \(21,55,449\) layers, sharing only their master seed | 42 | 683 | 912 | 2,322 + two \(G\) | .164, 3.562 over 256 bits; both openings remain |
| Unhashed OTS public vectors: fuse **both** 21-endpoint vectors into their parent | 42 | 681 | 461 | 2,321 + \(G\) for the pair | .328, 3.602; must send the other vector |

**CHECKED.** In the 21-chain ground row, \(\log_2 C=112.021\); per **accepted tuple bit** its rates are .187 and 4.071. An ordinary checksum sent in clear and recomputed gives no protection against advancing the chains; it must be signed or enforced by a target test. In the subset row, unselected endpoints must be supplied because the public key is just 16 bytes. Positive weighted subset sums also give antichains: searching weights 1 and 2 still needed 132 coordinates at 128 bits; the ordinary central binomial coefficient already gives the maximum antichain size. Computational subset-sum hardness is unavailable against this adversary (`leader-2854-accepted/ShrincsGolf/Security.lean:37`).

**CHECKED.** Reusing the *same chain states* across layers does not implement the two independent signatures in the table. With two radix-3 chains, openings at \((0,2)\) and \((2,0)\) disclose enough to open \((1,1)\). Likewise, dropping the endpoint hash from one side of a Merkle pair cannot make the sibling a single digest on **both** possible paths unless that digest is actually committed. **OPEN:** a joint encoding that avoids these costs and still authenticates each child used over the lifetime.

**CHECKED: best established mix.** The accepted 2,853-byte design uses \(l=(22,22,21,20)\), \(w=(43,43,53,69)\), and signed sums \((502,506,621,842)\). The remaining chain steps are \((422,418,471,518)\); the whole verifier uses exactly 2,340 blocks. Smaller radices belong in the bigger subtrees, where every leaf must be rebuilt. Larger radices belong near the top, until verification binds. The sign of this trade is \(v=l(w-1)-s\): *raising* the signed sum saves verification work. Sources: `F/Digits.lean:65`, `accepted 2,853-byte entry:19`, `accepted 2,853-byte entry:23`.

### 3. Tree shapes and the cost of stateless signing

**CHECKED: numerical models.** A binary layer with \(n\) leaves of construction cost \(c\) needs \(nc+n-1\) blocks. The signer can reuse work **within** a call; key generation cannot leave a table for the next call (`leader-2854-accepted/ShrincsGolf/Programs.lean:35`, `leader-2854-accepted/ShrincsGolf/Programs.lean:44`). The accepted signer itself rebuilds the 355,071-block top table (`F/Spec.lean:1573`). The search varied heights, chain count, radix, sum and grind, retaining choices that traded fewer bytes against fewer blocks. These are best points found within the indicated comparisons, not global optima. \(D\) is deterministic signer work; retries are additional.

| Shape, bottom to top | Nodes | Whole bytes | \(V\) | Signer \(D\) | Keygen; binding constraint |
|---|---:|---:|---:|---:|---|
| 2 binary layers, heights 27,10; cheap \(73,3,67\) keys, BGS | 238 | 3,846 | 657 | 32,078,862,718 | 244,735; **fails signing and termination** |
| 3 binary layers, 13,14,10; same cheap keys, BGS | 311 | 5,025 | 744 | 6,699,389 | 244,735; **fails signing before retries** |
| 3 WOTS layers, 11,12,10, plus 4 direct Merkle levels over cheaper few-time keys | 306 | 4,935 | 784 | 3,610,461 | 393,215; signer rebuilds 16 few-time keys |
| 4 binary layers, 10,10,9,8; 128-bit ranked digests, BGS | 178 | 2,881 | 2,354 | 3,414,140 | 360,191; wire and verifier |
| 4 incomplete binary trees, 912,912,648,256 leaves | 179 | 2,897 | 2,373 | 3,298,788 | 385,791; extra worst-case sibling |
| 4 ternary trees, six levels each | 195 | 3,154 | 2,256 | 3,427,006 | 394,024; 48 siblings |
| 4 quaternary trees, depths 5,5,5,4 | 202 | 3,265 | 2,299 | 3,461,928 | 390,570; 57 siblings; four children plus address take two blocks |
| 5 binary layers, 8,8,7,7,7, same BGS | 196 | 3,172 | 2,601 | 2,246,523 | 207,871; fifth OTS |
| 5 binary layers, 9,9,9,9,8, shape-ground PORS | 250 | 4,035 | 3,239 | 3,345,915 | 390,655; 107-node forest |
| 5 binary layers, 8,8,9,9,8, independent decorated forest of §5 | 220 | 3,556 | 2,884 | 3,201,272 | 390,911; forest size and signing moment |

**CHECKED.** The incomplete trees have \(2^{37.00563}\) positions. They smooth the work but need maximum path lengths \(10,10,10,8\); the contract does not pay the average path length. The three-layer direct row uses 16 independent trees per few-time key, seven ordinary levels plus two decorated levels, radix 3, sum 3, and 13 gate bits. Its WOTS \((l,w,v)\) are \((35,11,148),(40,8,125),(34,11,164)\). The PORS row chooses 10 of \(2^{16}\), allows 106 internal merges and uses three independent gate bits.

**CHECKED: where the bottleneck moves.** Even granting each fixed-sum layer the *entire* signing budget for grinding, it needs about 105.49 tuple bits under the board’s word-mass charge (§5). Thus \(lw\ge105.48\,\min_w w/\log_2 w>198\), even ignoring endpoint compression. Keygen cannot buy 2,048 such leaves. With a binary top of height at most 10 and total height 37, the other two layers alone cost at least \(199(2^{13}+2^{14})=4,890,624\). Shrinking the position space instead breaks the original coverage calculation. At height 23, even granting ordinary FORS the whole signer budget for its trees **and again** for its grind, the search gives at most 34.41 coverage bits: already \(2^{16}\) prior visits to a position are overwhelmingly likely. The position count is a security parameter, not just a routing field.

### 4. Can some nodes be shorter?

**CHECKED.** The board already uses different alphabets: chain nodes have 128.322 bits and Merkle nodes 127.322 bits. A chain query can incur **two** single-node charges; a Merkle query can incur one. The proof also prices hidden-input guesses, pair probes and coverage. Public address tweaks prevent one query from testing all addresses. They do not reduce the probability of hitting **one known target at its own address**. Sources: `F/Rates.lean:7`, `F/Rates.lean:18`, `F/SecAdvanceBase.lean:460`, `pending 2,852-byte radix-155 claim:39`.

| Change | Nodes | Whole bytes | \(V\) | Signer blocks | Binding constraint / status |
|---|---:|---:|---:|---:|---|
| Board: recover bits of five siblings from ground digests | 177 | 2,854 | 2,341 | 3,462,630 + retries | **CHECKED:** full values reconstructed; 49 layer bits + 16 gate bits |
| Radix 155: restrict every node by another 0.0458 bit | 177 | 2,852 | 2,339 | 3,462,630 + retries | **CHECKED** from pending note: tighter gate, moment ≈64,810 |
| Naively truncate just the 42 Merkle nodes to 96 bits | 177 | 2,689 nominal | 2,341 | same build + retries | **Fails:** single-target splice; new block cap only 2,205 |
| Naively truncate all nodes to 96 / 88 bits | 177 | 2,144 / 1,967 nominal | 2,341 | same build + retries | **Fails:** binding and caps of 1,758 / 1,613 |
| Filter two top-child hashes to prefix `00`; store 126 bits, on the 3,669-byte OTS-leaf forest variant | 227 | 3,669 | ≤2,914 | 2,936,054 + original retries + two filtered searches | **CONJECTURE:** buys two bits on the path, no whole byte |
| Delete five bits of the final sibling and try 32 completions against the PK | 220 | 3,556 | 2,884 | 3,201,272 + retries | **CONJECTURE:** buys one byte; 31 extra verifier blocks |

**CHECKED.** For an ordinary independently replaceable short parent, keep the known child, vary the transmitted sibling, and query that parent’s address. A match to the old \(b\)-bit parent preserves the rest of the signature and changes the signed pair. Its per-trial probability is \(2^{-b}\), even with perfect domain separation. This argument does **not** say every internal collision is useful. For example, two short components checked together against one independent full-width answer have to be analysed as a pair. With the board’s fields held fixed, 2,000 bytes would require averaging **89.52 bits per node**; 1,500 would require **66.92**. The measured radix and carry savings are on a different scale (`accepted 2,854-byte entry:15`, `pending 2,852-byte radix-155 claim:41`, `pending 2,852-byte dense-label claim:24`).

**CONJECTURE: an actual short alphabet, as distinct from short transmission.** For just the two children below the public root, take the **first** addressed nonce whose 128-bit hash starts `00`. A replacement subtree must match the full `00 || target` in a raw query. Cap each search at 319: \(2(3/4)^{319}<2^{-131.39}\). The signer and keygen moment estimates become 28,193 and 8,964; the verifier cap there is 3,009 blocks. **OPEN:** extend the binding proof, for example by disclosing those two short targets from the start. For the last-sibling enumeration, different projected signatures have disjoint sets of completions, but the reduction must account for every final trial without silently running an extra uncharged verifier. Neither mechanism licenses 96-bit ordinary chain steps.

### 5. Best combinations and verdict

| Combination and status | Nodes | Bytes | Verifier blocks / cap | Signer blocks; moment upper bound | Keygen blocks; verifier cycles |
|---|---:|---:|---:|---|---|
| **CHECKED**, full accepted source | 177 | 2,854 | 2,341 / 2,341 | 3,462,630 + five searches; 62,023 | 355,071; certified ≤570,800 |
| **CHECKED**, best accepted in the notes | 177 | **2,853** | 2,340 / 2,340 | same deterministic work; recomputed ≤62,377 | 355,071; reported certified ≤570,600 |
| **CONJECTURE**, combined board changes | 177 | **2,851** | 2,338 / 2,338 | same deterministic work; ≤64,930 | 355,071; must prove ≤570,200 |
| **CONJECTURE**, best independent forest found | 220 | **3,556** | 2,884 / 2,916 | 3,201,272 + six searches; ≤62,574 | 390,911; must prove ≤711,200 |

**CHECKED: contract and accepted results.** The keygen/sign moment limits are both 65,536, with exponents \(16N/395263\) and \(16N/3744996\). Completeness is over **all \(2^{256}\) messages for each key under the same oracle**; failure allowance \(2^{-128}\). Both verifier limits apply even on rejection. Each image must be below \(2^{20}\) bytes and every run below \(2^{36}\) cycles. The public key is 16 bytes. See `leader-2854-accepted/ShrincsGolf/Parameters.lean:14`, `leader-2854-accepted/ShrincsGolf/Statements.lean:21`, `leader-2854-accepted/ShrincsGolf/Statements.lean:60`, `leader-2854-accepted/verifier/Challenge.lean.in:13`. The 2,854-byte certificate export is `leader-2854-accepted/submission/Solution.lean:25`; its 355,071 keygen **blocks** are 353,791 **calls** (`F/Spec.lean:1564`). The 2,853-byte caps are \((5·2^{20},5·2^{20},2^{22},2^{22})\), with the sums in §2; its acceptance and failure figures are in `accepted 2,853-byte entry:23` and `accepted 2,853-byte entry:32`. Acceptance versus pending status is from `study input:23`.

**CHECKED arithmetic / CONJECTURE implementation: 2,851 bytes.** Keep the §1 BGS caps, \(2^{37}\) positions, 129-bit folded salt, \(2^{25}\) salt trials, heights \((10,10,9,8)\) and the accepted chain counts/radices. Use gate **1,671**, radix-155 nodes, four 15-bit ranked labels, the 16-bit top carry, signed sums **\((507,508,624,834)\)** and counter caps **\((22,22,17,13)2^{18}\)**. The exact range sizes require 22,804.581 bits: \(135(121+\log_2 155)+42(120+\log_2 155)+129+\sum\log_2(\mathrm{cap})-60-16\). The extra signed-sum step matters: the two pending images individually use **2,339** blocks, which would fail at 2,851 bytes.

**CHECKED.** Here the raw coverage bound is \(2^{-129.52184}\), below the radix-155 share of about \(2^{-129.52124}\); the two shares sum to \(2^{-127}\). Keygen moment is 21,219 rounded up. The signing bound uses \(a=2^{16/3744996}\) and the geometric upper factor \(pa/[1-(1-p)a]\) for each capped search. With the deterministic build this gives 64,930 rounded up. The individual failure exponents exceed \(602,171,169,151,141\), enough after the union over messages and the four sets of layer addresses (`F/Completeness.lean:825`). **OPEN:** the combined images and certificate. The separate bounds for unpacking, forest verification, hypertree verification and message decoding sum to 524,000 cycles, leaving 46,200 for the wrapper and changes; this is a numerical fit, not a universal cycle theorem for the combination. Sources: `pending 2,852-byte radix-155 claim:64`, `pending 2,852-byte radix-155 claim:93`, `pending 2,852-byte dense-label claim:73`, `pending 2,852-byte dense-label claim:149`, `F/Machine/BgsVerifyProof.lean:2571`, `F/Machine/DecodeHMsgProof.lean:1233`.

**CHECKED arithmetic / CONJECTURE construction: 3,556 bytes.** Use \(2^{42}\) positions, six independent trees, each with nine ordinary upper levels and three lower levels with chains on both edges and a secret leaf guard. The four digits have radix 8 and sum 14: 344 words. Use a 17-bit gate and \(2^{26}\) trials of a 129-bit folded salt. For \(r\) signatures at the position, one tree’s conditional coverage is at most
\[
1-(1-2^{-12})^r-r2^{-12}(1-2^{-9})^{r-1}(1-1/344).
\]
A target needs a prior visit to its leaf; if its subtree with that nine-bit index was visited just once, it also needs the exact word. This bound gives away all digit protection on repeat visits to the same subtree. Raising it to the sixth power, averaging over the binomial occupancy, then applying the raw gate gives **\(2^{-129.9531}\)**. The forest sends 78 nodes and uses 291 verifier blocks including message hashing.

**CHECKED.** From bottom to top use heights \((8,8,9,9,8)\), 20 chains at every layer, radices \((78,78,71,71,76)\), remaining steps \((488,488,508,508,493)\), 15-bit sibling labels, and \(2^{23}\) counter trials per layer. Use 129-bit chain states, 128-bit Merkle nodes, full child-root inputs to the layer digest, and a 128-bit public root. The wire is 28,453 bits before deleting five final-sibling bits; afterwards it is exactly **28,448 bits**. Keygen moment is ≤58,003; signer moment ≤62,574. The all-message failure union is below \(2^{-142.9}\) in the independent search model. Verification spends 374,920 cycles on hashing, leaving **336,280** ordinary cycles. A proposed loop allowance of 68 ordinary cycles/block, 96/node, 320/OTS digit and 25,000 fixed gives **649,152 total**; the three distinct rank tables need 501,312 bytes per relevant image. A 420-cycle allowance per build block or grind trial plus ten million fixed gives signing below 47.2 billion cycles. **OPEN:** instruction counts and admission for actual images, and the adaptive strong-unforgeability proof covering hidden chain inputs, salt prequeries, alternate counters, canonical decoding and final completion trials. The occupancy calculation alone is not that proof (`F/SecCoverage.lean:17`, `F/SecCoverage.lean:187`, `F/SecFinish.lean:1965`).

**CHECKED: what stops 2,000 bytes.** There are two distinct obstructions.

- **Ordinary binary FORS:** matching a whole old position-and-index tuple already suffices to reuse its openings on a fresh message. With \(2^{40}\) prior draws from \(2^{H+ka}\) tuples, the raw match probability before grinding is \(1-(1-2^{-(H+ka)})^{2^{40}}\). In the sparse regime this needs about **167 bits from \(H+ka+g\)** for a 127-bit per-query charge. Even Jensen’s loose bound gives the signer only \(\log_2 3744996=21.84\) grind bits for a reliable fresh search. Ordinary FORS then needs about **145 position and path bits**, each costing a binary sibling, before its secrets or any WOTS signature. Pruning and BGS change this accounting; they cannot be evaluated by simply erasing those siblings.
- **The board’s 55-node forest plus four fixed-sum layers:** grant nodes a price of only 127 bits, five free 16-bit carries, no salt or counter cost, and all signer work to **each** layer. At 2,000 bytes there is room for 34 chain states after the 55 forest nodes and 37 siblings. Some layer has at most eight chains. Even giving that layer **all 1,640 verifier blocks**, its fixed-sum code contains at most \(\binom{1640+7}{7}\), only **62.48 bits**. Reliable grinding at the board’s per-word mass requires **105.49 bits** even under the generous signer allowance. Optimizing integer chain counts and step sums under these same relaxations gives the **2,673-byte floor**: 77 chains split \(19,19,19,20\), with 2,135 verifier blocks including forest and paths. At 1,500 bytes the whole verifier gets only 1,230 blocks.

**OPEN: the general contract.** The closest numerical point is **851 bytes above 2,000**. The searches rule out reaching the target by ordinary FORS paths, by repartitioning the board’s four fixed-sum signatures, or by shortening independently spliceable hashes. They do not rule out an authenticator in which one transmitted value safely does more than one of those jobs.
