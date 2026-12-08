# Coverage of the line-routing forest

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

**FAIL: PROVED. The 2,796-byte candidate misses the coverage allowance by at least 5.66149 bits.** Its physical coverage is more than 50.61 times the allowance. The claimed byte and compression counts are correct. The smallest tested signature with a passing **upper** bound is 2,843 bytes.

**CHECKED: Calibration.** At `L = 2^40 + 2^31 + 2^20 = 1,101,660,160,000`, `calibrate.py:8` rebuilds the local code counts, matches all 68 rows in each of four reference arrays, and gives **1506744997644522711747396022709925 / 2^224**. Its conditional log₂ is −113.784938; multiplying by the accepted gate gives −130.545471. The raw allowance is

\[
A=\frac{2^{50}}{2^{50}+1}\frac{2^{129}-64(\lfloor2^{128}/35\rfloor+1)-4}{2^{256}}.
\]

**CHECKED:** Its log₂ is **−130.544321**, or **−113.783787** conditional on acceptance. The leader clears it by **+0.001150388 bits**. Here `F/` denotes `leader-2844/submission/ShrincsGolfCandidate/F5_2871/`; see `F/Salt97/GateA.lean:56`, `F/Salt97/Margin97.lean:40`.

**CHECKED: Candidate tested.** Delete old round 10, making old 11 the terminal round 10. Uniform initial subtree index: \((\lfloor u/16\rfloor,u\bmod16)\), \(0\le u<32\). Rounds 0 and 5 use the guarded caps (5,6,7,6,7), sum 12, 1,218 words. Rounds 1–4 and 6–9 use guardless (7,8,8,4), sum 11, 240 words. Terminal uses guarded (5,7,11,14), sum 17, 510 words, eight leaves and a zero child. The last coordinate of each guarded word is its leaf guard. Field representation: polynomial basis modulo \(x^4+x+1\). See `line_model.py:15`, `F/BgsCode.lean:130`.

**PROVED: Digest and routing.** Take 37 position bits, then 16 bits matching the top-tree carry for that position. For the remaining 203-bit integer \(X\), accept \(X<kD\), where \(D=32·16^{10}·8·1218^2·240^8·510\) and \(k=3,237,064,122,166,226,601\). Decode \(X\bmod D\) least-significant radix first: initial subtree index, ten nibble edges, terminal three-bit edge, then chronological lexicographic word ranks. Each tuple has exactly \(k\) copies; the raw gate is \(g=kD/2^{219}\). Each nonterminal edge maps \((a,b)\) to \((e,ae+b)\). Distinct slopes meet once; parallel distinct lines never meet. **No fixed edge gives a bijection on subtree indices**: each \((e,y)\) has the 16 parents \((a,y-ae)\). At zero the slope disappears: \((a,b)\mapsto(0,b)\). See `line_physical.py:12`, `route_search.py:26`.

**CHECKED: Costs by integer arithmetic** (`line_model.py:44`, `F/Machine/BgsBuildOwnerProof.lean:216`). The forest has \(2·5+8·4+4=46\) digit values and five values on the subtree authentication path: **51**. With 133 chain-format and 41 Merkle-format values overall, the joint space \((35·2^{123})^{133}(35·2^{122})^{41}2^{112}\) takes 22,366 bits, **2,796 bytes**. Forest verification is \(5+2·41+8·43+44=475\); total **2,279 / ⌊4,121·2,796/5,024⌋ = 2,279 / 2,293**. Build is \(31+32·345+256(345+8·205+261)=586,047\); fixed signing is \(3,387,238-637,183+586,047=3,336,102\). Keygen stays **355,071 / 395,263**. The signing moment at scale 3,744,996 is **≤54,794.556 / 65,536**: multiply the fixed-work factor by \(pz/[1-(1-p)z]\) for each of five scans, using the accepted rational upper bound on \(z=2^{16/3744996}\) and the four WOTS rate floors (`F/Budgets.lean:218`, `F/Completeness.lean:658`).

**CHECKED:** If the separate grouped-counter packing of `packing.py:25` is also adopted, this same forest occupies **2,795 bytes** (verify cap 2,292); the coverage failure is unchanged.

**CHECKED: Physical coverage.** Margin is \(\log_2(A/P_{\rm raw})\). The table rounds only for display; `work/kill-results.txt` records exact endpoints.

| Probability bound | Conditional log₂ | Raw log₂ | Margin from this bound |
|---|---:|---:|---:|
| Lower | −108.122292 | −124.882826 | −5.661495 bits |
| Upper | −80.455550 | −97.216084 | −33.328237 bits |

**PROVED: Lower bound.** Fix the target route. For donor transition matrix \(K\), marginal probabilities of matching the target subtree index are \(p_0=1/32\), thereafter \(1/256\). First-visit masses satisfy \(h_i=p_i-\sum_{j<i}h_j K^{i-j}(t_j,t_i)\). The script bounds the subtracted terms upwards, retaining the exceptional two-step return. Poissonizing at \(2^{40}\) histories makes first-visit classes independent. Keep a donor from arrival through divergence; inclusion–exclusion allows different suppliers per digit, same-side prior digit ≥ target digit, and the guardless partner. Donors that never hit a target subtree still supply sibling blocks when every child was visited. These events increase in independent Poisson route counts, so their joint probability is at least their marginal product conditional on the primary openings. Round down and subtract \(2^{-1000}\), exceeding the probability of more than \(L\) histories. See `line_model.py:86`, `occupancy.py:57`, `F/BgsCover.lean:59`.

**PROVED: Upper bound.** Track the donors in the target subtree and the other lines through its next child. Both groups can arrive at that child. Each remaining line can hit at most one other child; with \(h\) such hits, grant every sibling block of size ≤\(h\). Larger blocks still require direct supply unless there is deeper reconstruction. Average over the next edge, bounding how many donors at its selected preimage can continue. For deeper reconstruction take a deepest unvisited reconstructed subtree: its 16 children have distinct visitors. Union-bound those assignments together with the guard suppliers, allowing overlapping witness identities. Include the binomial occupancy tail. See `line_upper.py:8`, `line_upper.py:78`; `line_physical.py:56` checks a two-level reconstruction with no opening at the root subtree.

**CHECKED: Neighbourhood.** Of 694 guard-placement and terminal shapes, 526 survived the cost screen. For the 225 maps \((e,cae+db)\), \(c,d\ne0\), the lower bound kills all 184 eleven-round and 276 twelve-round shapes; **66 twelve-round shapes remain unresolved**. All 526 fail physically for the permanent-group maps \((a+e,b+D(e))\) with linear \(D\). For 272 XOR relabelings of the shift, all 526 plus nine shortlisted cap variants missed the upper certificate. See `route_search.py:62`, `shift_screen.py:35`, `lane_bound.py:1`.

**PROVED / CHECKED: Smallest pass found.** With all twelve accepted shapes, \((a,b)\mapsto(b,e\mathbin{\rm xor}a)\) permutes the binary edge tree for each index by XOR, preserving every sibling block and the entire coverage law. The `packing.py:5` counter packing gives **2,843 bytes**, margin **+0.001150388**, verification **2,332/2,332**, fixed signing **3,387,238**, moment **≤63,750.337**, keygen **355,071**. This is a finite-search result, 11 bytes above the separate 2,832-byte claim (47 chains and 16 initial subtrees); the 2,833-byte claim switches between 8 and 16 initial subtrees. Neither claim's code is in the export (`2,832-byte claim:69`, `2,833-byte claim:19`). Reproduce with `python3 work/kill_test.py --exact --search`; no Lean was run.
