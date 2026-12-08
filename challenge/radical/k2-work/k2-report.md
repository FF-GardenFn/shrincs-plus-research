# Linking in the few-time forest

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

**PROVED: Verdict.** No tested linking reaches 2,799 bytes at the inherited gate. For the 2,844 entry’s codes, memory-two De Bruijn is a local optimum: of 4,096 ways to update two nibbles, 4,094 give *more physical coverage* than the accepted upper bound, and the other two differ only by a renaming of terminal subtree indices. Across 56,027 smaller layouts the security exponent is at most 108.83 bits; across six additional line and expander layouts it is at most 112.125. The requirement is 113.783787 bits. This is a finite exclusion, not a global optimum over graphs. Schedule comparison · Catalogue · Other maps

**CHECKED: Calibration.** Write \(I=-\log_2 P(\text{physically covered}\mid\text{gate accepts})\); larger is better. At \(L=2^{40}+2^{31}+2^{20}\), all four 68-row arrays matched. The conditional bound was exactly \(1506744997644522711747396022709925/2^{224}\), giving \(I=113.784937594\). Multiplication by \(g=9.00692881058\times10^{-6}\) gives raw log₂ probability −130.545470904. The allowance is
\[
A=\frac{2^{50}}{2^{50}+1}\frac{2^{129}-64(\lfloor2^{128}/35\rfloor+1)-4}{2^{256}},
\]
or −130.544320516 in log₂ units: **+0.001150388 bits** of slack. Calculation · Reserve

**CHECKED: Where 37.172476 bits go.** Start with \(M=2^{52}375\cdot240^9\cdot1218\cdot510\). Each line enables one more way to cover; differences telescope. Interactions are assigned to the rule enabled later. Row counts · Numerical intervals

| Rule enabled | Bits lost | Remaining bits |
|---|---:|---:|
| Opening-pattern count | Not applicable | 150.957414 |
| One complete replay among the position’s donors | 3.002816 | 147.954598 |
| Switch donors between rounds; still require an exact match on subtree index, edge and whole word | 0.525187 | 147.429411 |
| At the exact edge, different donors may match different digits by equality | 0.048611 | 147.380799 |
| At that edge, each supplied digit may dominate its target | **16.431339** | 130.949461 |
| Other edges in the same subtree supply shared prefixes and their divergent sibling; withhold guardless partners | **14.220202** | 116.729259 |
| Admit the partner leaf in the same subtree in guardless rounds | 1.637220 | 115.092039 |
| Other subtrees supply the singleton sibling child | 1.208707 | 113.883332 |
| Visits fill larger sibling blocks | 0.093785 | 113.789547 |
| Local cutoff/rounding; recursive-reconstruction reserve; occupancy-tail reserve | 0.000100 + 0.004308 + 0.000202 | **113.784938** |

**PROVED / CHECKED: Interpretation.** Dominance is the largest loss in this ordering. It is a chain-code rule; routing determines how many donors can use it. With one donor, dominance on a fixed-sum word forces equality. With two, their coordinatewise maximum need not be a word: **two donors following the entire target route** already give probability at least \(2^{-132.912579}\), for *any* linking of these codes. Thus about 15.04 bits below replay cannot be recovered by changing the graph. Shared-prefix supply depends on both the sibling code and meeting in a subtree; the terms for different subtrees depend on linking and missing guards. The final reserve is a certificate charge, not measured physical leakage. Exactly eight visits give 119.06051 bits; averaging over the contract load costs about 5.27 bits in the shallow predicate, **already included** above. Visits 12–20 contribute 83.17% of its probability. Two-donor bound · Occupancy

**PROVED: Why the schedule result generalizes.** Store the subtree index in two banks. At each transition retain one nibble and write the outgoing label in the other. Either bank may be overwritten first; either may be overwritten next. Even an arbitrary edge permutation in each subtree and round leaves the *shallow* law unchanged: mismatches within the same subtree are uniform over its other labels, foreign eligible hits are uniform over its other children, and future match counts depend only on which donors matched. Shallow coverage already includes blocks whose children were actually visited. It bounds physical coverage from below. The 4,094 losing schedules have \(I\le113.3821\); even perfect elimination of deeper reconstruction and certificate slack could improve the winning schedule by at most **0.004611 bits**. Transfer · Physical predicate

**CHECKED: Search and costs.** Each gate accepts whole copies of the opening space in 203 bits, retaining 37 position bits and the 16-bit carry. The grid covers \(u=2,4,8,16,32\), \(m=1,2,3\), \(u^m\) nominal subtree indices, 2–24 rounds, 1–6 chain values per round, 0–17 internal guards, varied caps/weights, and mixed fan-outs. For three banks, the new label can occupy any position in the retained-bank order. Only reachable subtrees are built. A completely guardless suffix ending in the public zero child is public by backward induction; without any guard, \(I=0\). A nonterminal round with all 32³ subtrees alone costs at least \(32768(2\cdot32-1)=2,064,384\) blocks. The signing certificate allows **646,493** forest blocks: with 2,750,055 fixed upper blocks and five geometric scan factors the bound is 65,535.92; one more gives 65,536.11. Each scan contributes \(p z/[1-(1-p)z]\), with \(z=2^{16/3744996}\). Shorter wires are padded canonically if needed for their verifier cap. Costs and gate · Moment · Terminal

**PROVED: Bounds.** Conditional on visit count, binomial thinning tracks how many histories match each retained suffix. Integer inclusion–exclusion counts each digit’s actual suppliers. Keeping only visits to child roots gives a lower probability; discarding occupancy rows preserves it. For an upper probability, in each guarded segment the deepest reconstructed unvisited subtree needs all its children visited. Sum these cases, multiplying only events on disjoint random columns, and include the binomial tail. The line/Cayley bounds instead use first contacts for the lower probability and bound the number of foreign child hits for the upper. Positive floating-point sums are padded outward by \(2^{-22}\) relative plus \(2^{-700}\) absolute; exclusions are compared as rationals. Reconstruction · Map bounds · Enumeration checks

**CHECKED: Frontier.** At 51 values and 491 forest compressions the required rates are **2.2311/value and 0.2317/compression**. Over all 56,027 bank layouts, the best *certified* rate is **2.11133/value** and the best physically possible rate is **≤2.16770/value**. The best compression rate is pinned between **0.58334241 and 0.58334243**. These maxima occur at different capacities. Intervals below bound the physical exponent in both directions; rates use the certified endpoint, rounded. All 15 families and their costs · Bounds on each family maximum · Rate frontier

| Layout: fan-out / banks / rounds | Physical \(I\), bits | Values / compressions | Build blocks | Bits/value / bits/compression |
|---|---:|---:|---:|---:|
| Accepted 16 / 2 / 12 | 113.78493–113.78955 | 54 / 528 | 637,183 | 2.1071 / .2155 |
| 16 / 2 / 11, highest short certificate | 106.79761–106.79778 | 51 / 491 | 637,183 | 2.0941 / .2175 |
| 16 / 2 / 11, 49 values | 103.32714–103.32727 | 49 / 489 | 626,239 | 2.1087 / .2113 |
| 8 / 3 / 14 | 100.72938–100.72939 | 51 / 385 | 626,751 | 1.9751 / .2616 |
| 16 / 3 / 8, best certified per value | 67.56267–67.56284 | 32 / 339 | 602,939 | 2.1113 / .1993 |
| 32 / 2 / 6, best per compression | 39.08394–39.08395 | 32 / 67 | 521,151 | 1.2214 / .5833 |

**CHECKED: Closest non-bank tests.** With 51 values, the 16-way line, Cayley and round-varying maps have \(I\) in [44.996,108.322], [34.452,108.372], [34.452,108.011] at 475 compressions and 586,047 build blocks. Their eight-way counterparts give [23.472,111.647], [15.832,112.125], [15.832,110.969] at 491 and 645,935. The latter moment is ≤65,428; 1,804 upper-layer compressions bring verification to 2,295, which fits from 2,798 bytes. Even the most favorable endpoint misses by **at least 1.65879 bits**. These intervals are wide because the upper probability grants extra child hits; the *lower* probability proves failure. Exact endpoints and costs

**CHECKED: Scope.** After the initial shifts reach every subtree index, the other graphs use incidence lines, additive translations by \((e,e^3)\) over GF(16) (nontrivial singular value ½), and round-dependent rotations/shears; the eight-way versions add a third coordinate. On the unchanged 54-value codes their physical brackets still allow up to 3.33 bits of improvement: the bank optimum does not decide those graphs. The accepted 2,832-byte scheme uses a different load and alphabets (2.211 bits/value); the closed 2,833 claim traded the initial subtree count against position depth. Neither is a 2,799-byte pass here. Definitions · Comparisons · Accepted status

**CHECKED: Reproduce:** `python3 work/k2.py` starts with calibration and stops on failure. The full catalogue gives both probability endpoints in units of \(2^{-224}\), row codes, gate copies, build, and verifier counts. No Lean build was run.
