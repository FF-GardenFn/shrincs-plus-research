# Physical reuse in the 2,780-byte pooled forest: coverage lower bounds

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

The calculation scripts are in `g3a-work/`.

**FAIL: PROVED.** Both 2,780-byte variants exceed the reuse allowance. The signed margin is **at most −5.14 bits for g1 and −1.21 bits for g2**. Physical coverage exceeds the allowance by factors of at least **35.33** and **2.325**, respectively. These failures follow from lower bounds; they do not depend on how much the upper bound overcounts.

**CHECKED: Calibration.** At \(2^{40}+2^{31}+2^{20}=1{,}101{,}660{,}160{,}000\) histories, the calibration script and the accepted entry’s certificate give exactly the same conditional bound:
\[
\frac{1506744997644522711747396022709925}{2^{224}}.
\]
The script regenerated the local counts from the digit caps and reproduced all 68 occupancy rows, the three reconstruction terms, and the tail. Multiplying by the gate probability gives raw log₂ coverage **−130.545471**. With \(q=\lfloor2^{128}/35\rfloor\), the short-salt allowance is \(\frac{2^{50}}{2^{50}+1}\frac{2^{129}-64(q+1)-4}{2^{256}}\), or **−130.544321** in log₂ units. The leader passes by **+0.001150 bits**; gate 1210 fails. Calibration script · GateA.lean · Margin97.lean

**CHECKED: Candidates.** Delete round 10, retain the original codebooks at 0, 5 and 11, and advance directly from 9 to 11 by `16*(owner mod 16)+edge`. Rank rounds 1–4 and 6–9 as independent uniform quartets with caps \((7,8,8,4)\) per row. In g1 each row sums to 9–13 and each quartet to 44. In g2 only the quartet totals, 39 and 40, are fixed. The 203-bit field accepts 1,995,944,955,421,554 and 60,858,453,430,100 whole codebook copies respectively; both raw gate rates round to \(9.00693\times10^{-6}\).

| CHECKED, rounded | Words per quartet | Raw log₂ coverage: lower / upper | Signed margin in bits: lower / upper |
|---|---:|---:|---:|
| g1 | 240,798,816,600 each | −125.401 / −118.306 | −12.238 / **−5.143** |
| g2 | 1,263,601,329,744 / 1,504,964,552,120 | −129.327 / −105.878 | −24.667 / **−1.217** |

**PROVED: Physical lower bound.** Each coordinate can use a different prior signature in the subtree being opened. A same-side opening suffices when its remaining chain length is at least the target’s; a visit to the sibling block supplies that coordinate directly. This includes the partner leaf. The bound also credits sibling blocks whose children were all visited. To preserve the pooled dependence, an exact integer flow couples each prior quartet to four independent, weaker row words: their sorted sums fit coordinatewise below legal pooled sums, and a common permutation restores the ordered laws. Log-concavity of bounded-word suffix counts lifts the ordering from sums to digits. The target retains its joint sum. Counting only **12–20 visits** to the target position and rounding down already gives the lower bounds above. coupling.py · lower.py · BgsCover.lean

**PROVED: Upper bound.** With paths fixed, increasing a prior row sum helps coverage and increasing a target sum hurts it. Fixing that row moves the remaining quartet total in the opposite direction. The resulting negative dependence bounds joint coverage by the product of the exact row marginals. The upper calculation also charges recursive reconstruction on either or both sides of the guard, the entry’s local cutoffs, and its occupancy tail. pooled.py · coverage.py

**CHECKED: Neighborhood.** None of **932** smaller configurations passed the coverage calculation: 122 at 2,780 bytes, 170 each at 2,796 and 2,812, and 470 at 2,828. The search included guardless pairs and triples, changed caps and sums, retaining twelve rounds with a shallower terminal, and spending some saved values on guards. Separate physical lower bounds exclude **all 156 unpooled configurations**. For the other neighbors, a failed upper certificate alone does not establish physical failure. neighbourhood.py · independent.py

**CHECKED: Smallest passing point found: 2,844 bytes.** Verification uses **2,332** compressions against \(\lfloor4121\cdot2844/5024\rfloor=\mathbf{2,332}\). Fixed signing work is **3,387,238**; the certified bound is **\(E[2^{16N/3,744,996}]\le63,750.34<65,536\)**. Key generation uses **355,071 of 395,263** compressions. This is the smallest pass in the finite search, not a global minimum or a verdict on the separate 2,832- and 2,833-byte claims. Full report and reproduction details
