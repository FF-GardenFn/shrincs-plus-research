# Reuse in the 2,796-byte line-routing forest: an independent bound

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

The calculation scripts are in `g7b-work/`.

**FAIL: PROVED. The 2,796-byte candidate’s margin is at most −5.66149 bits.** Its physical coverage exceeds the allowance by a factor greater than **50.61**. The claimed size and compression counts are correct. The smallest tested signature with a passing **upper** bound is **2,843 bytes**.

**CHECKED: Calibration.** At \(2^{40}+2^{31}+2^{20}=1,101,660,160,000\) histories, calibrate.py matched all 68 rows of each of the four reference arrays and reproduced exactly
\[
\frac{1506744997644522711747396022709925}{2^{224}}.
\]
The accepted conditional log₂ coverage is −113.784938; its raw log₂ coverage is −130.545471. The raw allowance is **−130.544321**, equivalent to **−113.783787** conditional on gate acceptance. The accepted entry passes by **+0.001150388 bits**.

**CHECKED: Candidate definition.** Delete old round 10; old round 11 becomes terminal round 10. The initial subtree index is uniform on \(\{0,1\}\times GF(16)\). Rounds 0 and 5 use the guarded code with caps \((5,6,7,6,7)\), sum 12 and 1,218 words. The eight ordinary rounds use guardless \((7,8,8,4)\), sum 11 and 240 words. The terminal uses guarded \((5,7,11,14)\), sum 17 and 510 words, with eight leaves and a zero child. The final coordinate of each guarded word is the leaf guard.

**PROVED: Digest and routing.** Use 37 digest bits for position and 16 for the carry checked against the top-tree sibling. For the remaining 203-bit integer \(X\), accept \(X<kD\), where
\[
D=32\cdot16^{10}\cdot8\cdot1218^2\cdot240^8\cdot510,\qquad
k=3,237,064,122,166,226,601.
\]
Decode \(X\bmod D\) into the initial subtree index, ten nibble edges, the three-bit terminal edge, then chronological word ranks. Every tuple has exactly \(k\) copies. Each nonterminal edge routes to \((e,ae+b)\), using \(x^4+x+1\) for the field. Lines for distinct subtree indices share at most one child. **No fixed edge is a bijection on subtree indices:** each \((e,y)\) has 16 parents. At \(e=0\), all slopes with intercept \(b\) map to \((0,b)\). Decoder and physical predicate

**CHECKED: Costs.** The forest sends \(2·5+8·4+4=46\) digit values and five values on the subtree authentication path: **51**. Joint packing of 133 chain-format values, 41 Merkle-format values and 112 loose bits requires **22,366 bits = 2,796 bytes rounded up**. Forest verification is \(5+2·41+8·43+44=475\); whole verification is **2,279 / 2,293**, where the cap is \(\lfloor4121·2796/5024\rfloor\). Build is \(31+32·345+256(345+8·205+261)=586,047\). Fixed signing is **3,336,102**. Applying the five geometric scan factors gives \(E[2^{16N/3,744,996}]\le\mathbf{54,794.556}<65,536\). Keygen remains **355,071 / 395,263**. Cost and moment calculation

**PROVED: Coverage bounds.** Margin means \(\log_2(A/P_{\rm raw})\). The logs below are rounded; the probability endpoints are exact rationals.

| Bound on physical coverage | Conditional log₂ | Raw log₂ | Signed margin from bound |
|---|---:|---:|---:|
| Lower | −108.122292 | −124.882826 | −5.661495 bits |
| Upper | −80.455550 | −97.216084 | −33.328237 bits |

**PROVED: Lower bound.** Fix the target route and count each donor at its first visit to an actual target subtree, including arrivals from other lines. Keep it through divergence. Inclusion–exclusion allows a different supplier per digit, the same-side prior digit to dominate the target digit, and the guardless partner leaf. Histories that never visit a target subtree still supply a sibling block when they visit all its children. These supply events increase in independent Poisson counts of complete donor routes, so their joint probability is at least their marginal product. Rounding down and subtracting \(2^{-1000}\) transfers the result from a Poisson tape of mean \(2^{40}\) to the required fixed history count. Lower recurrence

**PROVED: Upper bound.** Track both donors in the target subtree and donors on other lines through its next child. Each remaining line can hit at most one other child. With \(h\) such hits, grant every sibling block of size at most \(h\). To cover deeper reconstruction, take a deepest unvisited reconstructed subtree: its 16 children must have distinct actual visitors. The union bound allows those visitors also to supply the required guards and includes the binomial occupancy tail. Upper recurrence and reconstruction count

**CHECKED: Neighbourhood.** Of 694 guard-placement and terminal shapes, 526 survived the cost screen. For the 225 maps \((e,cae+db)\), \(c,d\ne0\), physical lower bounds killed all **184 eleven-round** and **276 twelve-round** shapes; **66 twelve-round shapes remain unresolved**. All 526 failed physically under the affine maps \((a+e,b+D(e))\) with linear \(D\). For 272 XOR relabelings of the accepted shift, all 526 plus nine cap variants missed the upper-bound test. Search results

**PROVED / CHECKED: Smallest pass found.** With the twelve accepted shapes, \((a,b)\mapsto(b,e\mathbin{\mathrm{xor}}a)\) preserves every binary sibling block, hence the entire accepted coverage law. Grouped counter packing gives **2,843 bytes**, margin **+0.001150388 bits**, verification **2,332/2,332**, fixed signing **3,387,238**, moment **≤63,750.337**, and keygen **355,071**. This finite-search result is 11 bytes above the separate 2,832-byte claim; it is not a global minimum or a machine certificate.

**CHECKED: Reproduction.** Run `python3 work/kill_test.py --exact --search`. The full report with source references and scripts are under `g7b-work/`. No Lean was run.
