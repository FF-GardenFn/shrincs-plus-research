# Reuse in the 2,796-byte line-routing forest: physical coverage

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

---

**FAIL: PROVED. The 2,796-byte candidate’s signed margin is at most −6.83976 bits.** Its physical coverage exceeds the allowance by at least **114.54 times**. The claimed size and costs check out; coverage kills it. The smallest tested neighbour whose **upper** bound passes is **2,843 bytes**, with a margin of **+0.001150388 bits**.

**CHECKED: Calibration.** At \(L=2^{40}+2^{31}+2^{20}=1{,}101{,}660{,}160{,}000\) histories, calibrate.py matched all 68 rows of the four reference arrays and reproduced the accepted conditional bound exactly:
\[
1506744997644522711747396022709925/2^{224}.
\]
Its conditional log₂ is −113.784937594 and its raw log₂ is −130.545470904. Including the flagged-salt reserve gives a raw allowance of **−130.544320516**, or **−113.783787206** conditional on the gate.

**PROVED: Candidate and routing.** Use \(\mathrm{GF}(16)=\mathbb F_2[X]/(X^4+X+1)\). The 32 initial subtree indices are uniform on \(\{0,1\}\times\mathrm{GF}(16)\). Rounds **0 and 5** use the guarded code with caps \((5,6,7,6,7)\), sum 12. Rounds **1–4 and 6–9** use the guardless code \((7,8,8,4)\), sum 11. Round **10** is the old eight-leaf guarded terminal, \((5,7,11,14)\), sum 17, with zero child. Each preceding round routes to \((e,ae+b)\). Distinct slopes intersect once; distinct parallel lines never intersect. For **every** fixed \(e\), there are 16 images with 16 preimages each. At \(e=0\), the map discards \(a\) and returns \((0,b)\).

**CHECKED: Digest and costs.** After 37 position bits and the required 16-bit carry, the 203-bit field accepts 3,237,064,122,166,226,601 complete copies of \(32\cdot16^{10}\cdot8\cdot1218^2\cdot240^8\cdot510\). Successive remainders select the initial subtree index, then each edge and word rank, uniformly and independently. line_design.py gives:

| Quantity | Calculation or bound |
|---|---:|
| Forest values | \(2(5)+8(4)+4+5=51\) |
| Joint packing | \(\lceil\log_{256}(35^{174}2^{123(133)+122(41)+112})\rceil=2,796\) bytes |
| Forest / whole verification | \(5+2(41)+8(43)+44=475\); **2,279 / 2,293** |
| Forest build | \(31+32(345)+256[8(205)+345+261]=586,047\) |
| Fixed signing | \(3,387,238-637,183+586,047=3,336,102\) |
| Signing moment at scale 3,744,996 | **≤54,790.880 / 65,536**, using the five scan factors |
| Key generation | **355,071 / 395,263** |

**CHECKED: Physical bounds.** Margin is \(\log_2(A/P_{\rm raw})\). The endpoints below are rounded; the exact fractions determine the verdict.

| Coverage endpoint | Conditional log₂ | Raw log₂ | Signed margin, bits |
|---|---:|---:|---:|
| Lower | −106.944021 | −123.704555 | −6.839766 |
| Upper | −80.702380 | −97.462913 | −33.081407 |

**PROVED: Lower bound.** Fix the target path and split Poisson histories by their first visit to its target subtree. This counts donors arriving along different lines. Inclusion–exclusion lets each digit use its own supplier: a sibling-branch opening suffices, a same-branch donor must dominate the target digit, and a guard needs its exact leaf. Donors that never touch the target path can still reconstruct sibling blocks by visiting every child. Those visit events are increasing in independent Poisson trajectory counts, so multiplying their marginal lower bounds is conservative.

Two steps end at \((f,b+(a+f)e)\). A diverged donor can therefore return to the preceding subtree or supply the partner leaf. Moreover \(P^3=(15J+P)/16\), with \(J\) uniform, so after three unused steps a retired donor can start another run. line_returns.py and line_recycle.py round down and subtract \(2^{-1000}\) for the Poisson-to-fixed-history tail.

**PROVED: Upper bound.** With \(m\) matching subtree indices among \(n\) donors, foreign-line hits are dominated by \(\mathrm{Bin}(n-m,1/16)\). Their intersection labels can be correlated. Given \(h\) hits, at most \(\lfloor h/k\rfloor\) target labels receive \(k\) or more, and at most \(h\) labels have a specified missing sibling block filled. For recursive reconstruction, the **last** known but unvisited subtree must have 16 directly visited children. line_envelope.py charges those witnesses jointly with the guard openings, allowing shared donors, under the physical predicate.

**CHECKED: Neighbourhood.** line_search.py tested 7,950 layouts varying 11/12 rounds, placements of up to four nonterminal guards, initial codes and five terminal codes of depth 1–3. Of these, **2,395** met the tested signing and verifier bounds below 2,843 bytes. Physical lower bounds excluded **all 2,395** on each tested routing family: twisted lines \((e,\alpha ae+\beta b+c)\), affine shifts \((b,e+A(a)+B(b)+c)\), and the map with fixed first coordinate \((a,b+e)\). The closest line exclusion, eleven guardless rounds followed by the guarded terminal, missed by **0.079228 bits**.

**PROVED: Passing neighbour.** With the accepted twelve codes, \((a,b)\mapsto(b,e+a)\) relabels the edges in each subtree by XOR with \(a\). That preserves every binary sibling block and gives a bijection on uniform paths, so the calibrated upper bound transfers exactly. **CHECKED:** affine_packing.py reproduces **2,843 bytes**, verification **2,332/2,332**, and signing moment **≤63,749.214**. This is the smallest pass found in the finite search, 11 bytes above the public 2,832-byte claim.

**CHECKED: Reproduction:** `python3 work/reproduce.py --search` passed using only the Python standard library.
