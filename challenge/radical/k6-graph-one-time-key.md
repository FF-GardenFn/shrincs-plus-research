# A graph-shaped one-time key for three hops

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

---

**PROVED: The three-hop door is closed for the stated design, but chains are not optimal.** A fixed hash graph with \(C\le277\), \(n\le25\), and \(V\le450\) has fewer than \(2^{105.26}\) mutually nonderivable authenticated openings, even granting free secret inputs. The target is \(127-\log_2(10^5)=110.39036\) bits. At \(2^{37}\) positions the signing and keygen budgets are tighter still: at least one leaf must cost at most 175 compressions. The conclusion assumes named-value cuts, forward evaluation, and disjoint leaf rebuilds. It does not require a Dilworth theorem for the gate poset.

**PROVED: A counterexample to chain optimality.** Build eight left chains \(L_i\) and eight right chains \(R_i\), each with 37 steps. Split the left endpoints into two groups of four and hash each group. The base of \(R_i\) hashes the opposite group digest and the three other endpoints in \(i\)’s group. Commit the eight right endpoints with three gates. Including paired seed generation, the build costs
\[
4+16(37)+2+8+3=609.
\]

Type \(i\) discloses one position on every chain except \(L_i,R_i\): 14 words. Different types are incomparable because each lacks a left chain the other discloses. Within type \(i\), the missing \(L_i\) prevents rebuilding every disclosed right chain’s base from the left endpoints. Thus derivation on the 14 disclosed chains is coordinatewise. Take suffix lengths summing to 259. Verification costs \(259+2+37+3=301\): rebuild the missing right base, its chain, and the commitment.

**CHECKED:** Integer coefficient extraction gives
\[
\log_2\!\left(8[x^{259}](1+\cdots+x^{37})^{14}\right)=69.77097.
\]
The largest balanced 14-chain middle coefficient, **granting all 609 gates as chain steps**, gives only **69.73087**. Nor can an additive constant repair the general conjecture: scaling all chain lengths with \(V\) unrestricted gives a count ratio tending to \(8(7/8)^{13}>1\), since the 14-chain middle coefficient grows as a constant times the thirteenth power of chain length.

**PROVED: Uniform upper bound.** Trim the graph to the committed root. Let \(m\le3C+1\) be its private input words: every nonroot gate uses at least one of the \(4C\) input slots downstream. Let \(j\) be the number of raw inputs disclosed, \(e\) the verifier’s expanded gates, and \(d=\min(C,V)\). For a nonsingleton family, \(0\le j<\min(m,n)\). Only words authenticated by reconstruction count; appending unchecked secrets would not give a one-time signature.

Put \(B(q,r)=\binom{r+q-2}{q-1}\). For \(j\ge a,\ e\le r\), the count is at most
\[
H_a(r)=\min\left(B(n,r),\binom{r+n-a-1}{n-a}\right).
\]
Trace backward in fixed order after expanding the root. Recording expansion counts before the first \(n-1\) disclosures gives the first bound: possible last words lie on one surviving source-to-root path and are comparable (k3-link-ceiling.md:11). Alternatively record at most \(n-a\) stopped **producer gates**; the trace determines which output halves are demanded, and raw inputs are forced. This gives the second bound. With the \(j\) raw inputs specified, \(B(n-j,r)\) also applies. Low-side bounds are zero at \(r=0\).

For \(e>r\), put \(f=C-r-1,\ h=4f-m+j,\ p=n-j\). The count at exact \(j\) is at most
\[
F_j(r)=\binom mj\sum_{i=0}^{p-1}\binom{\min(2f-1,h+i)}i,
\]
zero if \(r=d\) or \(h<0\). Fix the disclosed raw inputs and trace **forward** from the undisclosed ones, stopping at supplied words. For this trace discard redundant cached words: the remaining cut derives them, so its closure is unchanged. A gate reached through an unknown input cannot belong to the **original** verifier trace. At most \(f\) such gates expose \(2f\) output positions. Their input slots consume every unknown word, including \(m-j\) raw ones, leaving at most \(h\) unknown nonraw words. Record the positions of all but the last nonraw disclosure. For \(i\) recorded hits the last recorded position is at most \(\min(2f-1,h+i)\); the same last-word comparability proves the formula.

**CHECKED: Numerical bounds.** For reproducibility, first bound each \(j\) by \(Q_j=\min_r[F_j(r)+\min(H_j(r),\binom mj B(p,r))]\). For any interval \(I\) of \(j\)’s, use \(\min_r[H_{\min I}(r)+\sum_{j\in I}\min(Q_j,F_j(r))]\). Minimize the sum over interval partitions, then maximize over \(m\); thresholds range from \(0\) to \(d\).

Entries are log₂ counts: **attained with paid seeds / attained with free inputs / universal upper**, rounded outward. Both constructions pay for the commitment. These are bounds, not claims of exact extremal values.

| \(C\) | \(n=20\) | \(n=22\) | \(n=25\) |
|---:|---:|---:|---:|
| 175 | 58.20 / 59.68 / 77.20 | 61.72 / 63.50 / 82.52 | 66.26 / 68.66 / 90.05 |
| 230 | 65.70 / 66.74 / 84.40 | 69.86 / 71.23 / 90.46 | 75.53 / 77.43 / 99.07 |
| 277 | 70.84 / 71.58 / 89.34 | 75.49 / 76.55 / 95.91 | 81.98 / 83.45 / **105.26** |
| 400 | 80.99 / 81.40 / 99.17 | 86.73 / 87.22 / 106.75 | 94.81 / 95.56 / 117.62 |
| 615 | 92.86 / 93.13 / 110.68 | 99.87 / 100.17 / 119.45 | 109.83 / 110.23 / 132.13 |

**CHECKED:** The search compared balanced chains with a generalization of the displayed construction to \(k\) matched pairs plus \(b=n-2k+2\) ordinary chains. For \(k=3,\ldots,13\), grouping left endpoints in blocks of at most four gave base-and-group costs \(3,4,5,8,9,10,12,14,16,18,19\). The commitment costs \(\lceil(k+b-1)/3\rceil\); paid seeds cost \(\lceil(k+b)/2\rceil\). The calculation enumerated step allocations balanced within each pool and summed the active-chain middle coefficients over omitted pairs.

**PROVED: Budget consequence.** With signing budget \(B=3{,}744{,}996\), keygen budget \(K=395{,}263\), and forest cost \(F\), the geometric mean of the three \(c_i+1\) is at most
\[
\left[\frac{(K+1)((B-F+3-(K+1))/2)^2}{2^{37}}\right]^{1/3}.
\]
This is 176.962 for \(F=573{,}470\), or 174.244 for \(F=637{,}183\) (k4-cheap-leaf.md:29; leader-2832/RULES.md:107). Hence one integer leaf cost is at most 175 or 173. Even the shorter root-side bound alone gives \(\log_2\binom{198}{24}=101.971\) at 175. No height allocation realizes the proposed 2,660-byte signature.
