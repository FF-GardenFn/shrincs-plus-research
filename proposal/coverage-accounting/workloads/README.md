# How much does sharing an address prefix change coverage?

A stateless hash-based signer sometimes uses the same few-time key more than once. Each use discloses values that a later message digest might need. If a signer groups signatures so they can share a certificate, how much does that change the probability that earlier disclosures cover a fresh digest?

A shared prefix leaves each individual address uniform. It changes how often several signatures arrive at the same key together. Those visits can supply different parts of a target, or they can duplicate openings that are already available. The balance depends on both the disclosure rule and the signing workload.

Sharing raises coverage in every comparison in this catalogue. For large address spaces the change can be tiny. At one small appendix setting a group shares the entire address, and the two coverage probabilities are many orders of magnitude apart. Even in that case the calculation concerns a single term in a coverage experiment. It does not give the security level of a signature scheme.

## What is being compared

**DESIGN** Take $N=2^e$ earlier signatures under one public key, where $e$ is the quota exponent. An address of $h$ bits selects one of $2^h$ bottom keys. Choose a fresh, independent, uniform target address. Each signature hits it with probability $p=2^{-h}$. Let $R$ count these hits, or visits.

Independent routing chooses each address independently and uniformly. Grouped routing partitions the signatures in advance into groups of size $c$ and a final group of the remaining size if needed. Each group draws its own uniform $b$-bit prefix. Its members draw independent uniform suffixes. Both policies give $Np$ visits on average.

The main policy shares $b=9$ bits in groups of $c=20$. The sweep crosses $`b\in\{1,5,9\}`$ with $`c\in\{2,20,200\}`$. The [reference workload](../README.md#notation-and-the-reference-routing) has $N=2^{40}$ and $h=45$, for a mean of $1/32$. At each paper's workload we take its quota and address length. [Section 1](DETAILS.md#1-inputs-and-interpretation) gives the sources and how we read the tables.

At the target key, draw $r$ independent histories from successful signing trials. Let $C(r)$ be the probability that one fresh **raw** target trial passes its acceptance test and that the histories supply all the openings it needs. The target gets one try. A history has already passed any pruning test. Assume the address and encoding draws are independent, as in the [separated experiment](../property/). Conditional on the count, both policies then use the same curve.

Write $\sigma_i$ and $\sigma_g$ for the independent and grouped expectations of $C(R)$. The probability change is $\delta=\sigma_g-\sigma_i$. We measure a relative increase in bits by $\log_2(\sigma_g/\sigma_i)$. For example, a doubling adds one bit to this log ratio.

The [curve folders](../curves/) specify the openings. A forest of random subsets (FORS) needs one leaf in each tree. PORS with forced pruning (PORS+FP) opens a subset in one tree and limits its authentication data. BPORS+FP chooses buckets in several coordinates and applies a common size limit. BPORS-C+BFP allows forward hashing along chains and tests size by block. Guarded sharing (BGS-CC) requires private guards and sibling openings along a layered route.

## Results at the signing budgets

**CHECKED** All 2,367 comparisons have strictly positive change. The 263 scheme and setting pairs include 96 appendix profiles each evaluated with a forest and a pruned single tree. The sibling folders already contain reference results for 45 pairs. We recomputed the reference for every pair.

[The table](TABLE.md) gives each setting's parameters, the main policy's results and the same curve's reference result. Every entry uses the event defined above. Where exact counts run out, the endpoints include the uncertainty in the curve, rounding and omitted tails. A single value means the endpoints round alike. The results depend on the saved counts in the sibling folders.

**CHECKED** For all 50 rows with $N=2^{64}$, the main policy's log coverage ratio is smaller than the same policy's log coverage ratio at the reference workload. For all 15 shared limited-use rows with $N=2^{24}$, it is larger. The closest gaps are at least $4.7910\times 10^{-12}$ bits for PORS+FP GS-comp and $4.2009\times 10^{-5}$ bits for PORS+FP 128-24, respectively. Both comparisons hold the disclosure curve fixed.

The smallest lower bound on $\delta$ occurs for PORS+FP uu-1 at $b=1,c=2$. It is at least $4.741436\times 10^{-106}$, after allowing for a truncation error of at most $9.4363\times 10^{-126}$. The smallest lower bound in bits is $9.33386\times 10^{-22}$ for PORS+FP GS-comp at $b=1,c=2$. These rankings concern lower bounds. The smallest actual changes could occur elsewhere.

### When a group shares the entire address

**CITED** Abri and Katz, [2025/2069](https://eprint.iacr.org/2025/2069.pdf#page=31), Appendix B.2, Table 10, PDF p. 31, list “ff-4” in the $2^{10}$ block with “24 9 1 4 13 19 204” after the ID. Appendix B, p. 30, says “Scheme IDs and associated parameters (except for $m_{\max}$) are from Fluhrer and Dang [11]”. In §5.1, p. 22, the authors describe their study as “using PORS+FP as the few-time signature component in the SPHINCS+ framework”.

**DESIGN** We read ff-4 as an evaluation against an earlier FORS baseline. Abri and Katz study a pruned variant there. They do not recommend ff-4 for deployment. Prefix sharing is the policy imposed here. The appendix's pruning threshold applies only to the single-tree calculation.

**CHECKED** The forest has 19 trees of height 13. The prefix covers all 9 address bits. Each of the 51 full groups contributes zero visits or 20, and the last group contributes zero or 4. The mean stays at 2. Independent coverage is about $9.01210\times 10^{-60}$ and grouped coverage about $6.13374\times 10^{-44}$. The log ratio is 52.5958 bits.

The same mean can therefore hide very different probabilities of repeated visits. The [direct calculation](DETAILS.md#7-direct-counts-and-tests) sums the two binomial experiments in integers. It uses no truncated visit series.

## Why the sign is knowable

**PROVED** The second difference $\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r)$ compares the gains from two consecutive visits. The policy gives [nonnegative weights](../weights/) $w_r$ whose sum $M$ is the excess expected number of unordered pairs hitting the target. [Section 2](DETAILS.md#2-routing-and-tails) proves that

$$
\delta=\sum_r w_r\Delta^2 C(r).
$$

If the gain decreases strictly at every index carrying weight and $M>0$, grouping lowers coverage. For instance, open two of four leaves and accept only sibling pairs. After the target's pair appears once, any further match repeats it.

**CHECKED** This four-leaf control gives $\delta\approx -2.830958\times 10^{-5}$ at $N=2^{24}$, $h=21$ and the main policy. It is a constructed example outside the catalogue.

At that workload and policy, indices 3–12 contain at least 90% of the weight. For FORS 256-24 the largest contribution to the change is at index 15. The first four indices account for only 5.9263e-7 of the increase. For BGS-CC 256-24 the peak is at 8 and the first four account for 0.018738. The curve determines how much each weight contributes.

**PROVED** For the partially known pruned curves, a decision at each count separately can lose the sign. The missing values are constrained by how histories supply a target. Separate full matches. For the rest, order the requirements and give each history an independent continuous priority. At the first unmet item, choose its lowest-priority supplier, remove everything that supplier provides and repeat.

Fix a proposed set of $j$ positions. Run this rule on those positions alone. If it succeeds and uses them all, each outside history must avoid both a full match and displacing a chosen supplier. Conditional on the proposed run, the outsiders pass independently with a common probability $x$. The positions can be chosen in $\binom rj$ ways. Averaging gives a nonnegative mixture of $\binom rj x^{r-j}$ with the same measures at every count.

[Sections 3 and 4](DETAILS.md#3-one-mixture-for-all-counts) give the precise hypotheses, a curvature test using two visits and a separate sign calculation using counts of subsets of visits. The latter sums over the whole support. It avoids extrapolating the observed curve.

**CHECKED** Summing the signed visit probabilities against separate intervals at each count leaves 170 signs unresolved, down from 206 with the earlier inputs. The mixture settles all of them. For BPORS-C+BFP 256-24 the last exact input is at $r=2$. The two-visit test still gives positive second differences through index 1456. Under the main policy, indices zero through three supply at most 0.042528 of the change.

## Scope and reproduction

**OPEN** The intervals leave some magnitudes and changes of curvature undetermined. The calculation assumes a fresh target, fixed groups and the specified disclosure laws. It gives no bound for an adaptive host, no search bound and no reduction for a complete signature scheme. See the [research program](../PROGRAM.md).

**DESIGN** Run `python3 -B check.py --verify` with Python 3.9 or later and the standard library. The checker compares the [short record](selfcheck.out), the table and the numerical statements in the overview and proofs with a fresh calculation. Omit the option to print the record. Use `python3 -B check.py --json` for the full sweep, including the raw-history and pointwise-ceiling diagnostics. The sibling folders supply their saved counts. [Section 8](DETAILS.md#8-reproduction-and-updated-counts) describes the inputs and output fields.

**CHECKED** [PORS+FP](../curves/pors-fp/) has exact counts through $r=2$ for the component, 128s2 and 8 appendix profiles. The next count is $C(3)$ there and $C(2)$ for the other 106 single-tree rows. For [BPORS+FP](../curves/bpors-fp/) the next count is $C(5)$ for intro, $C(4)$ for the 6 standard settings and 128-24, $C(3)$ for 256-24 and $C(2)$ for 192-24 and GS-comp.

An exact two-visit probability fixes the mass of two suppliers. Later counts constrain the contributions from larger sets of suppliers. These constraints can narrow the intervals for $\sigma_i$, $\delta$ and the log ratio at both workloads, even when a displayed endpoint stays the same.
