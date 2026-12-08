# Physical reuse in the 2,780-byte pooled forest: independent enumeration

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

The calculation scripts are in `g3b-work/`.

**FAIL: PROVED.** Both 2,780-byte variants exceed the accepted reuse allowance. The margin is **at most −0.14345 bits for g1 and −6.26869 bits for g2**. Lower bounds on physical coverage establish both failures. The smallest passing point in this search is **2,843 bytes**, retaining all twelve rounds.

**CHECKED: Calibration.** At \(L=2^{40}+2^{31}+2^{20}=1,101,660,160,000\) histories, the calibration script gives the following conditional upper bound, exactly equal to the entry’s certified `grandL L97 / unit`:

\[
U=\frac{1506744997644522711747396022709925}{2^{224}}
 \approx 2^{-113.784937594}.
\]

calibrate.py and occupancy.py enumerate the four codebooks, recover their counts of 375, 240, 1,218 and 510, and rebuild the local coverage and transitions between subtrees. All 68 entries of each of the four reference arrays match. Multiplying by the entry’s gate probability \(9.006928810579766\times10^{-6}\) gives \(2^{-130.545470904}\). Gate 1,209 passes and 1,210 fails, reproducing GateA.lean:63.

**CHECKED: Allowance.** Including the flagged-salt reserve, the rate split gives
\[
A=\frac{2^{50}}{2^{50}+1}
  \frac{2^{129}-64(\lfloor2^{128}/35\rfloor+1)-4}{2^{256}}
  \approx 2^{-130.544320516}.
\]
The accepted entry clears it by **+0.001150388 bits**.

**CHECKED: Candidate definition.** Deleting round 10 connects round 9 to 11. The candidate retains the 37-bit position, 32 initial subtrees, the index shift \((a,b)\mapsto(b,e)\), and the original words at 0, 5 and 11. Sample each quartet, 1–4 and 6–9, uniformly under row caps \((7,8,8,4)\). In g1, each row sums to 9–13 and each quartet to 44: 240,798,816,600 words apiece. In g2, only the quartet totals are restricted, to 39 and 40: 1,263,601,329,744 and 1,504,964,552,120 words. After position and 16 carry bits, accept respectively 1,995,944,955,421,554 or 60,858,453,430,100 whole copies of the local space in 203 bits and decode by remainder.

**CHECKED: Exact-arithmetic bounds.** Raw coverage means “gate accepts and target is covered.” Margin is \(\log_2(A/P_{\rm raw})\). Endpoints are rounded.

| Variant | Conditional log₂ coverage | Raw log₂ coverage | Margin, bits |
|---|---:|---:|---:|
| g1 | [−113.640333, −101.545645] | [−130.400867, −118.306178] | [−12.238142, −0.143454] |
| g2 | [−107.515089, −89.117205] | [−124.275622, −105.877738] | [−24.666582, −6.268698] |

**PROVED: Why the lower bounds kill both variants.** physical.py counts disjoint ways for histories in the subtrees they actually visit to supply consecutive runs of rounds. A run can finish on the partner leaf in a guardless round. An exact finish also puts that supplier in the next target subtree, where its divergent sibling helps again. Other histories can supply several missing coordinates or a known partner child. Inclusion–exclusion counts those contributions; polynomial coefficients enforce both target and supplier quartet sums, with **target digit ≤ prior digit**. Independent Poisson history classes make the disjoint count tractable: use mean \(2^{40}\) total histories, eight at the target position, and subtract \(2^{-1000}\), more than the probability of exceeding \(L\). Ignoring further reconstructions only lowers the result.

**PROVED: What the upper bounds overcount.** Conditional on routes, each round’s coverage increases in prior digits and decreases in target digits. Disjoint rows of a pooled word are negatively associated: the row-weight counts are log-concave, and conditioning one subset to have larger sum leaves less for its complement. Replacing rows by independent draws from their exact marginals therefore gives an upper bound. pool_bound.py gives the coupling argument and calculation. The recurrence over subtree indices permits different suppliers per coordinate and includes the physical predicate’s recursive reconstruction, charging cascade exceptions at 64 upper and 48 lower sites, their joint occurrence, and the occupancy tail.

**CHECKED: Neighbourhood.** With round 10 deleted, guardless pairs totalling 22 and triples totalling 33, row sums 10–12, miss the upper-bound test by **10.316** and **9.840** bits respectively. Across 531 further shapes varying caps, sums, guards, initial subtree counts and first or terminal depth, 66 were screened out on cost; for 465, nonnegative terms already exceeded the coverage allowance. Those are certificate misses, not proofs of physical failure for all 465. Scripts: search.py, neighbours.py, root_search.py.

**CHECKED: Passing points.** Retain twelve rounds and pool only 1–2 to total 22. Give each sum-11 row 32 rank copies and each sum-10 or sum-12 row one. This pair clears the allowance by **+0.000107 bits**; weights 8 and 16 missed. Both the pair and the unpooled control fit **2,843 bytes** using digest label counts 52,640/48,960/52,751/43,224 and counter quotients satisfying \(\sum_i\lfloor c_i/65,536\rfloor\le103\). The byte saving comes from packing. For **both** points:

| Verifier / floor allowance | Fixed signing | Signing moment at scale 3,744,996 / limit | Keygen / limit |
|---:|---:|---:|---:|
| 2,332 / 2,332 | 3,387,238 | ≤63,750.3361 / 65,536 | 355,071 / 395,263 |

**CHECKED: Scope.** pair.py and packing.py check the passing arithmetic and counter tail. This is 11 bytes above the 2,832-byte claim, not a global minimum or a machine-cycle certificate. The full report includes the source references.
