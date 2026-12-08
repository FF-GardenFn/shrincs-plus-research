# Independent coverage counts for the pooled forest

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

**FAIL: PROVED.** Both 2,780-byte quartets exceed the accepted reuse allowance. The margin is **at most −0.14345 bits for g1 and −6.26869 bits for g2**. These conclusions follow from lower bounds on physical coverage. The smallest passing point in this search is **2,843 bytes**; it keeps all twelve rounds.

**CHECKED: Calibration.** Write `F/` for `leader-2844/submission/ShrincsGolfCandidate/F5_2871/`. At \(L=2^{40}+2^{31}+2^{20}=1,101,660,160,000\), the independently enumerated codewords, local inclusion–exclusion counts, transitions between subtree indices and four reconstruction terms give
\[
U=1506744997644522711747396022709925/2^{224}\approx2^{-113.784937594}.
\]
This is exactly the entry’s certified conditional upper bound, `grandL L97 / unit`. The enumerated row counts are 375/240/1,218/510. The calculation splits the binomial position count by recent-nibble and full subtree-index matches, rounds upward at scale \(2^{224}\), and charges twice the mass at 68 for the tail. All 68 entries of each of the four reference arrays match. With the entry’s raw gate probability \(9.006928810579766\times10^{-6}\), the priced bound is \(2^{-130.545470904}\). Gate 1,209 passes; 1,210 fails. Sources: `F/BgsCode.lean:43`, `F/OccDP.lean:27`, `F/Salt97/GateA.lean:51`; reproduction: `calibrate.py:8`, `work/occupancy.py`.

**CHECKED: Allowance.** Including the flagged-salt reserve, let
\[
A=\frac{2^{50}}{2^{50}+1}\frac{2^{129}-64(\lfloor2^{128}/35\rfloor+1)-4}{2^{256}}=2^{-130.544320516}\quad\text{(rounded).}
\]
The control margin is **+0.001150388 bits**. Sources: `F/Rates.lean:51`, `F/Salt97/Margin97.lean:40`.

**CHECKED: Candidate definition.** Delete round 10; round 9 now connects to 11. Keep the 37-bit position, 32 initial subtrees, the shift \((a,b)\mapsto(b,e)\), and the original words at 0, 5 and 11. Within each quartet (1–4 and 6–9), sample uniformly from all capped words with row caps \((7,8,8,4)\). For g1 each row sum is 9–13 and each quartet totals 44: 240,798,816,600 words apiece. For g2 only the quartet totals are restricted, to 39 and 40: 1,263,601,329,744 and 1,504,964,552,120 words. After position and 16 carry bits, accept respectively 1,995,944,955,421,554 or 60,858,453,430,100 whole copies of the local space in 203 bits, then reduce by remainder. Both raw gates round to \(9.006929\times10^{-6}\). Sources: `g1-budget-rates.md:48`, `g2-both-sides-structures.md:28`, `F/BgsCode.lean:78`.

**CHECKED: Bounds by integer counting.** Raw means “gate accepts **and** covered.” Margin is \(\log_2(A/P_{\rm raw})\); endpoints below are rounded.

| Variant | Conditional log₂ coverage | Raw log₂ coverage | Margin, bits |
|---|---:|---:|---:|
| g1 | [−113.640333, −101.545645] | [−130.400867, −118.306178] | [−12.238142, −0.143454] |
| g2 | [−107.515089, −89.117205] | [−124.275622, −105.877738] | [−24.666582, −6.268698] |

**PROVED: Lower bound.** Fix the target route. Use a Poisson number of histories of mean \(2^{40}\), hence mean eight at its position; the probability of exceeding \(L\) is below \(2^{-1000}\) by Chernoff and is subtracted. Partition histories by their actual subtree-index and edge matches. Count disjoint tilings by histories matching consecutive runs, allowing a partner finish only without a guard. For run types of intensities \(\mu_i\), exactly one of each selected type and no other primary costs \(e^{-\sum_i\mu_i}\prod_{i\text{ selected}}\mu_i\). Independent helper types can supply several coordinates, or the known partner child in another subtree with the same recent nibble. An exact run ending before the last round also puts that supplier in the next target subtree. The bound counts its divergent sibling there and conservatively uses a minimum-sum row for its remaining comparisons. Inclusion–exclusion counts coverage of the primary’s missing coordinates. Bivariate coefficients enforce both target and supplier group sums, testing **target digit ≤ prior digit**. Ignoring other histories and deeper reconstructions only decreases coverage. Details: `physical.py:15`, `F/OccOwner.lean:177`, `F/BgsCover.lean:59`.

**PROVED: Upper bound.** Conditional on routes, coverage increases in each prior digit and decreases in each target digit. Disjoint rows of a sum-constrained group are negatively associated: their weight counts are log-concave convolutions, and a uniform box row increases stochastically with its sum. Conditioning on one subset’s sum increases its increasing-test mean while decreasing the other’s. Replacing rows by independent copies of their exact marginals therefore bounds coverage from above. The recurrence over subtree indices then allows different suppliers per coordinate and credits whole sibling blocks reconstructed from known children. It charges cascade exceptions at 64 upper and 48 lower sites, both exceptions together, and the occupancy tail. Details: `pool_bound.py:1`, `F/OccFirewall.lean:128`, `F/Salt97/GateA.lean:39`.

**CHECKED: Neighbourhood.** With round 10 removed and only guardless rows pooled, pairs totalling 22 and triples totalling 33 (row sums 10–12; one singleton per side for triples) miss the upper-bound test by 10.316 and 9.840 bits. Of 531 further shapes varying caps, sums, guards, initial subtree counts and first/terminal depths, 66 were screened out on cost; for 465, nonnegative terms already exceeded the coverage allowance. These are certificate misses, not 465 proven physical failures or a global minimum. Scripts: `search.py:23`, `work/neighbours.py`, `work/root_search.py`.

**CHECKED: Passing points.** Keeping twelve rounds, pool only rows 1–2 to total 22. Give each sum-11 row 32 rank copies and each sum-10 or sum-12 row one. The physical pair has margin **+0.000107 bits**; weights 8 and 16 missed this bound. Both this pair and the unpooled control fit **2,843 bytes** with digest label counts 52,640/48,960/52,751/43,224 and counter quotients satisfying \(\sum_i\lfloor c_i/65,536\rfloor\le103\). Quotients and remainders take \(2^{64}\binom{107}{4}\) states. The byte comes from packing. Both verify in **2,332 / 2,332** compressions, sign with **3,387,238 fixed** and \(E[2^{16N/3,744,996}]\le63,750.3361<65,536\), and generate keys in **355,071 / 395,263**. The 2,844-byte control has the same costs. No machine-cycle certificate is claimed. Arithmetic and counter-tail check: `pair.py:6`, `packing.py:5`; baseline: `F/Spec.lean:1571`, `F/Budgets.lean:418`.

**CHECKED: Comparison.** The passing point is 11 bytes above the 2,832-byte claim, which describes omitting guards at 0–10 and carrying five labels. The 2,833-byte claim describes grouped counter quotients and 8/16 initial subtrees. Neither text supplies a bound for these quartets. Sources: `2,832-byte claim:69`, `2,833-byte claim:19`.
