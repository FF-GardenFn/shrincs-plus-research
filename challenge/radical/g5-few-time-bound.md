# Efficiency bounds for a few-time layer

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

---

**CHECKED: Verdict.** **2,832 bytes** is the smallest four-layer signature supported by the figures in the export: the public claim reports verification at exactly **2,322/2,322 compressions** and keygen at **392,639/395,263**. Its code is absent; **2,844** is the accepted entry. The search found no passing point below 2,800. **PROVED:** The prior **2,764-byte** proposal fails its reuse allowance by at least **1.11 bits**. This does not exclude a different forest below 2,800. Sources: `2,832-byte claim:64`, `study input:22`, `g4-coupled-chains.md:37`.

**CHECKED: Rate denominator.** Let \(I=-\log_2 P(\text{covered}\mid\text{gate passes})\), for a fresh target at its position. The accepted rate is **113.785/50 = 2.276 bits per chain-format value**, but **113.785/54 = 2.107 per transmitted value**, or **0.2155 per verifier compression**. At 2,799 bytes the unchanged wrapper leaves 491 compressions and room for 51 values: the required rates are **2.231/value and 0.232/compression**. `study input:4`; `g3b-coverage-kill-test.md:16`; `leader-2844/RULES.md:139`.

**PROVED: Common-chain ceiling, including cover-free codes.** Suppose every signature opens the same \(n\) addressed chains, the target selects a word, and different histories may supply different coordinates. Allow arbitrary radices, checksums and correlations. For a fixed target digit let \(u\) be the probability one donor dominates it. Poisson thinning gives supply probability \(1-e^{-\lambda u}\). The supply events are increasing functions of independent Poisson counts of complete donor words, so their joint probability is at least their product. For a random target, each marginal tail rank \(u\) stochastically dominates uniform \([0,1]\), including ties. Jensen applied to the log product gives
\[
 I/n\le f(\lambda)=\int_0^1-\log_2(1-e^{-\lambda u})\,du .
\]
Thus \(I/V\le nf(\lambda)/V\); for a verifier hashing all \(n\) full endpoints, \(V\ge n/4\). Selecting different physical chains escapes this ceiling. `f1-shared-bottom-path.md:30`; `leader-2844/RULES.md:79`.

**PROVED: Addressed replay ceiling.** If repeating any of \(M\) opening patterns suffices, then \(I\le\log_2(1+M/\lambda)\): average \(1-e^{-\lambda p}\ge\lambda p/(1+\lambda p)\) over pattern masses \(p\), then apply Cauchy–Schwarz. For any distribution on the accepted shapes, \(M=2^{52}(375)240^9(1218)(510)=2^{150.9574}\). This bounds recodings on those shapes, not arbitrary oracle verifiers. Here `F/` denotes `leader-2844/submission/ShrincsGolfCandidate/F5_2871/`. `F/BgsCode.lean:35`, `F/BgsCode.lean:68`.

| CHECKED: Poisson mean | 8 | 4 | 2 | 1 | ½ |
|---|---:|---:|---:|---:|---:|
| Common-chain ceiling, bits/value | .297 | .587 | 1.085 | 1.783 | 2.618 |
| Accepted-shape replay ceiling, bits/value | 2.740 | 2.758 | 2.777 | 2.796 | 2.814 |
| Same ceiling, bits/compression | .280 | .282 | .284 | .286 | .288 |
| Accepted forest itself, bits/value | 2.108 | 2.241 | 2.345 | 2.427 | 2.493 |

**CHECKED: How close.** We reweighted the recurrence over subtree indices by Poisson mass. For a physical lower bound on coverage we counted only directly supplied coordinates or sibling blocks whose children were visited, required a matching initial subtree index, and discarded out-of-table cells. The upper bound includes recursive reconstruction and the occupancy tail. At mean eight these bracket **\(I\) between 113.8078 and 113.8126**. Using the contract history count and binomial position mass instead reproduces **113.78494**. The certificate is tight for this forest; its distance from the best possible addressed forest remains unknown. `F/OccLocal.lean:1145`; `F/OccDP.lean:296`; `F/Salt97/GateA.lean:34`.

| CHECKED: Alternatives at mean eight | Bits/transmitted value | Verifier compressions/value | Signer build |
|---|---:|---:|---:|
| Accepted linked forest | 2.107 | 528/54 = 9.78 | 637,183 |
| FORS, eleven height-14 trees | 114.853/165 = .696 | 168/165 | 540,664 |
| Shared binary multiproof, 12 of \(2^{17}\) leaves | 118.332/172 = .688 | 183/172 | 393,215 |
| 50 common radix-16 chains, remaining sum 375 | ≤.297 | 388/50 | 813 |
| 128 initial subtrees, one ordinary round removed | 108.20–108.23 bits / 52 ≈ 2.081 | 487/52 | 613,887 |

**CHECKED:** FORS averages \([1-(1-2^{-14})^r]^{11}\) over visits; the multiproof uses inclusion–exclusion over missed target leaves. The chain build is \(50(16)+13\). The row with 128 initial subtrees uses the same two-sided occupancy calculation above: the extra subtrees do not recover the missing round. `e4-families.md:35`; `F/Machine/BgsBuildOwnerProof.lean:216`.

**PROVED:** Pruning or choosing cover-free leaf subsets alone cannot reach 2.3 here. A binary multiproof with at most \(n\) transmitted secrets and siblings has at most \(n-1\) expanded parents. At each parent record “left, right, both”; fixed tree height makes the record decodable. There are fewer than \(3^n\) patterns. Replay therefore caps this class near **1.585 bits/value**, even with shared authentication. Chain-decorated siblings lie outside it.

**CHECKED: Position trade.** The table gives the smallest whole sizes found at each load tested. The first row is the prior packing result; the others are coverage and compression calculations, **not machine certificates or global optima**. All use \(2^{40}+2^{31}+2^{20}\) histories.

| Mean | Position bits | Initial subtrees / forest values | Conditional bits | Whole bytes | Verify / cap | Signing moment ≤ | Keygen |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 37 | 32 / 54 | 113.785 | **2,843** | 2,332/2,332 | 63,751 | 355,071 |
| 4 | 38 | 8 / 51 | 114.051 | **2,860** | 2,334/2,345 | 57,563 | 385,023 |
| 2 | 39 | 2 / 49 | 114.611 | **2,908** | 2,112/2,385 | 64,627 | 385,023 |
| 1 | 40 | 4 / 47 | 114.568 | **3,020** | 1,812/2,477 | 57,741 | 385,023 |

**CHECKED: Arithmetic.** The new rows use heights `10/10/9/9`, `10/10/10/9`, `11/10/10/9`; WOTS lengths `22/23/20/24`, `23/23/23/24`, `28/24/25/24`; radices `43/36/64/31`, `37/37/37/31`, `19/31/27/31`. The first two retain twelve rounds with the 71-word terminal; mean two uses ordinary round-zero caps. Mean one drops one ordinary round. Forest builds are **564,223 / 542,523 / 536,831**; total fixed signing is **3,439,851 / 3,564,071 / 3,500,011**. The calculation counted fixed-sum words by coefficient extraction and charged each scan \(pz/[1-(1-p)z]\), \(z=2^{16/3744996}\), multiplying by \(z^{\rm fixed}\). Gate probabilities are approximately **10.838 / 15.259 / 15.259** per million. Mean two and one beat 2.3/value locally; rebuilding the upper trees costs more bytes overall. `e1-floor.md:65`; `g3b-coverage-kill-test.md:41`; `F/Budgets.lean:163`.

**CHECKED: Public comparisons.** The 2,832 claim’s reported occupancy exponent gives **112.753/47 = 2.399** per chain, **112.753/51 = 2.211** including its subtree authentication path, at nominal load \(2^{40}/(992^2·512·416)=5.246\). The 2,833 claim exchanges 8/16 initial subtrees against 38/37 levels; its 172 nodes leave 48/49 forest values after WOTS and upper siblings. It reports 2,323 total compressions, without a comparable isolated coverage exponent. `2,832-byte claim:39,69`; `2,833-byte claim:19,53`.

**PROVED: Why 2,764 fails.** Condition on everything before the terminal, with \(m\) donors in its subtree. The old guarded terminal needs an exact leaf visit, probability at most \(1-(1-1/8)^m\). An exact new leaf **and rank** suffices, probability \(1-(1-1/284)^m\), since \(284=4·71\). Their ratio is at least \(8/284\) by concavity. Earlier supplies survive: visits to the terminal subtree are unchanged. The prior physical lower bound therefore transfers as \(2^{-107.51509}(8/284)>2^{-112.665}\), above the \(2^{-113.784}\) allowance. `g3b-coverage-kill-test.md:32`; `g4-coupled-chains.md:37`; `F/BgsCover.lean:30`.

**CONJECTURE: Line-routing proposal.** For **2,796 bytes**: remove one ordinary round, guard round zero with the existing middle code, and route index \((a,b)\) to \((e,ae+b)\) over \(\mathrm{GF}(16)\). Distinct subtrees then share at most one child. **CHECKED:** This costs 51 forest values, \(528-43-10=475\) forest compressions and \(637183-52480+32(345-303)=586047\) build blocks; whole verification is **2,279/2,293**. First count coverage from different donors at intersecting lines, allowing a different supplier per digit. A physical lower bound above \(2^{-113.784}\) kills it before implementation.
