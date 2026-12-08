# Counter grids on the 2,871-byte F5 construction

Produced by GPT 6.2 Astra; kept as produced, not compiled in Lean.

## 1. DESIGN.

**CHECKED: The fixed-sum target is 2,864 bytes with the message carry, or 2,865 without it.** Width \(W=1{,}024\) works for both arithmetic budgets. If changing a digit sum is allowed, there is also a **2,863-byte** target: one fewer verification block pays for it. **OPEN:** None of these is a certificate. The main unresolved question is whether F5’s binding proof survives the signer discarding several real candidate trees. The validated entry is 2,871 bytes. `F5 result note 5:3`, `d1-f5.md:28`, `Spec.lean:1321`, `SecBlindGame.lean:212`.

**CHECKED: Path convention:** bare Lean paths below are relative to `claim-2871-F5/submission/ShrincsGolfCandidate/F5_2871/`; `C/` means `claim-2871-F5/`; `B/` means `leader-2881-accepted/submission/ShrincsGolfCandidate/Bgs4/`. `F5 note 3:3`, `grid note 4:4`.

**CONJECTURE: Private key definition.** In every tree \((i,a)\) of layers \(i=0,1,2\), designate the **fixed last real leaf** \(D_i=2^{h_i}-1\), chain 0. For candidate \(j\), its start is `loNodeC(H(qBlock1(w0PrfWots(i,D_i,0), a, skSeed.lo, skSeed.hi, j, 0, 0, 0)))`, with \(j\) a 64-bit word. The header retains the PRF tag, layer, leaf and chain. Row zero is byte-for-byte F5. Every other chain uses the old frame. The public step, leaf compression, merge and digest frames carry no \(j\). `Requests.lean:521`, `Requests.lean:557`, `Requests.lean:569`, `Requests.lean:578`.

**CONJECTURE: Canonical choice.** The lower tree address \(a\) determines one parent WOTS address: parent leaf \(a\bmod 2^{h_{i+1}}\), parent tree \(\lfloor a/2^{h_{i+1}}\rfloor\). In lexicographic \((j,c)\) order, take the first \(c<W\) whose digest of the **full** candidate root \(R_i(a,j)\) accepts the authentic parent sibling label. Exhaustion returns failure. The designated leaf’s one-time key is its ordinary vector of starts with chain 0 taken from this winning \(j\), including when that very leaf must sign. The choice depends on the key, oracle and tree address; it does not depend on the message or the descendant for which the opening is computed. Revisiting an address therefore uses the same key, child and receipt. `Spec.lean:84`, `Spec.lean:426`, `Spec.lean:444`, `Completeness.lean:490`.

**CHECKED: Parent order and the extra block.** F5 signs bottom-up: forest root, then signatures 0, 1, 2, 3. The machine builds the sibling leaf before each grind, then walks the tree, reusing that sibling and tapping the signing leaf. It hashes the last two children to a **256-bit root** before handing it upwards. The earlier note’s `[51,57,66,82]` stops at a root *child*. A grid row change costs one PRF, \(w_i-1\) steps, six leaf-compression blocks and \(h_i\) merges: **52, 58, 67 blocks** for grids 1, 2, 3, respectively; **47, 53, 62 hash calls**. There is no fourth grid. Each counter tried costs one more block and call. `d1-f5.md:51`, `Spec.lean:439`, `Spec.lean:544`, `Machine/HtSignProof.lean:83`, `Machine/HtSignProof.lean:108`, `Machine/HtTreeSignProof.lean:89`, `Machine/WotsLeafSignProof.lean:48`.

**CONJECTURE: New signer order.** Once the position is known, settle grid **3, then 2, then 1**, then run the ordinary 23-bit bottom grind on the forest root. A candidate tree needs its own WOTS keys, not the messages those keys will sign. Thus tree 3 fixes the target for choosing tree 2; selected tree 2 fixes the target for choosing tree 1; selected tree 1 fixes the target for choosing tree 0. This matters when the parent’s `auth[0]` is its own designated leaf: using its row-zero label would sign the wrong target. Verification still runs bottom-up. `Spec.lean:426`, `Spec.lean:449`, `Spec.lean:474`, `Spec.lean:492`.

**CONJECTURE: Cache plan.** Build each row-zero tree once. Keep the other endpoints of the designated leaf, its path siblings, the active leaf’s chain states and the authentication nodes needed for the output. On a change, overwrite the one chain and its ancestors, including any affected active authentication sibling. Retain the winning chain states if the active leaf is designated. With the message carry, build and retain both top halves **before** the salt walk; position bit 36 selects the opposite half. Charge up to \(20+808=828\) blocks to regenerate the selected top WOTS prefixes. There is no second top-tree pass and no persistent state. Keygen retains its original top tree: **355,071 blocks, 353,791 calls**. `d1-f5.md:59`, `Spec.lean:532`, `Spec.lean:1315`, `Machine/HtTreeSignProof.lean:62`, `C/ShrincsGolf/Programs.lean:46`.

**CHECKED: Completeness allocation.** F5 needs one oracle good for **every** message; it does not reject a path and draw another position. Over \(2^{37},2^{27},2^{17},2^8\) addresses, exponents **168, 158, 148, 137** suffice per address under F5’s allocation. The message walk needs 387 over \(2^{256}\) messages. The five contributions then sum to at most \(4·2^{-131}+2^{-129}=2^{-128}\). F5 actually proves `[501; 267,308,167,137]`. Keep \(2^{25}\) salt trials and \(2^{23}\) bottom trials; the row caps below preserve the three old upper trial totals. `C/RULES.md:106`, `Completeness.lean:654`, `Completeness.lean:751`, `Completeness.lean:819`.

**CONJECTURE: Why the row caps suffice.** Do not apply F5’s injectivity lemma to \((j,c)\): two different PRF frames can yield the same chain start, or two paths can merge. Fix the upper target and expose the lower candidate lazily. Until its first repeat at the *same addressed site*, its next changed-chain or path output is fresh. With fewer than 128 such outputs, at most \(2^{18}\) rows and point mass below \(2^{-127}\), a conservative conditional repeat bound is \(\delta=2^{-100}\). Count a repeat as a whole wasted row, not as a failed signature. The address miss bound is then \(((1-p)^W+\delta)^P\) for \(P\) rows. This needs a new lazy-oracle proof; conditioning on F5’s entire `nonGrind` table would be false for a table that makes all roots equal. `Completeness.lean:597`, `Completeness.lean:621`, `Completeness.lean:630`, `Rates.lean:492`, `Rates.lean:503`.

**CHECKED: Cutoff arithmetic.** With the row caps below and F5’s lower hit probabilities, the three upper miss exponents exceed **308.77, 167.55, 137.54**, including \(\delta\). Union over addresses needs no independence *between* addresses. `Completeness.lean:654`, `Completeness.lean:717`, `Completeness.lean:777`.

**CHECKED: Wire.** For \(k=\log_2 W\), retain `remMid:7, salt:129, ctr0:23`; replace `ctr1:24, ctr2Lo:20, ctr3:21` by three \(k\)-bit fields. Remove precisely quint **178**, the old high digit of `ctr2`; retain all **178 node quints**. The grid-only top field has \(159+3k\) bits. Repack and reject the unused tail interval; no row index or pad flag goes on the wire. `Digits.lean:73`, `Wire.lean:415`, `Wire.lean:675`, `Wire.lean:684`.

**CONJECTURE: Stacked codec.** In each WOTS digest, flatten the Merkle projection to \(X<5·2^{125}\). Reserve zero as invalid; for \(1\le X\le T_l C_l\), use \((X-1)\bmod T_l\) as label and \(\lfloor(X-1)/T_l\rfloor\) as fixed-sum tuple rank. The target is the remainder of the sibling’s 125 binary bits modulo \(T_l\); send the quotient and its original quint. Reject reconstruction overflow. The four slots are **5,15,25,34**. The message carry separately takes the low 16 bits of slot **41**, `auth[3][7]`, into `H_MSG.w0[48..63]`; mask those bits for the verifier’s gate test and restore them before the top merge. `d1-f5.md:45`, `d1-f5.md:59`, `d1-f5.md:63`, `Wire.lean:408`, `BgsCode.lean:366`, `SecCodec.lean:255`.

## 2. NUMBERS.

**CHECKED: Script inputs.** F5’s certified product is **62,105.126477 / 65,536**: **18,157.44 equivalent deterministic blocks** of room. The calculation retains its rounded deterministic, salt and bottom factors and replaces its three upper factors. For \(z=1.00000296145,\ r=(1-p)z\), a fresh row contributes \(pz(1-r^W)/(1-r)\) on success; continuing after a miss contributes \(z^d r^W\), where \(d\) is the full row-change cost. The script additionally allows \(\delta z^{W+d}\) for a wasted row. Row zero is already in fixed work; the winning digest is charged. The bounded scan costs no more than this recurrence. `Spec.lean:1324`, `Budgets.lean:136`, `Budgets.lean:149`, `Budgets.lean:415`.

**CHECKED: Every table entry is computed, conditional on the row law above.** `B` adds 9 binary label bits; `M` adds 10.610046 mixed-radix bits; `H` adds 16 message bits. Grid savings are \(65+\log_2 5-3k\) bits, and the original tail has 0.374871 bit slack. Byte columns are **bytes saved from 2,871**, rounded once over the entire wire. Moments are rounded to two decimals; `H` includes 828 blocks. `Digits.lean:224`, `DigitsCarry.lean:584`, `Wire.lean:680`, `d1-f5.md:14`, `d1-f5.md:45`.

| \(W\) | Row caps \(P_1/P_2/P_3\), including row zero | Grid bits | Grid | +B | +M | +H | +B+H | +M+H | Moment without / with H |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 262144 / 81920 / 32768 | 49.322 | 6 | 7 | 7 | 8 | 9 | 9 | 103186.37 / 103439.70 |
| 128 | 131072 / 40960 / 16384 | 46.322 | 5 | 6 | 7 | 7 | 8 | 9 | 78960.51 / 79154.36 |
| 256 | 65536 / 20480 / 8192 | 43.322 | 5 | 6 | 6 | 7 | 8 | 8 | 69799.71 / 69971.08 |
| 512 | 32768 / 10240 / 4096 | 40.322 | 5 | 6 | 6 | 7 | 8 | 8 | 65775.19 / 65936.67 |
| 1024 | 16384 / 5120 / 2048 | 37.322 | 4 | 5 | 6 | 6 | 7 | 8 | 63884.79 / 64041.63 |
| 2048 | 8192 / 2560 / 1024 | 34.322 | 4 | 5 | 5 | 6 | 7 | 7 | 62968.22 / 63122.81 |

**CHECKED: Reproducing script, run in memory.** The integer product charges each mixed sibling its own rounded-up quotient range. `Requests.lean:21`, `Wire.lean:408`, `Completeness.lean:654`, `Budgets.lean:224`.

```python
from math import prod
from decimal import Decimal as D, getcontext
getcontext().prec = 72
z = D(100000296145) / 10**11
T0=(8192,16384,8192,2048); Tb=(32768,65536,32768,16384); Tm=(45219,78382,45141,21997)
def size(W,T,h):
    n = 5**178 * 2**(136*126 + 38*125 + 129 + 23 - 16*h) * W**3
    n *= prod((2**125+t-1)//t for t in T)
    return ((n-1).bit_length()+7)//8
def factor(W,p,d):
    p=D(p)/10**9; r=(1-p)*z
    return p*z*(1-r**W)/((1-r)*(1-z**d*(r**W+D(2)**-100*z**W)))
for k in range(6,12):
    W=2**k
    m=2**14*D("1.4570")*D("1.4007")*D("1.1547")*prod(
        factor(W,p,d) for p,d in zip((12757,22152,45459),(52,58,67)))
    print(W,[2871-size(W,t,h) for h in (0,1) for t in (T0,Tb,Tm)],round(m,2),round(m*z**828,2))
```

**CHECKED: Verifier limit at every size reached.** With the original sums the grid needs one digest per layer and the same fixed-sum chain suffixes: **2,349 blocks**. For the following sizes the contract allows `floor(4121*S/5024)` blocks, on rejected inputs too. `Spec.lean:492`, `Spec.lean:1321`, `CarryFacts.lean:73`, `C/RULES.md:118`.

| \(S\) | 2862 | 2863 | 2864 | 2865 | 2866 | 2867 | 2868 | 2869 | 2870 | 2871 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Allowed blocks | 2347 | 2348 | **2349** | 2350 | 2350 | 2351 | 2352 | 2353 | 2354 | 2354 |

**CHECKED: Fixed sums.** The largest grid-only saving that fits the moment is **37.322 bits, four bytes**, at 1,024. Width 512 uses **19,387.64** equivalent extra blocks against 18,157.44 available. For **2,864**, choose **2,048 + binary labels + gate**: moment **63,122.81**, leaving **12,668.89** equivalent blocks. Width 1,024 reaches the same size with 7,789.03 left. **Without the gate**, choose **1,024 + mixed labels**: **2,865**, moment **63,884.79**, 2,349 of 2,350 verifier blocks. Neither choice needs a digit-sum change. `Budgets.lean:415`, `Digits.lean:65`, `Digits.lean:224`, `Spec.lean:1321`.

**CHECKED: Two distinct reasons to move a sum.** To buy a **verifier block**, change layer 0 from **419 to 420**: \(W=1{,}024+\mathrm{M}+\mathrm{H}\) then fits **2,863 bytes**, **2,348/2,348 blocks**, moment **64,103.74** rounded upward. Its lower hit rate is \(21967/10^9\), giving bottom failure exponent \(>265\); its label capacity rises to 45,522, so the old 45,219 labels still fit. To buy **signing moment**, layer 1 **494 to 493** instead makes \(W=512+\mathrm{B}\), no gate, fit **2,865**, **2,350/2,350** blocks, moment **65,486.18** rounded upward. The no-gate choice above has more room. `Digits.lean:65`, `Digits.lean:71`, `Digits.lean:420`, `DigitsCarry.lean:584`.

**CHECKED: Limit of that tuning result.** In this same cost model, even allowing all four sums to move, minimizing the product of the four search factors by dynamic programming over their total gives **67,179.42** at \(W=256\), subject to \(N_v\le2349\), before any gate surcharge; 64 and 128 change rows more often. At \(W\ge512\), reaching 2,864 **without** the gate would require \(\sum\log_2 T_l\ge66.3032\), hence \(\sum T_l\ge390,726\). Even ignoring row changes, the moment permits under 227,241: each geometric factor is at least \(1/[1-(1-1/z)T_l]\) using the lower fiber rates. Thus the sweep gives no 2,864 no-gate or 2,862 gated target merely by redistributing sums. This is a limit of the priced design, not a lower bound on other schemes. `Digits.lean:420`, `DigitsCarry.lean:584`, `Budgets.lean:149`, `Budgets.lean:415`.

**CHECKED: Cycles are a separate limit.** The parent exports **574,200**, not a transferable smaller bound. Its component bounds sum to **497,182**, leaving **75,618** at 2,864, **75,818** at 2,865 or **75,418** at 2,863 for net extra verifier work. A two-limb dense table as in the earlier study takes **785,584 bytes per image** and at most **536** digit-search comparisons. `Certificate.lean:56`, `d1-f5.md:24`, `d1-f5.md:65`, `Machine/HtVerifyProof.lean:2286`, `C/RULES.md:141`.

**OPEN: Machine qualification.** Prove the new codec, unranker, gate and failure branches under \(200S\); the comparison count is not a cycle proof. For signer termination, keep unranking out of the failed-digest loop. At \(W=1{,}024\) the caps permit at most **32,505,856 WOTS digest trials** and **1,285,967 extra row-change blocks** on any input. The old signer theorem is 35 billion cycles against \(2^{36}\); the new loop needs its own bound. `Machine/WotsEvalProof.lean:345`, `Machine/SignProof.lean:851`, `C/ShrincsGolf/Parameters.lean:52`.

## 3. PROOF OBLIGATIONS.

**CHECKED: What the parent plants.** The blind table stores **one answer per address**. A matching public frame gets that answer; a residual cached frame must neither match nor hit the planted output. Two matching frames at the same site are equal. The seed circuit has one zero-nonce wire per address. The upper receipt reads one planted child root, one authentic target, then a one-dimensional counter prefix. These are the assumptions the grid changes. `BlindCore.lean:471`, `SecBlindGame.lean:212`, `SecBlindGame.lean:1014`, `SecFinishBase.lean:325`, `SecCarrySites.lean:59`, `SecCarrySites.lean:182`.

**OPEN: The one new security lemma: selected-grid transfer.** For a bounded adaptive interaction, couple the real oracle to a monitor that keeps a cache keyed by the **entire wire**, and records one selected tree and receipt per reachable address. Off its binding flag the two executions must agree on public replies, signing successes **and failures**, billed calls and final verification. Only the selected WOTS opening and prescribed Merkle disclosures may become signing evidence. If \(\Phi(s)\) is the conditional probability of a binding threat already in the cache, require, at each reachable blind state,
\[
 E[\,1_{\rm newly\ flagged}+\Phi(s')\mid s\,]\ \le\ \Phi(s)+b .
\]
For a private grid scan \(b=0\); for a fresh public kind-9 digest \(b=rHi\); for another public frame use the existing frame bill, at most \(rHi+\mathrm{pairRisk}\). Replays use the cache. An equivalent proof can debit actual additional signer calls, but must exhibit the debit inside the same total \(Q\). `SecFinishWots.lean:506`, `SecFinishWots.lean:571`, `SecFinishTail.lean:814`, `SecFinishTransfer.lean:1721`, `Security.lean:219`.

**CONJECTURE: Digest part of the proof.** Fix the address identified by the queried frame \(q\), the higher tree and this address’s candidate-root sequence. Neither the target nor that sequence needs the answer to **this** kind-9 \(q\). Force *all occurrences* of \(q\) to fail and compute the first remaining winner \(u\). Whenever the real winner is different from \(q\), it is this same \(u\). If no such \(u\) exists the collision event is empty; otherwise a fresh `merkleWords(H(q))` must hit the single `merkleWords(H(u))`, of mass at most `merkleMass ≤ rHi`. A rejected row cannot contain that same accepted digest at the authentic label; a repeated root replays identical counters. This extends F5’s omit-one-query proof without a factor \(W\) or \(P\). The broad old statement that *any* kind-9 update preserves *every* target must be weakened to the required layer/address dependency. `SecCarryHit.lean:91`, `SecCarryHit.lean:97`, `SecCarryHit.lean:165`, `SecFinishTransfer.lean:1575`, `Rates.lean:518`.

**OPEN: Why that sketch does not prove the whole lemma.** Losing chains, six-block leaf frames and Merkle paths reuse the winner’s **public headers**. The verifier cannot select a private version from the header. Planting independent answers at `(site,j)` can give two answers to the same wire; exposing every losing label can charge many guesses for one public query. Conditioning on the winning row also does not leave a manifestly independent planted table. A proof must keep shared wires consistent, replay adversarial prequeries and repeated signing addresses, and charge only a threat to the selected opening. The honest-row \(\delta\) is **not** a security allowance. `SecBlindGame.lean:219`, `SecBlindGame.lean:406`, `SecFinalTransfer.lean:57`, `SecFinalTransfer.lean:75`, `SecPlantedTransfer.lean:269`, `BlindCore.lean:797`.

**CONJECTURE: Restatements once that lemma exists.** Change `SecCarrySites/Early` to use selected roots, authentic sibling labels, a lexicographic stop and winner-only chain disclosure; retain zero as the invalid early receipt. In `Extraction` and `SecCarryWidth`, compare the forgery with the selected canonical chain and path; the fixed-sum incomparability argument and projection widths survive. Change `SecFinishMid/Tail`’s cost and replay, `Inv`’s exposure invariant, `Transfer/Wots`’s cache potential, `Bgs`’s **WOTS** `GrindPrefix`, and `SecFinish`’s final audit. A hit at \((j,c)\) bills \(jW+c+1\) digest calls; exhaustion bills \(PW\), including cached repeats. `Security.entries` and the image lower bound must agree on the new order. `CarryFacts.lean:53`, `SecCarryEarly.lean:22`, `SecCarryWidth.lean:59`, `SecFinishMid.lean:811`, `SecFinishInv.lean:567`, `SecFinishBgs.lean:1938`, `SecFinish.lean:1621`, `Security.lean:26`.

**OPEN: Message gate, separately.** Grid alone leaves `SecAdvance*`’s salt walk and `SecCoverage`’s decoded forest experiment intact. For the gated stack, XOR bits 48–63 with the authentic opposite top child selected by position bit 36. This involution preserves the honest decoded field and fiber count. The new argument must transfer **raw prequeries, failed salt trials and the memoized prefix**, and show that a forgery restoring the wrong sibling incurs binding loss. Just masking the verifier gate admits \(2^{16}\) labels where the original admitted one. `BgsCode.lean:801`, `SaltTape.lean:269`, `SecAdvanceBase.lean:156`, `SecAdvance.lean:280`, `SecPlantedTransfer.lean:208`, `SecCoverage.lean:146`.

**CHECKED: Numeric security room.** In units \(U=1/(5·2^{256})\), `rHi=(8·2^128+45)U`, `rLo=(2·2^128−45)U`; **their sum is exactly \(2^{-127}\)**. A Merkle-point charge is only \(13U\) below `rHi`. For \(K=353791\le Q<2^{127}\), the unrounded rebate is \(K·rHi-(Q-K)·3/2^{256}\), not another per-query coefficient. Repricing the actual occupancy integer would free **0.02646886% of the total coefficient**; the exported split frees zero. `BlindCore.lean:69`, `Rates.lean:443`, `Rates.lean:466`, `Rates.lean:569`, `Rates.lean:590`, `Security.lean:219`, `OccDP.lean:279`, `OccNumeric.lean:30`.

**CONJECTURE: Leave `Occ*` untouched.** Keep the old decoded forest law as the reference: same \(2^{37}\) positions, same forest fields, same tape of attempts, no filtering to signatures whose grid succeeded. The gate wrapper must transport that law. Neither variant needs new occupancy tables or replay witnesses. `SecCoverage.lean:13`, `SecCoverage.lean:212`, `OccComplete.lean:2269`.

## 4. PORT MAP.

**CONJECTURE: Proposed modules in dependency order.** The ranges estimate changed or added hand-written Lean lines, not measured diffs. The new definitions can be stated separately from the modules that use them. F5 already separates pure proofs from machine images through parameterized refinement propositions. `CarryFacts.lean:22`, `Certificate.lean:1`.

| Package | Proof target | Estimated lines |
|---|---|---:|
| CONJECTURE 1 · Primitives | `Requests`, `SecCodec`, `Digits`, `DigitsCarry`; nonce-frame injectivity, target codec, fixed-sum rank/unrank, fiber bounds, zero sentinel. `Requests.lean:578`, `DigitsCarry.lean:584` | 700–1,600 |
| CONJECTURE 2 · Scheme and wire | `Spec`, `Wire`, `CarryFacts`, optional `BgsCode` gate wrapper; selected-tree recursion, honest verification, call counts, both codec inverses and malformed-tail rejection. `Spec.lean:1119`, `Wire.lean:1083`, `Wire.lean:1192` | 900–2,000 |
| CONJECTURE 3 · Honest bounds | `Completeness` then `Budgets`; lazy row-repeat bound, address union, conditional moment product, gate prepass and verifier ceiling. `Completeness.lean:786`, `Budgets.lean:378` | 500–1,200 |
| CONJECTURE 4 · Gate transfer | `FoldScan`, `SaltTape/Prefix/Charge/Ledger`, `SecAdvanceBase`, `SecAdvance`, `SecCoverage` require the raw-query transfer to the unchanged forest certificate. The fallback does not need this transfer. `SaltTape.lean:269`, `SecCoverage.lean:177` | 0 grid-only; 800–2,000 gated |
| CONJECTURE 5 · Grid binding | `BlindCore`, `SecBlindGame`, `SecFinalTransfer`, `SecPlantedTransfer`, `Extraction`, `SecCarryHit/Width/Sites/Early`, `Security` interfaces. The final audit requires a selected-grid lemma compatible with the existing `Rates`. `SecFinalTransfer.lean:75`, `SecCarryHit.lean:97`, `Security.lean:172` | 2,000–5,000 |
| CONJECTURE 6 · Final security | The chain `SecFinishBase → Mid → Tail → Inv → Transfer → Wots → Bgs → SecFinish` must discharge the terminal audit, including failures and strong freshness on old messages. `SecFinishTransfer.lean:1`, `SecFinishWots.lean:1`, `SecFinish.lean:1906` | 2,000–5,500 |
| CONJECTURE 7 · Images and keygen | Recover image emitter and layout; `Machine/Images`, `AutoLayout`, `Base`, `CommonHelpers`, `KeygenProof`. Retain the keygen bytes and re-establish layout, output, calls and blocks. `Machine/Images.lean:443`, `Machine/KeygenProof.lean:1541` | 150–500 plus generated slices |
| CONJECTURE 8 · Codec and verifier | `Machine/SigCodecHelpers`, `PackSigNodes/Proof`, `UnpackSigTail/Proof`, `WotsEvalProof`, gate `UnrankProof/DecodeHMsgProof`, `HtVerifyProof`, `VerifyProof`; prove bounds on rejects as well as accepts. `Machine/SigCodecHelpers.lean:40`, `Machine/VerifyProof.lean:536` | 1,800–4,500 |
| CONJECTURE 9 · Signer and certificate | `Machine/WotsLeafSignProof`, `HtTreeSignProof`, `HtSignProof`, `SignProof`; prove cache contents, row updates, prefixes, failure costs and termination. The certificate combines these results through `Certificate`, `C/submission/Solution.lean` and `claim.json`. `Machine/HtSignProof.lean:8`, `Certificate.lean:66`, `C/submission/Solution.lean:19` | 2,000–5,000; 30–100 for exports |

**CHECKED: Contents of the export.** `Machine/Images.lean` contains instruction words and data, names the absent `asm_f5_2871.py`, and gives exact lengths: keygen **208 instructions**, sign **1,473**, verify **1,193**; sign and verify each carry **848 data bytes**. `AutoLayout` gives scratch addresses, PC labels, literal function slices and kernel-checked `CodeAt` witnesses. It is not relocatable assembly. `Machine/Images.lean:6`, `Machine/Images.lean:469`, `Machine/AutoLayout.lean:7`, `Machine/AutoLayout.lean:556`.

**CONJECTURE: Reconstruction procedure.** Disassemble the three word arrays, recover labels, call conventions, stack frames and HASH/HALT sites, and first re-emit the original images exactly. Patch the routines, resolve branches and calls, lay out tables and scratch again, recompute `dataBase` and stack bounds, then regenerate slices and `CodeAt` proofs. Reuse `symRun_reloc` for unchanged PC-independent blocks; redo symbolic execution, memory preservation and loop invariants for changed blocks. Recalculate admission and \(A\) from the actual images. At the existing 16 byte literals per line, the dense table alone would add **49,099 generated lines** if emitted literally. `C/RULES.md:175`, `C/RULES.md:197`, `Machine/Images.lean:17`, `Machine/Base.lean:584`, `Machine/WotsLeafSignProof.lean:37`, `Machine/Images.lean:463`.

## 5. COMPARISON AND DESIGN CHOICES.

1. **CHECKED:** Bgs4 already has secret-pad machinery, but the accepted base’s existing pads are **top-only**; its lower layers have 512, 512, 1,024 real leaves. The proposed lower grid reserves leaves there. `B/Params.lean:59`, `B/Scheme.lean:434`, `a2-architecture.md:28`.
2. **CHECKED:** The Bgs4 design prices a private pad and path to the handed-up children at **9, 9, 10 blocks**; F5 changes a real chain and hands up a hashed root, at **52, 58, 67**. `a2-architecture.md:32`, `Spec.lean:439`.
3. **CHECKED:** Bgs4 can abandon an exhausted path and memoize the failure. F5 must cover every address; its larger row caps buy that guarantee. `B/Scheme.lean:636`, `B/Scheme.lean:722`, `Completeness.lean:751`.
4. **CHECKED:** The carry1 Bgs4 verifier’s **2,352** blocks impose a **2,868-byte floor**; F5’s **2,349** impose **2,864**. Carry1 has the more advanced port; the 2,871 F5 parent has passed validation. `carry1/SPEC.md:29`, `grid note 4:9`, `F5 result note 5:3`, `Spec.lean:1321`.
5. **CONJECTURE:** Selected-grid transfer on one F5 address is open. If it holds, the design is **1,024 + mixed labels**: it gives a **2,865-byte fallback** without depending on gate security, **2,864** with binary labels and the gate, and a priced route to **2,863** with mixed labels, the gate and one sum change. `SecFinishWots.lean:506`, `SecFinish.lean:1621`, `Digits.lean:71`.
