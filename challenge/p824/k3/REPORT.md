**No 22-byte survivor: the reference family needs at least 2,815 bytes even with unlimited pad scans, or 2,820 under its published security accounting.**

This is a lower bound, not an attained size or a new machine certificate. It covers the 12-round forest, live populations `(992,992,512,416)`, four fixed-sum chain layers built in full from paired seeds, the reference salt, message gate and rectangular slot alphabets, and three one-sided pad searches. Chain counts, caps, sums, counter/carry radices and bit packing need not stay fixed. The separate shorter-tree test also allows rebalancing the heights. A different forest or a codec that creates new correlations is outside the floor. At 2,800 bytes the verifier must save **18** blocks; strictly below 2,800 it must save **19**.

**1 · What crosses the wire.** Let `M=136·2^120`, `C=136·2^121`, `I=146·2^121`. Their widths are 127.0875, 128.0875 and 128.1898 bits (logarithms of radices). These are design choices priced by the per-site security bound below. The public key (128 bits) and message (256) are inputs, not signature fields.

| Field | Count and exact representation | Why it is there |
|---|---|---|
| Forest chains | 1 terminal guard in `I`; 46 edges in `C` (11×4+2) | Prove the terminal leaf and the sibling depths of all 12 component-tree openings. The three codebooks have 402, 212, 171 words. |
| WOTS chains | 22,22,21,22 mids. One `I` slot/layer for the unique digit `w−2`, else index 0; remaining 83 in `C` | Fixed sums 418,418,471,418 make distinct words incomparable and fix verification work. Digits are **derived**, never sent. |
| Merkle siblings | Forest 4, HT 10+10+9+9. Of 42: 35 full `M`; slots 12,21 omit low 8 bits; four `⌊y/Tᵢ⌋`; top `⌊y/(128500·161)⌋` | One sibling per binary choice. Own half restores the low bytes; tag 4 supplies `y mod Tᵢ`; message carry and own half mod 161 restore the top. Top recovery: `q=161q′+[22(x−r) mod 161]`, `y=128500q+r<M`. |
| Salt and counters | Salt 96 bits; four counter radices `680443,680443,733984,2721772`; `T=(42681,42681,35297,42681)` | Salt protects the R97 line search; counter limits give WOTS miss exponents 23,23,30,92. |

Physical regions **2563+64+28+167**: low 120 bits of 134 chains and 37 siblings, minus the two bytes; top low96 + four low104 quotients; salt96 + 128 chain middle bits; then 181 mixed digits. In order: four counters, `111`, `209,209,253,209`, `64` (last six middle bits), `146⁵`, `136¹²⁹`, `136³⁷` (repeated radices). The last field uses 98.7036% of its capacity. Even global packing with exact quotient ceilings needs **22,576 bits rounded up**.

| Blocks | Verify, full path | Sign / keygen |
|---|---|---|
| Message | 1 salted digest; parse, carries and comparisons 0 | Sign: 1 salt PRF, 1/draw, at most 2²⁶ draws and 20 admitted attempts. |
| Forest | Round 0: `1+36+12+4=53`; middle: `10(1+27+10+4)=420`; last: `0+26+21+2=49`; 3 joins. Terms: embed, full active chains, revealed suffixes incl. guard, joins. | Per admission: terminal 43,264; ten middle 524,800; first 5,136; top joins 14 = **573,214**. |
| HT | Gate + chain sum + six-block leaf + joins: `1+418+6+9` twice; `1+471+6+8`; `1+418+6+8+1` (last is PK). | Top build `416·941+96·7+510=392638`; add `2t₃`, plus 1 final hash only for successful KG. Per visited layer: sibling `941,941,1109,0` + 1/counter draw. On hit add `933777,933777,567209,517`, plus `4t₀,4t₁` on the two lower builds. |
| Total / slack | **2,314 blocks, 2,294 calls**. `4121·2822−5024·2314=3926`: zero whole blocks spare. Cycle bound 548,465 (audit), 547,491 (image design), limit 564,400. | Audit **upper** moments, not measured means: KG 61,439.350445, sign 65,189.516609 (rounded up). Slack >4,096.649555 / 346.483391; **2,300 / 1,790** extra deterministic blocks, respectively. |

Here `t` counts nonzero trials, ≤32,767 even on exhaustion. A live leaf costs `⌈l/2⌉+l(w−1)+6`; a pad costs 1+6. These frames, full builds and digit sums are choices; their individual costs are forced once chosen. KG prices the base (≤60,884.278109 rounded up) times the stopped-search factor. Sign prices its prefix × top factor × `U₀` using the 20-row retry recurrence (`U₂₀=1`, `U₀=20357`); a revisited layer 0 costs up to 131,068 extra blocks. All-message failure is ≤`4·2⁻²⁹⁹+2⁻¹⁵⁰+2⁻¹⁴⁶+δpad < 0.531440·2⁻¹⁴⁵`, versus `2⁻¹²⁸`.

<div style="break-after:page;page-break-after:always"></div>

**2 · Security and exchange rates.** Both inequalities below are divided by `Q/2¹²⁷`; the allowance is 1. Let `A=Pmsg=186344290532972713410935843688803092197076992000/2¹⁷⁴`, `c=1/M+2⁻¹⁷⁹`, `L=12800000000/2²⁵⁶`, `μ=7465746508118/2¹⁶⁰`, `m₂=96617731098696604785280187/2²⁵⁶`. Columns use `(q,θ)=(65440,2⁻⁴⁶)` for `Q≤2⁹⁵` and `(2⁹⁵,2⁻⁷⁸)` above. Below 65,440 calls keygen precludes a win; at `Q≥2¹²⁷` the allowance is ≥1.

| Per-query term (multiply by 2¹²⁷ for the displayed share) | Small Q | Large Q |
|---|---:|---:|
| Non-message site `c`; clean pair `A²L/(4c)`; high-load mean `Aμ` | .941176471; .051476927; .006763636 | same |
| Early linear `θ/2⁹⁵`; quadratic `θ·Qmax/2¹⁹⁰` | .0000610352; .0000610352 | 1.4211e−14; .0000610352 |
| Full second moment `m₂/(θq)` | .000152659524 | 1.0831e−18 |
| Early and cascade exponentials, each `2⁻³⁶⁷/q` | 8.6488e−78 each | 1.4287e−101 each |
| Bad survivor keys `3·2⁻¹⁶⁰/q`; cap-to-plain `2⁻¹⁴⁵/q` | 5.3369e−15; 5.8293e−11 | 8.8162e−39; 9.6296e−35 |
| Half cascade `2⁻¹³⁶/q`; whole-key pads `2⁻¹⁵⁷/q` | 2.9846e−8; 1.4232e−14 | 4.9304e−32; 2.3510e−38 |
| **Unspent** `1−sum` | **>.00030820627913** | **>.00052193086370** |

Shares are rounded; holding the other terms fixed, each term has the same column's unspent allowance. The site maximum pays hidden input **and** fresh output, e.g. two ordinary chain atoms, seed + first-step atom, or `a+32768a²` at a hidden spine (`a=1/M+2⁻¹⁸⁴`). It is combined with message coverage through the displayed maximum bound, not added a second time.

| Exchange at this row | Exact debit or credit |
|---|---|
| One WOTS chain, same number of usable ranks | Keep the original rank prefix, hence **zero extra grinding**. Minimum common radix: A (layers 0/1/3) `22→21,w=52,V=477`: +59 verify, +147/leaf; B (layer 2) `21→20,w=64,V=578`: +107, +167/leaf. At unchanged heap-build cost live counts fall `992→857`, top `416→359`, B `512→444`. At **zero** extra verification instead: A `w=60,+315/leaf` (741/311 live); B `w=94,+767/leaf` (301 live). |
| Same cut, hold radix and sum instead | Per-fresh-address hit `123361·N/2¹⁴⁴`. Draws rise from 42,681.865 to 1,482,258.048 (A), or 35,297.661 to 1,345,933.020 (B). A cut packs to 2,806 B: its cap is **2,301**, so the minimum-leaf A/B cuts need **72/120** blocks freed elsewhere. |
| One HT level | Full-build savings at layers 0/1/2/3: **452416/452416/284160/151488**, plus the eliminated pad search where present; KG changes only at top. Verify saves **one** join. With the now-full smaller tree, ideal widths are **2808/2808/2807/2808 B**; all exceed their block caps (2303/2302). Coverage cost below. |
| One forest value, all 12 rounds | Remove the terminal guard, grant public leaf starts and retain 171 fixed-sum words. Two coordinates require both caps and the sum ≥170. Terminal verify **49→512**, sign **+218624**/admission, KG unchanged; **2806 B, 2777>2301** blocks. It also loses the same-leaf guard in coverage. |
| Reverse prices | **100 verifier blocks:** rate ceiling alone permits **976 bits** (`Smin(2214)=2700`); at the minimum-leaf exchange they finance one A cut, not two. **5% multiplicative sign moment:** 16,475 deterministic blocks, or **six more residue bits** (three per lower tree with longer caps); actual headroom buys **one bit**. **One security bit:** halving all label alphabets including seed projections, keeping carry divisors, packs to **2800 B**, 176 bits saved. The two coefficients become 1.915130/1.914917 against a relaxed allowance of 2; unchanged verification is still 18 blocks over. None is a fungible wire credit. |

<div style="break-after:page;page-break-after:always"></div>

**3 · Why the cuts fail together.** The following are necessary tests; a failed compression, mean or probability bound ends a candidate before an instruction count can certify it.

**WOTS and framing.** Even give away all 11 forest embeds (−11 verify, −41,216 sign/admission), every pad leaf/search, the top signing prefix and all four verifier leaf hashes. For `l` chains, total cap `g`, and sum `v`, balancing the caps maximizes the coefficient `n=[xᵛ]∏(1+…+x^c_j)`. Grant every rank a full `2⁻¹²⁷` hit mass and allow all words, including multiple exceptional digits. With live population `d`, minimize `d(g+⌈l/2⌉+⌈l/4⌉)+⌊2¹²⁷/n⌋+750v` over every `g,v,l` compatible with keygen and the budgets. The grind term is necessary: first success must use a fresh hit. Sum over four layers, add the compulsory builds and message draws, subtract 750 times the allowed chain work, and multiply by `1−2⁻¹²⁸`. With **≤86 chains**, `E[Csign]≥3,762,204` at 2800 B; with **≤85**, `≥3,946,195`. Both exceed 3,744,996 by Jensen. Even at 2822 B the first bound is 3,748,704. Shorter padding frames alone save 480 KG and 800 sign/full path, zero verify or wire; the relaxation already grants more.

**Forest versus height.** Any 37 binary levels have ≤2³⁷ slots. With the **unchanged** forest and only 2⁴⁰ openings, `2¹²⁷ A E[coverage] > 4.0296` already at that maximum. The count uses direct openings only, exact tree-index/rank intersections, binomial loads 0–26, and rounds every retained mass **down**. Higher arity cannot hold more leaves for a given worst-case sibling count (`b≤2^(b−1)`). At the one-level cuts the position counts are 108179488768 (0/1), 104798879744 (2), 128983236608 (3). To make even the raw mean fit, mean salt draws must exceed **3,898,938 / 5,132,176 / 874,137** respectively. The first two exceed the entire signing budget; at top, adding the reduced fixed build gives **>4,126,773**. This kills the proposed exchanges in this accounting, not by asserting a forgery.

| Other structural candidate | Wire and first fatal test |
|---|---|
| Infer a whole sibling; distribute the saving | Up to 16 B per sibling; one fixed-side scan succeeds with probability ≤`32768a < 1.813·10⁻³⁴`. For three separate agreements one must multiply their **moduli**, not their search times. With `R=32768`, a fresh terminal hit has probability ≤`1/m+2⁻¹²⁰`; a repeated miss cannot help. Pricing `(1−1/m−2⁻¹²⁰)^R` over 211288064, 212992 and one tree bounds the moduli by **256,271,301**. Even their product gains **less than one bit** over `256²·161`. |
| Correlate every level by matching lists of 64 candidates; carry one 6-bit leaf tweak/layer | Nominal **2800 B**. Even at one extra block/variant, **+26,208 KG, +183,456 sign** before internal joins; base KG ≥418,847 exceeds 395,263. No assumption that the lists actually match is needed. |
| One seed for a pair of WOTS starts | **2806 B**, +1 verifier expansion. Both paired digits must be `w−1`. Inclusion–exclusion over all pairs leaves mean draws **>16.34M (A), >31.85M (B)** at the tag-4 mass; sign alone fails. Trying to save one mid by using the BGS root as its chain start costs **568,055,074** blocks to build the other 991 roots in layer 0. |
| Strip salt or repack counters | Six salt bytes would turn the small-Q quadratic term alone into **2⁸²** allowances in the same R97 closure. Repacking the current fields saves **0 B**. For any retained gate `hT≤1`; the required miss tails force `cap≥T`, so `cap·⌈M/T⌉≥M`: counter and auth quotient cannot both be credited as savings. |

**Wire floor.** With ≥87 WOTS chains, the named fields require volume at least `I⁵ C¹²⁹ M⁴²·2⁹⁶/(128500·256·271·301)`, even dropping all counter overhead above that last inequality. Its base-256 log rounds up to **2820** (2819 even granting every chain a 128-bit slot). Even **without a trial cap**, a first match needs a fresh right-side word. Its probability is ≤`E[probes] · (1/m+2⁻¹²⁰)`. Grant each lower scan all 3,744,996 signer blocks and the top all 395,263 keygen blocks: replacing the three moduli by those budgets still gives **2815**. These are field-capacity bounds, not entropy bounds for arbitrary hash signatures.

[Reproduction commands and expected output](RUNS.md) · Reference specification · Security ledger.
