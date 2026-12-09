"""Render the report from the search records. Run after search.py and round_check.py."""
from pathlib import Path
import json
from math import floor
ROOT=Path(__file__).resolve().parent


def table(fam,title):
    data=json.loads((ROOT/(fam+'.json')).read_text())
    lines=[f'**{title}**','', '| Verification ceiling | 1× signing | 2× signing | 4× signing |',
           '|:--|:--|:--|:--|']
    for rule,lab in [('abs','2,792'),('483','0.483/B'),('820','0.82/B')]:
        cells=[]
        for v in data[rule].values():
            if v is None:
                cells.append('No match')
                continue
            size,sc,vc,kg,d,h,top,enc,ft,*_=v
            geo=f'{d}×{top}' if h==d*top else f'{d}:{h}:{top}'
            param=f'{geo} · {enc} · '+ft.replace('rounds/','')
            cells.append(f'**{size:,}** / {vc:,} / {sc:,.0f} / {kg:,}<br>{param}')
        lines.append('| '+lab+' | '+' | '.join(cells)+' |')
    return '\n'.join(lines)


def render():
    parts=["""**At the original signing mean and 2,792-compression ceiling, the smallest stock signature found was 5,777 bytes.** CHECKED: with both verifier limits, a checksum-free one-time signature and a message filter reach **4,987 bytes**. That captures **790 of the 2,974 bytes** separating the proposal from the board (26.6%). A linked forest reaches **3,638 bytes** on the same cost screen: **2,139 bytes saved** (71.9%), **835 bytes still to go**. With only the absolute verifier cap it reaches **3,318 bytes**. Those forest savings are conditional on newer security accounting. No result here establishes 2,803 bytes at the proposal’s costs and security. The specification’s “about 15%” is an **ESTIMATED** comparison; the priced checksum-free combination saves 13.7%.

**Calibration (CHECKED).** One compression processes one SHA-256 block. Counts include the path indicator, randomizer and binding to the other public root. The message is 32 bytes with empty context. The public-seed and keyed-hash midstates are available; no tree is cached across signatures.

| Item | Reproduction from the stateless parameters |
|:--|:--|
| Wire | 1 + 16 + 16[10(13+1) + 5(35+9)] = **5,777 B** |
| Verify | Message hash 4; few-time forest (FORS) 140+3; five layers of 9 tree joins, 10 tip compressions and 45–510 chain steps: **467–2,792**. The checksum constrains the extrema. |
| Sign | Randomizer 3 + message hash 4 + FORS 245,753 + 5 × 292,351 − (9 + 10 + 267.122905) = **1,707,228.877**, rounding to **1,707,229**. Omit the unused top root. |
| Stateless keygen | A full top tree: 512(35 × 16 + 10) + 511 = **292,351**. Adding the depth-five stateful tree reproduces the published composite **309,054**. |
| Security | At 2⁴⁰ requests, a fresh address has visits R ~ Binomial(2⁴⁰, 2⁻⁴⁵). SPHINCS+ interleaved target-subset resilience gives E[(1−(1−2⁻¹³)ᴿ)¹⁰] ≈ `2^(-130.238)`. The 16-byte output caps the classical target at **128 bits**; **64 quantum bits** is the specification’s category target, not a quantum proof from this calculation. |

**Reading the grids.** Each cell is **bytes / maximum verification / mean signing / stateless keygen**, then parameters. All grid arithmetic is **CHECKED**; subtree search work is **ESTIMATED**. Means round only for display. The limits are alternatives; keygen is reported, not capped. CHECKED: 2,792/5,777 = 0.483295828. At 1× the stock minimum is **6,193** with both literal limits, **5,777** with the actual proposal ratio. Also imposing the original keygen ceiling keeps stock at **5,777** even at 4× with the actual ratio and absolute cap. Both **4,987** and **3,638** meet that keygen ceiling.

A tree entry is layers × height, or layers : total height : top height for a balanced mix of two heights. Tᵇ (printed T4, etc.) is a checksummed one-time signature with radix 2ᵇ. Cᵇ replaces the checksum with a two-byte counter: hash the child root and counter until the digit sum hits its target. “+offset” raises that target from its centre. FORS parameters are tree height / count / message filter bits. A filter requires that many zero bits; the signer varies the transmitted randomizer, paying for each trial. Verification tests it once.
"""]
    for f,t in [('TW','SLH-DSA algorithms; custom parameters (all winners use T4).'),
                ('padded-TW','Checksummed extension: also allow a final digit padded with zeros, as in SHRINCS.'),
                ('T+gate','Checksummed signature with filtered FORS.'),
                ('C','WOTS+C, the named checksum-free technique, with ordinary FORS.'),
                ('C+gate','SPHINCS+C-style combination: WOTS+C and filtered FORS.')]:
        parts.append(table(f,t))
    parts.append("""**Named PORS+FP.** The specification cites a paper but supplies no opening algorithm, distribution of proof lengths or cost ledger for that variant. The local PORS study prices a different construction.

| Verification ceiling | 1× | 2× | 4× |
|:--|:--|:--|:--|
| All three | not priced | not priced | not priced |

The comparator below opens a subset in one tree and shares its authentication paths. P means height / subset size / maximum internal joins / independent filter bits. Short openings have checked zero fill. The reuse bound gives away all previously exposed leaves; it takes no second security credit for selecting short proofs.""")
    parts.append(table('PORS','Shape-filtered PORS with checksummed signatures; comparator, not PORS+FP.'))
    parts.append("""R or G gives chain count / radix / remaining steps. R decodes a child root’s integer rank into a unique fixed-sum digit tuple. G tries counters until a rank fits; the accepted digest also supplies low bits of a sibling (a *dense label*). Counters are packed in their actual ranges. The round forest links small trees with chains on their edges. Its g is the message filter width; s counts sites where unused leaves let both half-roots agree on a byte.""")
    for f,t in [('rank','Fixed-sum ranks without a counter; ordinary FORS.'),
                ('dense','Ranked chains with optional grinding, dense labels and packing; ordinary FORS.'),
                ('rounds','Linked round forest; choice of one-time signatures. Cost projection.'),
                ('subtree','Linked rounds with subtree searches required. Cost projection; keygen is a mean.')]:
        parts.append(table(f,t))
    parts.append("""**Actual board entry and twice-hashed short nodes, at proposal security.** CHECKED: the 2,803-byte entry has a reported maximum of 2,299 and keygen of 394,955 in its block oracle. Literal per-byte caps allow 1,353 and 2,298; the board’s exact rate allows 2,299. Its 3,744,996 signing budget bounds an exponential moment, not a measured mean. Its classical forgery allowance is Q/2¹²⁷ for Q oracle calls. The entry’s frames, signing mean and a category-1 analysis of shorter labels are unavailable. The unfinished 2,822-byte design’s 2,314 verifier blocks become 4,608 if its complete frames are fed literally to padded SHA-256. Its family floor does not transfer.

| Verification ceiling | 1× | 2× | 4× |
|:--|:--|:--|:--|
| All three | not priced | not priced | not priced |

**Single changes, in order of practical priority.** Matched comparisons keep the original five height-nine layers, unless the row names another control. Δ is new minus old; a negative signing cost saves work. “B/100k” is bytes saved per 100,000 *added* signing compressions. New verifier logic is listed separately: a decoder can add no hashes and still cost consensus code and cycles. These gains cannot be added across controls.

| Priority and control | B saved | Δ mean sign | B/100k | Δ max verify | Added verifier work |
|:--|--:|--:|--:|--:|:--|
| 1. WOTS+C at radix 16 | 230 | −125,083 | saves work | −1,350 | One counter hash and sum test per layer; the stateful path already uses this rule. |
| 2. Filter 10 digest bits; remove one height-13 FORS tree | 224 | −20,483 | saves work | −14 | One bit-mask test. Alone this example misses the strict rate. |
| 3. Dense labels, given a ground rank | 9 | 0 | no added hashes | 0 | Splice 15 bits per layer. On the supplied F5 control, widening *existing* labels saves only 9 **bits**, or 1 wire byte; its decoder budgets up to 18,694 extra cycles over four layers. |
| 4. Pack those same counter ranges | 1 | 0 | no added hashes | 0 | Divide and range-check. No gain from repacking already full-width binary fields. |
| 5. Direct rank at radix 16: 35→34 chains | 80 | −43,463 | saves work | −1,500 | New bounded-tuple decoder; hard to justify for this gain alone. |
| 6. Filter shared PORS paths: 136→108 joins | 448 | +117,881 | 380 | −28 | Proof-shape count, traversal and canonical fill. |
| 7. Replace FORS by linked rounds | 1,376 | +391,430 | 352 | +385 | Largest single saving; 3.57 bytes per extra verifier compression, plus round routing, digit decoding and guards. |
| 8. Grind ranks: 27→24 radix-32 chains | 225 | +79,103 | 284 | −445 | Rank validity check and counter; before carrying sibling bits. |
| 9. Widen direct ranks: radix 16→25 | 400 | +460,675 | 87 | +625 | Same decoder concept; longer chains in every rebuilt leaf. |
| 10. Search one unused subtree, halves already built | 1 | +510 | 196 | 0 | Recover the other half’s byte; +510 mean top keygen. ESTIMATED. No grid cell improves over unsearched rounds. |
| 11. Hash twice at heights seven and eight | 0 | +28 | 0 | +10 | Keep 128 bits. If both heights lose a bit, **1 B** packs out, but security is CONJECTURE. The board’s 37 such bits are only 4.625 bytes of fields. |

For verifier simplicity, a digest mask comes first, then the counter and sum test. Rank tables and round routing are the expensive additions. For bytes per added signing compression, the shared-path filter leads the linked rounds; the rounds win on total bytes saved.

**What the search establishes.** CHECKED means the scripts reproduce a cost or bound under its stated assumptions. These are smallest *found*, not lower bounds. We searched equal layer heights for SLH-style designs and balanced heights for rounds; all layers share one chain format. The finite ranges are in [RUNS.md](RUNS.md). No discretionary padding or challenge keygen, cycle or signing-tail limit was imposed. Bounded searches can fail; the stock stateless path has no such failure.

Only the stock algorithm inherits the SLH-DSA analysis, and its parameters are still custom. Its hardware needs parameter support. WOTS+C has published analysis; this stateless adaptation is no longer FIPS 205. FORS rows assume pseudorandom independent selections and addressed-hash binding. The search bounds coverage by E[Rᵏ]/2ᵃᵏ. Filtered rows also assume fresh digest trials. Fixed sums prevent one word from dominating another; that alone is not a security proof. The round calculation checks the supplied coverage recurrence at the actual live population. **CONJECTURE:** adaptive binding and quantum security transfer to the research designs. Neither the recurrence nor the board certificate establishes that transfer.""")
    out='\n\n'.join(p.strip() for p in parts)+'\n'
    (ROOT/'REPORT.md').write_text(out)
    print('CHECKED wrote REPORT.md: ten numeric family grids and two unpriced grids.')


if __name__=='__main__':
    render()
