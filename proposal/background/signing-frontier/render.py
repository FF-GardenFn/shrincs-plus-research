"""Render the report from the selected rows. All numerics come from this run or the stated inputs."""
from check import D, FLOORS, KG, MEAN, MULTS, OUT, P99
from solve import count, vmax, weight


def table(headers,rows):
    return '\n'.join('| '+' | '.join(map(str,row))+' |' for row in
                     (headers,['---']*len(headers),*rows))


def report(rows,bind,step,comparisons,certs):
    zero,high=FLOORS
    out=[]; add=out.append
    def pair(reg,m):
        return tuple(rows[reg,m,f] for f in FLOORS)
    h1,h4=(rows['V2',m,high] for m in (1,4))
    l4=rows['V2',4,zero]
    add('# What witness-paid verification buys a stateless signer')
    add(f"**CHECKED —** With the draft reuse margin, the shortest witness-paid signatures found are "
        f"**{h1['bytes']:,} bytes at 1×** and **{h4['bytes']:,} at 4×**. Block parity reaches "
        f"{rows['V1',1,high]['bytes']:,} and {rows['V1',4,high]['bytes']:,} bytes at those budgets. "
        "The signing P99 restricts all three regimes. Beyond 1.5×, block parity and the draft verifier caps "
        "select the same byte lengths at every sampled budget, though their verifiers do different work.")
    add(f"**DERIVED —** Against the {D['bytes']:,}-byte draft, V2 saves "
        f"{D['bytes']-h1['bytes']:,} to {D['bytes']-h4['bytes']:,} bytes at the draft reuse floor. "
        f"At the zero floor it saves {D['bytes']-rows['V2',1,zero]['bytes']:,} to "
        f"{D['bytes']-l4['bytes']:,}. The last budget step still buys "
        f"{step['V2',4,zero][0]} and {step['V2',4,high][0]} bytes respectively at the zero and draft floors.")
    first,last=(step['V2',m,high] for m in (1.25,4))
    add(f"**ESTIMATED —** At the draft reuse floor, moving from 1× to 1.25× under V2 returns "
        f"{first[2][0][2]:.0f} bytes per extra signing second on a Pi Zero 2 W and {first[2][-1][2]:.0f} "
        f"on an RP2350. Moving from 3× to 4× returns {last[2][0][2]:.0f} and {last[2][-1][2]:.0f}. "
        "This scales each device’s measured draft time by the change in actual mean compressions; "
        "the complete five-device comparison follows the frontier.")
    add('**CHECKED — Reproduction before the sweep.** The original search, with the floor applied only to reuse, '
        'found both published V0 byte minima. A separate traversal found a witness at each size and none shorter. '
        'The table uses the published representatives of those equal-size designs. Independent counts of wire '
        'fields, tree work, reuse and the probabilities on both sides of P99 agree.')
    add(table(('Floor (bits)','Bytes','Filter bits','Verify avg / max','Sign mean','Sign P99','Keygen','Actual reuse margin'),
              [(f'{f:+.6f}',f"{r['bytes']:,}",r['g'],f"{r['avg']:,.0f} / {r['max']:,}",f"{r['mean']:,.3f}",
                f"{r['p99']:,}",f"{r['kg']:,}",f"{r['reuse']-128:+.9f}") for f,r in zip(FLOORS,pair('V0',1))]))
    add(f"**CHECKED — Baseline and caps.** The draft costs {D['avg']:,.6f} / {D['max']:,} verify compressions, "
        f"{D['mean']:,.6f} mean signing compressions, {P99:,} at P99 and {KG:,} for stateless keygen. "
        f"Budgets multiply the requested rounded mean ({MEAN:,}), the discrete P99, and the stateless keygen "
        f"separately. The draft’s unrounded reuse margin is {D['reuse']-128:+.9f} bits; every winner at the "
        "requested +2.237718 also clears that unrounded floor.")
    add('**CITED — Bitcoin comparison.** One input, two outputs, depth-1 P2MR: 90 witness bytes beyond the signature '
        'and 550 WU for the rest. P2TR key path: 616 WU and 6,493 such payments in 4,000,000 WU. Tapscript credits '
        '50 plus witness bytes and charges 50 per signature check. A worst-case block can already require about '
        '80,000 Schnorr checks. The supplied compression equivalents per Schnorr check are 599 with SHA-NI, '
        '197 without and 127 in the draft.')
    add('**DERIVED — Pricing a signature of S bytes.** Its payment weighs S + 640 WU; let N = ⌊4,000,000 / (S + 640)⌋. '
        'V0 keeps both draft verifier caps. V1 tests N × Vmax ≤ 6,493 × 197. V2 tests 50 × Vmax ≤ 127 × (S + 140); '
        'there is no intermediate rounding of the witness’s purchasing power. Neither V1 nor V2 caps average '
        'verification. A filled block costs N × Vmax / rate Schnorr-equivalents. This models identical complete '
        'payments and leaves the remaining weight unused.')
    add('**CHECKED — Reading the three tables.** Bytes and mean / P99 (millions of compressions) are for the selected '
        'witness; × is the allowed work, not its measured consumption. “Unlocks” lists caps whose individual removal '
        'admits a strictly shorter signature at the same floor with every other cap kept. A = average verification; '
        'B = block parity; W = witness budget; P = signing P99. Two letters separated by a comma are two separate '
        'ways to improve. There were no other inclusion-minimal combinations. '
        '**DERIVED:** parentheses after bytes give the saving over the preceding row at the same floor, starting '
        'from the draft. [The full ledger](frontier.tsv) includes both verifier costs, keygen, floor and block conversions.')
    for reg,title in [('V0','draft average and maximum verification'),('V1','block parity at 197'),
                      ('V2','witness-paid at 127')]:
        add(f'**CHECKED — {reg}: {title}.**')
        lines=[]
        for m in MULTS:
            cs=[f'{m:g}×']
            for f in FLOORS:
                r=rows[reg,m,f]
                cs.extend([f"{r['bytes']:,} (−{step[reg,m,f][0]:,})",
                           f"{r['mean']/1e6:.3f} / {r['p99']/1e6:.3f}"])
            assert bind[reg,m,zero]==bind[reg,m,high]
            lines.append(cs+[bind[reg,m,zero]])
        add(table(('Budget','0 floor: bytes (step)','Mean / P99, M','Draft floor: bytes (step)','Mean / P99, M','Unlocks at either floor'),lines))
    add('**CHECKED — Where the savings stop.** No regime, at either floor, hits a byte plateau through 4×; the search '
        'does not locate a saturation point above 4×. V0’s average cap and V1’s parity cap each prevent shorter '
        'signatures at every sampled budget. Lifting just the mean or just keygen never buys a byte. P99 alone '
        'always can: the cheaper wire may belong to a different tree and filter, even when the displayed winner '
        'has headroom. Relaxing the draft reuse floor to zero buys bytes everywhere except V1 at 1×, where the '
        'wire is identical and the filter differs.')
    wa=[(key,r) for key,group,r in certs if key[0]=='V2' and group==('verify',) and r.get('family')=='PORS']
    add('**CHECKED — What binds under V2 depends on the forest.** For ordinary or filtered FORS with T/C layers, '
        'removing the witness limit never improves the shortest wire. Across the compared families it does at '
        '1.5×, 3× and 4×: the existing shape-filtered PORS comparator can use wide checksummed chains. With only '
        'the witness limit lifted, its byte lengths (zero / draft floor) are '+
        '; '.join(f"{m:g}×: "+' / '.join(f"{next(r['bytes'] for key,r in wa if key[1:]==(m,f)):,}" for f in FLOORS)
                 for m in (1.5,3,4))+'. At 1×, 1.25× and 2×, P99 is the sole unlock. '
        '[Shorter witnesses](sensitivity.tsv) document the cap-removal tests; none is used as a feasible row '
        'in its original cell.')
    add('**CHECKED — Why V2 can pass the old 4,971-byte result even at 1×.** The old single-cap search waived '
        'average verification while retaining the 2,792 maximum. The zero-floor V2 winner at 1× takes '
        f"{rows['V2',1,zero]['max']:,} in the worst case. It passes its witness budget and would fail that old maximum.")
    n=count(h4['bytes']); bc=n*h4['max']
    v2eq=[count(r['bytes'])*r['max']/127 for (reg,m,f),r in rows.items() if reg=='V2']
    add(f"**DERIVED — A block example.** The 4× V2 winner at the draft floor weighs {weight(h4['bytes']):,} WU "
        f"({weight(h4['bytes'])/616:.3f}× P2TR). A block fits {n} payments. With {h4['max']:,} compressions each, "
        f"this is {bc/599:,.1f} / {bc/197:,.1f} / {bc/127:,.1f} Schnorr-equivalents at 599 / 197 / 127. "
        f"It would fail V1’s parity test. Across all V2 winners the 127-rate range is {min(v2eq):,.0f}–"
        f"{max(v2eq):,.0f} equivalents per block: below the cited worst-case load, but different from the load "
        "of a block of ordinary P2TR payments.")
    add('**CITED — Timing anchors.** For draft stateless signing, fastest build on one core: Raspberry Pi Zero 2 W '
        '1.93 s; Pi Zero 3.91 s; ESP32-P4 4.89 s; ESP32-S3 5.79 s; RP2350 7.71 s.')
    add('**ESTIMATED — Bytes per extra second of signing.** For device time T and adjacent actual means μ₀, μ₁, '
        'use Δt = T × (μ₁ − μ₀) / μdraft, then (S₀ − S₁) / Δt. The draft time is the starting point for 1×. '
        'Entries are **bytes/s** when Δt is positive. A negative value marked **s** is time saved: the signature '
        'also shrinks, so there is no extra second to price. Each device is assumed to sustain its own original '
        'time per compression. A different mix of tree builds, chain walks, digit processing and counter trials '
        'can change cache use, branches and non-hash overhead; these are not measurements of new implementations. '
        '[Per-device means, signed time changes and higher-precision rates](marginals.tsv) are supplied separately.')
    for f in FLOORS:
        add(f'**ESTIMATED — Marginal rates, {f:+.6f}-bit reuse floor.** **DERIVED:** ΔB is the adjacent byte saving.')
        rr=[]
        for reg in ('V0','V1','V2'):
            for m in MULTS:
                db,dm,vals=step[reg,m,f]
                rr.append([reg,f'{m:g}×',db]+[f'{rate:,.1f}' if rate is not None else f'−{abs(dt):.3f} s'
                                               for tm,dt,rate in vals])
        add(table(('Regime','To budget','ΔB','Pi Zero 2 W','Pi Zero','ESP32-P4','ESP32-S3','RP2350'),rr))
    add('**CHECKED — Finite search.** T is checksummed WOTS-TW; C is the draft-style fixed-sum WOTS+C with a '
        'two-byte counter. Tried bits per digit 1–8, including padded final digits, mixed formats, every legal '
        'integer target shift and bottom/top choice up to cost equivalence. C8 fails the counter screen. Used '
        '3–17 layers of height 1–13, total height 32–77, at most 64 bits above the bottom; ordinary or filtered '
        'FORS height 1–20, count 1–159, filter 0–18. The three independently byte-rounded selector fields and '
        'the filter must fit 256 bits. For a fixed forest the least filter that passes the stated floor dominates '
        'all larger filters. This includes the homogeneous TW, padded-TW, T+gate, C and C+gate families. '
        'The old draft-only work pruning was replaced for this sweep. These are finite-grid minima, not a lower '
        'bound for arbitrary hash signatures or for parameters outside the implemented ranges.')
    add('**CHECKED — Other grids.** Searched the existing shape-filtered PORS with homogeneous checksummed layers, '
        'and direct ranked or ground ranked/dense/packed chains with ordinary FORS, in their native grids. '
        'At the broad primary byte/work cut the scan tested '+f"{comparisons['PORS']:,} PORS, {comparisons['rank']:,} "
        f"direct-rank and {comparisons['dense']:,} ground-rank candidate combinations. None can even tie a primary "
        'cell with unlimited signing P99, no abort constraint and an optimistic PORS average verifier. Thus no '
        'assumption about the security transfer of rank carries is needed for the frontier. For cap-removal '
        'comparisons the script prices any remaining candidate with its actual discrete signing law. It keeps '
        'the original moment bound for ordinary FORS in the ranked grid and the exposed-leaf union bound for '
        'PORS; the PORS shape test costs honest draws but earns no extra reuse credit. Only original pairings '
        'are compared; in particular there are no mixed C/PORS or ranked/filtered-FORS hybrids.')
    add('**CHECKED — Exclusions.** The second study calls its linked rounds and unused-subtree variants cost '
        'projections: their coverage recurrence does not establish adaptive binding for the port, and subtree '
        'keygen itself uses estimated search work. The named PORS+FP has no opening/length ledger there; the '
        'priced PORS comparator is different. Shortened nodes and board entries lack the required security or '
        'padded-SHA accounting. No shared certificates, tree caches, multi-input packing or stateful signatures '
        'enter this one-input stateless comparison. See the [mixed study](../../mixed-layers/REPORT.md) and '
        '[comparator study](../stateless-costs/REPORT.md).')
    add('**CHECKED — Which equal-size witness.** At V0/1× the two published witnesses represent independently '
        'recovered byte minima. Elsewhere the tie criterion is least actual signing mean subject to all caps; '
        'remaining ties use deterministic traversal. Device rates follow these witnesses. In particular a looser '
        'P99 can select a smaller, *faster on average* witness. The TSV encodes each layer bottom first as '
        '[height, T or C, bits per digit, target offset]. Radix is 2ᵇ; for C the target is the rounded-up '
        'centre of the padded digit sum plus the signed offset. FORS and filter parameters follow separately.')
    add('**ESTIMATED — Conditions of the cost model.** Counts assume 16-byte nodes and seeds, 32-byte caller '
        'message, empty context and binding to the other root; cached public-seed/HMAC pad states, separate '
        'addressed hash roles (including a full-address stateless grind), no precomputed trees. A derivation, '
        'chain step or binary join costs one SHA-256 compression; binding n tips costs ⌈(22 + 16n + 9)/64⌉. '
        'The wrapper is 17 bytes. The signer pays three compressions for its keyed randomizer, four per public '
        'message trial, one per C trial, retains successful digests, and skips the unused top suffix, tip and '
        'joins. Only the stateless top tree is charged to keygen. The successful randomizer is sent; the message '
        'filter does not add bytes. All timings and block equivalents assume the specified operation mix or '
        'conversion rates; block counts include no separate overhead beyond the supplied shape.')
    add('**ESTIMATED — Conditions of the security and tail models.** Use 2⁴⁰ requests, independent uniform '
        'routes and indices, fresh independent raw grind attempts, pseudorandom seeds and ideal addressed-hash '
        'binding. For FORS, R ∼ Binomial(2⁴⁰, 2⁻ᴴ) and the raw coverage bound is '
        '2⁻ᵍ E[(1 − (1 − 2⁻ᵃ)ᴿ)ᵏ]; the mixed model sums binomial masses and bounds the omitted tail. Require '
        'reuse exponent ≥128 plus the selected floor. Separately, the lifetime union of counter misses must '
        'be ≤2⁻¹²⁸: 2¹⁶ trials per C counter, 2³² per message search. Only reuse gets the extra floor. P99 is '
        'the least integer covering 99% of honest signatures under the study’s independent geometric draws '
        'including success, with four-compression message trials and the actual top suffix law; the negligible '
        'abort tail is screened separately. This is a classical parameter screen: fixed 128-bit targets still '
        'have zero reserve, the abort exponent is reliability, and neither the draft’s category target nor the '
        'screen proves adaptive or quantum security for these variants.')
    add('**CHECKED — Reproduction.** [Run ledger, search coverage and byte-for-byte instructions](RUNS.md).')
    (OUT/'REPORT.md').write_bytes(('\n\n'.join(out)+'\n').encode('utf-8'))
