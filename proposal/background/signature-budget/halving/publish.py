"""Render the two reproducible Markdown documents from the checked records."""
import hashlib
import json
from checks import ROOT
from export import H, shape
from grid import FAMILIES, FLOORS, LIFETIMES, MULTIPLES, VERIFICATION
from settings import BLOCK, HALF, P2TR, RATES
import model as M
import solver as E

DEVICES=(('Raspberry Pi Zero 2 W',1.93),('Pi Zero',3.91),('ESP32-P4',4.89),
         ('ESP32-S3',5.79),('RP2350',7.71))

def table(headers,rows):
    def line(x):return '| '+' | '.join(map(str,x))+' |'
    return '\n'.join([line(headers),line(['---']*len(headers)),*(line(r) for r in rows)])

def pair(xs): return ' / '.join(xs)

def report(rows,diag,wide):
    q=20; m=8
    r=rows[q,'mixed','VU',m,'128']
    best=r['bytes']; same=[rule for rule in VERIFICATION
                           if rows[q,'mixed',rule,m,'128']==r]
    assert min(x['bytes'] for x in rows.values())==best>HALF and same==['V2','VU']
    dr=rows[q,'mixed','VU',m,'draft']
    stock=rows[q,'stock','VU',m,'128']
    cap=diag['VU','none','max_reuse_at_half'][1]
    ratio=r['mean']/E.D['mean']; wt=best+640; n=BLOCK//wt
    text=[f'''# What would it take to halve the stateless signature?

**CHECKED — No cell reaches {HALF:,} bytes.** At 2^20 signatures per key the minimum is **{best:,} bytes**, in the mixed family at 8× and the 128-bit reuse floor. The witness-paid rule (V2) and unconstrained verification (VU) select the same witness. At the draft reuse floor the grid minimum is {dr['bytes']:,} bytes; even the most permissive stock cell is {stock['bytes']:,} bytes. There is no qualifying combination to price on hardware.

**DERIVED —** Half means floor({E.D['bytes']:,}/2) = {HALF:,} **signature** bytes. The closest design misses by **{best-HALF} bytes** and retains {100*best/E.D['bytes']:.2f}% of the draft signature. Its payment weighs {wt:,} WU, versus {E.D['bytes']+640:,} WU for the draft. Halving the whole draft payment would require at most {(E.D['bytes']+640)//2-640:,} signature bytes.

**CHECKED — Why it misses.** Reverse the search: keep the wire at or below {HALF:,} bytes, all three 8× work caps and the honest-failure screen, remove the reuse floor and maximize the reuse exponent. Even under VU it reaches only **{cap['reuse']:.6f} bits**. This is an upper bound within the grid because VU admits every verification rule and mixed includes stock. The shortfall from the lower floor is **DERIVED {128-cap['reuse']:.6f} bits**. Removing verification alone cannot buy the missing bytes.

## The regression gates

**CHECKED.** Before any new grid search, [regress.py](regress.py) reconstructs the entire earlier [results.tsv](../results.tsv): all 40 V0 rows, both families and floors, both signing budgets, all five reference lifetimes. The exact TSV bytes match, including layer order, costs, tails, security and Bitcoin columns. At 2^40 the earlier run's two published V0/1× byte ties are retained only after admitting the published size and excluding every smaller size.

**CHECKED.** The same solver independently finds the following published 2^40 mixed rows at the draft floor, excludes a one-byte-shorter budget, and matches every layer, forest/filter parameter, mean/maximum verification, mean/P99 signing, keygen, reuse margin and abort exponent at the [frontier ledger](../../signing-frontier/frontier.tsv)'s precision.

{table(['2^40, draft floor','1× bytes','2× bytes','4× bytes'],[['V1, block parity','5,099','4,809','4,505'],['V2, witness-paid','4,925','4,539','4,265']])}

**CHECKED reference.** The draft is {E.D['bytes']:,} bytes, verification {E.D['avg']:.9f} average / {E.D['max']:,} maximum, signing {E.D['mean']:.9f} mean / {E.D['p99']:,} P99, and stateless keygen {E.D['kg']:,} SHA-256 compressions. The exact draft reuse exponent at its own lifetime is {E.DRAFT_EXP:.12f} bits. Thresholds use the unrounded model numbers. The published frontier used the rounded 1,707,229 signing mean and +2.237718 floor; retaining the exact earlier-run values here reproduces all six winners without changing a figure.

## Smallest signature in each cell

**CHECKED — bytes.** Every pair is **128-bit floor / draft floor**. Each multiplier applies simultaneously to signing **mean, P99 and keygen**; it is an allowance, not the winner's measured slowdown. The [full ledger](half.tsv) records one witness per cell: bottom-to-top heights, modes, widths, offsets, chain counts, integer targets, FORS and filter parameters, verification, signing, keygen, failure terms, reuse, caps at the actual wire, and payment and block costs.''']
    for logq in LIFETIMES:
        vals=[]
        for fam in FAMILIES:
            for rule in VERIFICATION:
                vals.append([fam,rule,*[pair(f"{rows[logq,fam,rule,mult,fl]['bytes']:,}" for fl in FLOORS)
                                        for mult in MULTIPLES]])
        text.append(f'### CHECKED — 2^{logq} signatures per key\n\n'+table(
                    ['Family','Verification',*[f'{mult}×' for mult in MULTIPLES]],vals))
    text.append(f'''**CITED rules; DERIVED application.** V0 caps routine average and maximum verification at the draft values. With size B and maximum V, V1 requires ⌊4,000,000/(B+640)⌋ × V ≤ {BLOCK//P2TR:,} × 197. V2 requires 50V ≤ 127(50+90+B). Both use worst-case verification, no average limit. VU caps neither. V0 and V1 are not nested: a shorter payment fits more copies in a block, so V1 can require fewer maximum compressions per signature than V0 allows. V1 and V2 use the candidate's actual B, including in a search below a larger byte limit.

## The closest design and its verification bill

**CHECKED.** At the 128 floor and 8×, {best:,} bytes use **{shape(r)}**, bottom to top: fixed-sum layers at heights {r['layers'][0][0]} and {r['layers'][1][0]}, with {pair(str(M.chain(mode,b,s).n) for h,mode,b,s in r['layers'])} chains and target sums {pair(str(len(M.digits(b))//2+s) for h,mode,b,s in r['layers'])}. Radices are {pair(str(1<<b) for h,mode,b,s in r['layers'])}. Total H={H(r)}. FORS uses {r['k']} trees of height {r['a']} and a {r['g']}-bit filter. Reuse is {r['reuse']:.9f} bits; the union-bound exponent for any honest exhaustion in the key's lifetime is {r['abort']:.9f} bits. Signing costs **{r['mean']:,.3f} mean / {r['p99']:,} P99**, keygen **{r['kg']:,}**, verification **{r['avg']:,.0f} average / {r['max']:,} maximum**. All these work counts are SHA-256 compressions.

**DERIVED.** One signature costs {pair(f"{r['max']/rate:.2f}" for rate in RATES)} Schnorr-equivalents at {pair(map(str,RATES))} compressions per Schnorr verification. A block fits {n:,} payments and costs {n*r['max']:,} compressions, or **{pair(f"{n*r['max']/rate:,.2f}" for rate in RATES)}** Schnorr-equivalents. At 197 this is {n*r['max']/197/(BLOCK//P2TR):.2f}× the P2TR block. The V2 maximum at this wire is {E.vmax_at('V2',best):,} compressions; the V1 maximum is {E.vmax_at('V1',best):,}.

**ESTIMATED — device context for the nearest design only.** Multiply the thread's draft timings (CITED, fastest reported build on one core) by the actual mean-work ratio, **DERIVED {ratio:.6f}×**. Neither the 8× cap nor the P99 is a timing multiplier. These suites were not run on these devices.

{table(['Device','Draft, s (CITED)','Nearest design, mean s (ESTIMATED)'],[[name,f'{s:.2f}',f'{s*ratio:.2f}'] for name,s in DEVICES])}

## What binds at the minimum?

**CHECKED.** For each tied rule and each floor, search *strictly below* its minimum with just the indicated change. A number is the size of one witness, not a new optimum; “none” excludes every shorter witness under that relaxation. [constraints.tsv](constraints.tsv) gives the witness parameters and costs at ledger precision. Removing the counter floor deliberately permits unreliable signers, and removing the reuse floor deliberately admits insecure designs.''')
    tests=[('no_mean','Waive signing mean'),('no_p99','Waive signing P99'),('no_kg','Waive keygen'),
           ('double_sign_only','Double mean and P99; keygen fixed'),('no_verify','Waive verification'),
           ('no_reuse_floor','Waive reuse floor'),('no_counter_floor','Waive counter reliability')]
    def cell(rule,fl,test):
        if (rule,fl,test) not in diag: return 'already free'
        a=diag[rule,fl,test][1]; return f"{a['bytes']:,}" if a else 'none'
    text.append(table(['Change','V2: 128 / draft','VU: 128 / draft'],
                      [[label,*[pair(cell(rule,fl,test) for fl in FLOORS) for rule in ('V2','VU')]]
                        for test,label in tests]))
    text.append(f'''**CHECKED.** At the {best:,}-byte minimum, P99 signing, keygen, reuse and counter reliability each exclude a shorter alternative. Removing mean signing by itself buys no bytes; removing V2 verification also buys none. These are tests of alternative designs, not statements that the selected witness saturates each cap.

**CHECKED — half-wire witness.** The best reuse at or below {HALF:,} bytes occurs already at {cap['bytes']:,} bytes ({shape(cap)}; H={H(cap)}; FORS a/k/g={cap['a']}/{cap['k']}/{cap['g']}). Its exponent is {cap['reuse']:.9f}, including the filter once; mean signing is {cap['mean']:,.3f}, P99 {cap['p99']:,}, keygen {cap['kg']:,}, maximum verify {cap['max']:,}. Searching again at the next larger representable reuse exponent finds no witness. This diagnostic still passes the lifetime exhaustion requirement. It fails both reuse floors.

## Verification of every unconstrained winner

**CHECKED average / maximum work columns; DERIVED block columns.** Each cell is a pair in **128 floor / draft floor** order. The work columns are compressions per signature, and the last three are *maximum* Schnorr-equivalents per filled block, rounded to the nearest whole equivalent. The block uses the particular winner's own size and payment count; the two members of a pair can have different counts. [half.tsv](half.tsv) retains the integer block work and nine-decimal conversions.''')
    vals=[]
    for logq in LIFETIMES:
        for fam in FAMILIES:
            for mult in MULTIPLES:
                rr=[rows[logq,fam,'VU',mult,fl] for fl in FLOORS]
                vals.append([f'2^{logq}',fam,f'{mult}×',pair(f"{z['avg']:,.3f}" for z in rr),
                            pair(f"{z['max']:,}" for z in rr),
                            *[pair(f"{(BLOCK//(z['bytes']+640))*z['max']/rate:,.0f}" for z in rr)
                              for rate in RATES]])
    text.append(table(['Lifetime','Family','Work','Verify avg','Verify max',
                       *[f'Block at {rate}' for rate in RATES]],vals))
    text.append(f'''## Assumptions and scope

- **CITED — suites.** [Earlier model](../REPORT.md), [mixed study](../../../mixed-layers/RUNS.md), [frontier rules](../../signing-frontier/README.md), and [draft](../../../spec/SHRINCS.md). Keep 16-byte nodes, independent uniform 128-bit secret seeds/keys, a 32-byte message, empty context and binding to the companion root. The 17-byte wrapper is a path byte and a 16-byte randomizer. Fixed suite per key, domain-separated roles/seeds and full stateless grind addresses including the keypair index; no extra suite tag or cross-suite seed reuse.
- **CITED — families.** Stock is ordinary FORS, checksummed WOTS-TW with one common radix, and free layer count and individual heights. Mixed includes stock, allows independent T or fixed-sum C widths/targets per layer, two-byte counters on C and ordinary or message-filtered FORS. Zero-pad the last partial base digit; compute the actual checksum law. Do not grind a stock message to shorten verification. No ranked/dense encoding, PORS, linked or shared certificates, subtree search, shortened nodes, stateful changes, tree caching or script changes.
- **CITED — costs.** Count SHA-256 compressions after cached public hash prefix and HMAC-pad states; do not cache trees. For n chains, tip cost is ceil((22+16n+9)/64); level height h and radix w cost 2^h(wn+tip+1)−1 for a full tree. Build the top tree for stateless keygen; exclude common companion-key work. FORS reveals one secret plus a full path per tree. Verification counts four message blocks, tips, suffixes, joins and one hash per C counter. Signing omits the unused top suffix, joins and tip, pays three for the keyed randomizer, four per filter trial and one per C trial, success included with digest retained.
- **CITED model; CHECKED tails.** Independent geometric trials for honest signing, with the true top checksum distribution (or constant fixed-sum suffix). P99 is the least integer with Pr(work > P99) ≤ 0.01. The cost calculation uses untruncated geometric draws while screening finite-range exhaustion separately. Neither P99 nor mean is an adversarial signing bound; maximum verification charges the full allowed suffix.
- **CITED security model.** Count every signature made under a key, including restored/concurrent copies and unpublished signatures; no stateless usage counter enforces q. Independent uniform routes and FORS selectors; at a fixed target R ∼ Binomial(q,2^−H). Per raw attempt, reuse probability is 2^−g E[(1−(1−2^−a)^R)^k]. The g disjoint filter bits do not thin the honest address count. Repeated upper addresses authenticate the same child root. Reuse bits are minus log₂ of this probability, not overall forgery bits. Ideal addressed preimages, tip/tree binding, PRF/randomizer keys and repeating one exposed C word each retain the fixed 128-bit screen; the full 256-bit digest gives at least 256−log₂ q against any prior full digest, with no added security credit. These separate screens are not summed into an overall bound on forgery.
- **CITED reliability.** Sum (1−p)^65536 over actual C layers including multiplicity, add (1−2^−g)^(2^32) if filtered, and multiply by q. Require the lifetime union to be ≤ 2^−128 at either reuse floor. Fresh outputs within a grind; no independence between signatures is needed for that union. Infinity in the TSV means no such failure, or no applicable verification cap in a cap column.
- **CITED Bitcoin and timing inputs.** One-input, two-output, depth-one payment, 90 extra witness bytes at one WU each, 550 other WU; P2TR weighs 616 WU. Floor the number of identical payments in 4,000,000 WU with no coinbase/overhead reserve or other transactions. A tapscript input buys 50 + witness bytes, at 50 per sigcheck. The thread's 599 / 197 / 127 rates are alternative conversions, not hardware timings established by this study. The [thread figures](../../signing-frontier/README.md) for devices are scaled only by mean compression count; traversal, grinding overhead, caching, accelerators and platform differences need not scale linearly.
- **CHECKED search boundary.** Search positive H up to {64+E.HMAX} (64 address bits above the bottom), heights 1–{E.HMAX}, and positive layer counts up to {E.DMAX} under a priced wire bound. The work in the sibling subtrees alone excludes height {E.HMAX} at 8× and height {E.HMAX+1} at 16×. There is no imposed H ≥ log₂ q: address reuse is priced explicitly. Search all affordable, digest-fitting positive FORS heights/counts and g; round selector, tree and bottom fields separately to bytes before assigning the filter. Use g=0 in stock; for mixed, at a given forest the smallest g meeting the floor dominates larger g. C offsets extend in both directions to the lifetime-dependent counter bound. Chain widths 1–8 are the published grid and the [implemented suite limit](../../../mixed-layers/impl/mixed.py#L58); some winners use width 8. We also tested the half-size conclusion beyond this edge: even an optimistic bound allowing every wider affordable checksummed radix leaves **{wide}** eligible wider-forest cases at {HALF:,} bytes, VU/8×/128 (see [width_bound.py](width_bound.py)). This extra exclusion concerns the half-size target; table minima are for the implemented widths.
- **CHECKED optimization and precision.** Enumerate layer multisets, top choices and admissible bottoms. At fixed top/forest allocate heights by cheapest tree increments; use verification bounds and integer offset allocation, then score each admitted witness. For every minimum, require a witness at its wire and exclude every wire up to one byte less. Prefer minimum signing mean among byte ties with deterministic enumeration; the two inherited published V0 regression ties are the stated exception. Compare unrounded caps/floors. Positive binomial summation uses a conservative 2^−340 tail allowance, with mode-relative weights at high occupancy. The checker separately evaluates the supplied high-precision Decimal closed form and checks the discrete signing-tail bracket; no value is fitted to a reference.

These are finite-family minima under one classical cost, reuse and reliability model. They are not a security proof, a general signature-size lower bound, standardized suites, a quantum claim, a fee forecast or measured timings for a new implementation. [RUNS.md](RUNS.md) gives the replay commands.''')
    return ('\n\n'.join(text)+'\n').encode()


def runs(products):
    obs=json.loads((ROOT/'observations.json').read_text())
    hashes=[[f'[{k}]({k})','`'+hashlib.sha256(v).hexdigest()+'`'] for k,v in products.items()]
    history=[['`'+z['command']+'`',z['exit'],f"{z['wall_s']:.3f}"] for z in obs['observed']]
    doc=f'''# Reproducing the half-size search

Run these commands from the repository root with CPython 3.15.2 and the [pinned draft](../../../spec/README.md) in `proposal/spec/SHRINCS.md`. The scripts use only the Python standard library. Use the same Python and libm to reproduce the last decimal places. Leave assertions enabled and use `-B` to avoid writing bytecode.

```sh
python3.15 -B proposal/background/signature-budget/halving/half.py --regression-only
python3.15 -B proposal/background/signature-budget/halving/half.py
python3.15 -B proposal/background/signature-budget/halving/verify.py
```

**Recorded runs (CHECKED).** {obs['environment']}. The times were measured in this repository and exclude interpreter startup. The ledger reads the [recorded times](observations.json) so that a replay reproduces it.

{table(['Command','Exit','Wall seconds'],history)}

**Outputs (CHECKED).** The generator completes the regressions and search before writing the files as UTF-8 with LF endings. The verifier rebuilds both TSVs, the report and this ledger in memory and compares their bytes. It independently checks the stored exponents, margins, grids, costs and conversions.

{table(['Product','SHA-256'],hashes)}

**Sources and checks.**

1. [regress.py](regress.py) uses the local [model](model.py), [layer allocator](layers.py), [cost audit](audit.py) and [solver](solver.py). It checks the [published mixed-layer candidates](../../../mixed-layers/candidates.tsv), reproduces all 40 V0 rows from [the parent study](../results.tsv) and matches six witnesses from [the signing frontier](../../signing-frontier/frontier.tsv). For the two published byte ties it first excludes every smaller size.
2. [grid.py](grid.py) runs the rectangular grid (3 lifetimes × 2 families × 4 verification rules × 4 signing budgets × 2 floors = 192 rows). Verified feasible controls bound the wire; stock also has a low-radix control for block parity. [solver.py](solver.py) may prune with the cap at the target wire, but checks V1 and V2 at each candidate's actual wire. A feasible size is accepted only after excluding the entire shorter interval. VU takes both verification bounds to infinity.
3. [diagnose.py](diagnose.py) searches for shorter witnesses at the nearest cells after changing only named limits. It also maximizes reuse subject to the half-wire cap: binary threshold probes, then a final infeasibility probe at the next representable exponent. [width_bound.py](width_bound.py) checks the width edge at the half-size target: all affordable wider T radices; no counter bytes/work, maximum possible top suffix saving and unrestricted bottom placement. A dynamic program minimizes lower-tree work over height and number of wire elements with a flag marking wider radices. Even these optimistic necessary conditions leave no forest at the target. Wider C modes cannot pass the lifetime counter bound: three full 9-bit digits bound point mass by 3/(4·512); at greater widths one full digit bounds it by 1/1024 for the widths affordable here.
4. [verify.py](verify.py) checks the reuse exponents and margins with `sigma` from the [local copy of conduition's closed form](closed-form-check.py). It uses at least 110 Decimal digits and a comparison tolerance of 2×10^−9 bits for the nine-decimal fields. The search uses a separate positive-term binomial calculation. For every distinct primary witness, [audit.py](audit.py) also independently counts chain-sum coefficients, tree and forest work, and evaluates both sides of P99 by direct geometric convolution with a tail bound. Unit labels in the report and the TSV labels distinguish CHECKED work, DERIVED conversions, CITED inputs and ESTIMATED device times.
'''
    return doc.encode()
