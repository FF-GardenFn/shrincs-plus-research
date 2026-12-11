"""Render the measured study; no search results or costs are inputs from text."""
from itertools import groupby
from math import isinf
import model as M
import solver as E
import layers as L
from diagnostics import TESTS
from export import H, btc, shape
from settings import *

def table(headers,rows):
    line=lambda a:'| '+' | '.join(map(str,a))+' |'
    return '\n'.join([line(headers),line(['---']*len(headers)),*(line(x) for x in rows)])
def sn(x):
    return '∞' if isinf(x) else f'{x:,.2f}'
def fmt_rule(m): return '(i)' if m==1 else '(ii)'
def fk(r):return f"{r['a']}/{r['k']}/{r['g']}"

def render(reg,rows,over,diag,ceiling):
    s=[]; A=s.append
    small=20
    def rr(q,f,m,fl):return rows[q,f,m,fl]
    best1=min(rr(small,'mixed',1,fl)['bytes'] for fl in FLOORS)
    best2=min(rr(small,'mixed',2,fl)['bytes'] for fl in FLOORS)
    A('# How small is a stateless SHRINCS signature at a shorter key lifetime?')
    A(f"**CHECKED — No searched family cuts the signature in half at 2^20 signatures per key.** "
      f"The shortest mixed signature is **{best1:,} bytes** with all five draft cost limits, or "
      f"**{best2:,} bytes** with twice the signing and key-generation allowances. Both exceed **{HALF:,} bytes**. "
      f"At that half-size limit, even the more generous mixed search tops out at **{ceiling['mixed',2]['reuse']:.2f} reuse bits**.")
    A("**Labels.** CHECKED means a program in this directory computed the numbers and passed its checks. "
      "Costs are SHA-256 compressions, not elapsed device time. DERIVED identifies conversions from those results. "
      "CITED identifies inputs from the [question](https://delvingbitcoin.org/t/3454/3), [task](README.md#smallest-signatures), "
      "[specification](../../spec/SHRINCS.md) and [studies](../../mixed-layers/RUNS.md). "
      "The label above a table applies to every entry unless its caption specifies a derived column.")
    A('## Regression before the sweep')
    A("**CHECKED.** With the original lifetime the parameterized code reproduces the published witnesses, including "
      "every unrounded numeric field in the [candidate ledger](../../mixed-layers/candidates.tsv). "
      "At each of the two reuse floors, the byte search admits the published mixed size and rejects size minus one. "
      "The supplied independent closed form agrees. Any mismatch raises an exception before the sweep.")
    A(table(['2^40 witness','Bytes','FORS a/k/g','Verify avg / max','Sign mean / P99','Stateless keygen','Reuse margin (bits)'],
            [[nm,f"{r['bytes']:,}",fk(r),f"{r['avg']:,.3f} / {r['max']:,}",f"{r['mean']:,.3f} / {r['p99']:,}",
              f"{r['kg']:,}",f"{r['reuse']-128:+.6f}"] for nm,r in zip(('Draft','Mixed, 128 floor','Mixed, draft floor'),reg)]))
    A(f"**CHECKED — exact comparisons.** Rule (i) uses the unrounded draft mean ({E.D['mean']:.9f}) and "
      f"average verification ({E.D['avg']:.9f}), and the integer caps above. Rule (ii) doubles mean signing, P99 signing and "
      f"keygen only. The floor called **draft** is the unrounded draft reuse exponent, {E.DRAFT_EXP:.12f} bits; **128** "
      "means 128 bits. The 128-bit lifetime union for honest failures is separate and identical at both reuse floors. "
      "The fixed-width primitive screen has zero extra margin in every row. "
      f"The exact doubled keygen cap is {2*E.D['kg']:,}. Increasing the draft-format top from height 9 to 10 would "
      f"cost {M.tree(M.DRAFT[0][-1][1].n,16,10):,}, one compression too many.")
    A('## Smallest signatures')
    A("**CITED definitions; CHECKED parameters and costs; DERIVED Bitcoin columns.** Stock uses ordinary FORS "
      "and one checksummed WOTS-TW radix across the key, with layer count and individual heights free as requested. "
      "The draft’s base_2b pads a partial final digit. Mixed permits independent T or fixed-sum C radix and offset at "
      "each layer, and ordinary or filtered FORS. A layer such as 8C5+31 means height 8, radix 2^5 and target 31 "
      "above the rounded central digit sum; T means checksum. Layers run bottom to top. In a/k/g, a is FORS height, "
      "k the number of trees and g the number of filter bits. All floors and lifetimes use the same draft cost reference.")
    A("**CHECKED table key.** Sign and verification means are rounded only for display. Abort is the exponent "
      "of the lifetime probability bound for any exhausted counter or filter; ∞ means neither can fail. "
      "Reuse margin is relative to 128. The last three columns and percentages are DERIVED; Schnorr equivalents are "
      "per payment at the stated **599 / 197 / 127** compressions per verification. "
      "[results.tsv](results.tsv) has nine-decimal means and exponents, raw reuse and both failure components, the cost caps, "
      "witness bytes, P2TR weight differences and full-block equivalents.")
    for q in BUDGETS:
        A(f'### CHECKED — lifetime 2^{q} signatures per key')
        data=[]
        for f in FAMILIES:
            for m in RULES:
                for fl in FLOORS:
                    r=rr(q,f,m,fl); b=btc(r['bytes'],r['max'])
                    data.append([f'{f} {fmt_rule(m)} {fl}',shape(r),fk(r),f"{r['bytes']:,} ({float(b['pct_of_draft']):.2f}%)",
                                 f"{r['avg']:,.3f} / {r['max']:,}",f"{r['mean']:,.0f} / {r['p99']:,}",f"{r['kg']:,}",
                                 f"{r['reuse']-128:+.6f} / {sn(r['abort'])}",
                                 f"{b['payment_wu']:,} ({float(b['payment_x_p2tr']):.2f}×)",str(b['payments_per_block']),
                                 ' / '.join(f"{r['max']/z:.2f}" for z in RATES)])
        A(table(['Family, rule, floor','Layers','a/k/g','Bytes (% draft)','Verify avg / max','Sign mean / P99',
                 'Keygen','Reuse margin / abort bits','Payment WU (× P2TR)','Pay/block','Max Schnorr eq.'],data))
    A('## If the key keeps signing')
    A("**CHECKED — total reuse exponent in bits, including the filter.** Higher is better; subtract 128 to get the margin. "
      "Each row keeps the exact suite selected above fixed as actual use grows. The source closed form is evaluated at the "
      "actual number of signatures, independently checked against a positive binomial sum. The two rightmost scenarios "
      "coincide for a 2^30 key. Entries printed as zero or as exactly g may hide a residual below the display precision. "
      "[beyond.tsv](beyond.tsv) gives the actual counts, exponents, margins and bit losses.")
    groups={}
    for z in over: groups.setdefault((int(z['log2_budget']),z['family'],int(z['cost_rule']),z['reuse_floor']),[]).append(z)
    data=[]
    for key,group in groups.items():
        q,f,m,fl=key;r=rows[key]
        data.append([f'2^{q}',f,fmt_rule(m),fl,f"{r['bytes']:,}",f"{r['reuse']:.3f}",
                     *(f"{float(x['closed_form_reuse_bits']):.3f}" for x in group)])
    A(table(['Budget','Family','Rule','Floor','Bytes','At budget','2×','4×','32×','1,024×','At 2^40'],data))
    crosses=sum(float(z[0]['closed_form_reuse_bits'])<128 for k,z in groups.items() if k[0]==20)
    A(f"**CHECKED.** Just doubling a 2^20 key’s usage puts {crosses} of its 8 selected witnesses below 128 bits; "
      "all eight fall below at four times budget. Reusing the key still further can cover nearly every FORS selector "
      "at a target address; then nearly all that remains of this term is the filter. This describes a raw attempt under "
      "the model, not the probability that an individual payment is forged. A stateless signer does not enforce a usage "
      "limit. All signatures under the same key count, including those made by restored or concurrent copies or never broadcast.")
    A('## What prevents half at 2^20?')
    A("**CHECKED — hold the half-size wire and all five cost caps fixed, then maximize the reuse exponent.** "
      "Search for a witness under the wire cap, raise the security threshold, and finally exclude every value "
      "strictly above the incumbent in the search arithmetic. The exponents were independently checked by closed form. "
      "These diagnostic witnesses deliberately fail the requested security floor.")
    A(table(['Family','Rule','Witness bytes ≤ 2,888','H; a/k/g','Best reuse bits','Shortfall from 128 (DERIVED bits)'],
            [[f,fmt_rule(m),r['bytes'],f'{H(r)}; {fk(r)}',f"{r['reuse']:.6f}",f"{128-r['reuse']:.6f}"]
             for (f,m),r in ceiling.items()]))
    A("**CHECKED — sensitivity of the actual minima.** Each cell is one *strictly shorter witness size* after "
      "changing just the named condition. A dash means the search found none; these witnesses are not necessarily "
      "the optima under the relaxation. Verify×2 doubles both verification caps; Sign×2 raises both signing caps again, with keygen fixed in each test. Removing the reuse "
      "floor leaves every cost and the lifetime failure screen intact. The last column drops only the counter-failure "
      "screen (stock has no counter). [sensitivity.tsv](sensitivity.tsv) gives the witnesses, costs and failures.")
    data=[]
    for f in FAMILIES:
        for m in RULES:
            for fl in FLOORS:
                r=rr(20,f,m,fl)
                data.append([f,fmt_rule(m),fl,r['bytes'],*(diag[f,m,fl,x]['bytes'] if diag[f,m,fl,x]
                            else ('n/a' if x=='no_counter_floor' and f=='stock' else '—') for x in TESTS)])
    A(table(['Family','Rule','Floor','Bytes','No Vavg','No Vmax','No Smean','No P99','No KG',
             'Verify×2','Sign×2','No reuse floor','No counter floor'],data))
    A("**CHECKED.** For mixed signatures, average verification excludes shorter rows in all four cells. P99 and "
      "the counter-failure bound each exclude shorter rows under rule (i) at both floors and under rule (ii) at the "
      "128 floor. Keygen alone also binds in the latter cell. At the rule (ii) draft floor neither P99 nor keygen "
      "alone buys bytes; raising both signing caps does. Removing maximum verification alone or mean signing alone "
      "never buys bytes here. The counter ablations apply the study's cost formula even to unacceptable reliability: "
      "a negative failure exponent means the unclipped union bound exceeds one. Such rows are not recommendations.")
    A("**CHECKED.** At the stock minima removing either signing cap alone buys no bytes: the checksum makes the "
      "signing tail close to the mean, and one cap backs up the other. Raising both signing caps while fixing keygen "
      "buys bytes in all four stock cells. Removing keygen alone helps at rule (ii), 128 floor. The reuse screen "
      "excludes shorter rows in every stock and mixed cell. Equal byte sizes at the two floors can mask different "
      "parameters: for example, the 2^20 rule (ii) mixed rows spend two more filter bits to keep the draft margin.")
    A(f"**DERIVED — the forum claim.** The threshold is floor(5,777/2) = {HALF:,} signature bytes. "
      f"The best 2^20 row misses by {best2-HALF:,} bytes and retains {100*best2/E.D['bytes']:.2f}% of the draft. "
      f"Its payment weighs {640+best2:,} WU versus {640+E.D['bytes']:,} for the draft. Halving the *whole payment* "
      "would require at most 2,568 signature bytes under this payment model. Neither rule nor either family reaches "
      "half. No mixed lifetime in [2^20, 2^40] qualifies: increasing q stochastically increases visits to the same "
      "target address and increases the exhaustion union. Its feasible set can only shrink. We did not search below 2^20.")
    A('## What counts as a stock parameter?')
    A("**CITED and CHECKED.** The draft text names one XMSS height and one WOTS radix; the task explicitly frees layer "
      "heights. The main stock column uses that freedom but keeps the single WOTS radix. To make the distinction "
      "auditable we also searched (L) a literal single-height, single-radix suite, and (T) the most permissive "
      "checksummed-only subset, with both radix and height free at every layer. Each uses ordinary, unfiltered FORS. "
      "These are restrictions of the same supplied algorithms. In each pair below the first value is L, the second T; "
      "full rows and overuse results are in [stock-controls.tsv](stock-controls.tsv) and "
      "[stock-controls-beyond.tsv](stock-controls-beyond.tsv). The half-size verdict is the same.")
    A(table(['Log₂ lifetime','(i) 128: L / T','(i) draft: L / T','(ii) 128: L / T','(ii) draft: L / T'],
            [[q,*(' / '.join(f"{rr(q,f,m,fl)['bytes']:,}" for f in ('literal','all-T')) for m in RULES for fl in FLOORS)] for q in BUDGETS]))
    A("**CITED and CHECKED — byte-aligned control.** The older [family study](../stateless-costs/REPORT.md) "
      "also called its unpadded, common-radix grid stock, keeping 1-, 2-, 4- and 8-bit digits only. The same control "
      "files include this restriction with free heights (no-pad) and with a single height (source-TW). The fully "
      "literal unpadded control at 2^20 gives, in table column order, "
      +", ".join(f"{rr(20,'source-TW',m,fl)['bytes']:,}" for m in RULES for fl in FLOORS)+" bytes.")
    A('## Accounting assumptions and search coverage')
    A("**CITED — work and encoding.** Fix 16-byte nodes, 128-bit uniform secrets, a 32-byte message, empty context, "
      "the other component’s root binding, cached SHA-256 prefix and HMAC pad states, no cached trees, and omission of "
      "the unused top suffix, tip and joins. Stateless keygen builds the top tree; work shared with the stateful path "
      "is excluded. The 17-byte wrapper is the path byte and randomizer. Each FORS tree reveals one secret and a full "
      "authentication path. Each checksum is computed from the actual padded digits. Mixed uses the proposal’s full "
      "stateless grind address (including keypair index), domain-separated roles and fixed suite per key; changing "
      "suites must not silently reuse seeds. No optional grinding to speed up ordinary stock verification.")
    A("**CITED model; CHECKED application.** For y chains the tip costs ceil((22+16y+9)/64); a radix-w tree of "
      "height h costs 2^h(wy+tip+1)−1. Verification includes four message compressions, forest and layer tips, "
      "remaining chains and joins; one extra test per counter. Signing includes three for the randomizer, four per "
      "message trial and one per counter trial, including successful trials. Geometric trials are independent in the "
      "honest-signing cost model; retain each winning digest. P99 is the least integer with survival ≤0.01 and includes "
      "the actual checksum suffix law on a T top. Means and P99 use uncapped geometric draws as in the study: for "
      "accepted suites the separately screened truncation probability is negligible at the displayed precision. "
      "These are honest-message costs, not timings or bounds for an adversarially chosen stream of messages.")
    A("**CITED security accounting; CHECKED at each q.** For independent uniform routes and FORS indices, "
      "R is Binomial(q,2^-H). Per fresh raw digest attempt, σ = 2^-g E[(1−(1−2^-a)^R)^k]. "
      "The filter tests disjoint unused digest bits and is charged once; it does not lower the honest address "
      "population. The exponent is −log₂ σ. The supplied closed form expands the kth power into k+1 terms; "
      "we evaluate it with high-precision Decimal, separately from the positive binomial sum used in the search. "
      "At high occupancy the latter starts at the mode to avoid underflow. No Poisson approximation or replacement "
      "of q by log₂ q. Re-signing an upper address authenticates the same child root.")
    A("**CITED reliability and fixed terms.** Sum (1−p)^65536 over all actual fixed-sum layers, counting multiplicity, "
      "add (1−2^-g)^(2^32) for a filter if present, then multiply by q. Require the negative base-two logarithm "
      "to be at least 128 bits. Fresh outputs *within* a grind are assumed; this union over signatures needs no "
      "independence between requests. Ideal addressed preimage/chain/FORS, tip and tree binding, uniform secret PRF "
      "seeds and randomizer keys, and matching an exposed fixed-sum word per raw hash retain the study’s 128-bit "
      "screen. The full digest has 256 bits, at least 256−log₂ q against any previous full digest; that is not extra "
      "credit on top of FORS. The minimum of these screens is not an exponent for a sum of forgery advantages.")
    A(f"**CITED Bitcoin inputs; DERIVED conversions.** One input and two outputs, a depth-one script path, 90 extra witness "
      f"bytes at one WU each, 550 other WU, P2TR key path {P2TR} WU, a {BLOCK:,}-WU block (thus {BLOCK//P2TR:,} P2TR payments). "
      "Payment weight = signature bytes + 640; block count uses integer floor with no coinbase, overhead reserve "
      "or transaction mix. Max Schnorr equivalents divide max signature verification, or the block total, by the "
      "supplied 599, 197 and 127 compression rates. These conversions are not independent hardware measurements or a fee forecast.")
    A("**CHECKED — wider grid.** Search every positive total height up to the 64-bit tree address plus a bottom height "
      f"of at most {E.HMAX} (1–{64+E.HMAX}, instead of 32–77), 1–{E.DMAX} layers instead of 3–17, and layer heights "
      f"1–{E.HMAX} instead of 1–13. The 1-layer case treats the bottom as the top. Enumerate all positive FORS heights/counts "
      "that can still fit signing work, wire and the digest, without the old count cap. The selector, tree and leaf "
      "fields are separately rounded to bytes; these and g bits must fit 256. Integer C offsets extend in both directions "
      "to the actual lifetime-dependent counter bound, not the old 2^40 bound. Both algorithmic endpoints g=0 and "
      "height/count 1 are legal where the layout permits them. At a fixed forest the smallest feasible g dominates larger g.")
    hits=[]
    for (q,f,m,fl),r in rows.items():
        if f not in FAMILIES: continue
        alpha={(x.m,x.b):x for x in L.alphabet(q,f)}
        for _,mode,b,sft in r['layers']:
            if mode=='C' and sft in (alpha[mode,b].lo,alpha[mode,b].hi): hits.append((q,f,m,fl))
    prim=[r for (q,f,m,fl),r in rows.items() if f in FAMILIES]
    geom=[('layer count',[len(r['layers']) for r in prim]),('total H',[H(r) for r in prim]),
          ('layer height',[h for r in prim for h,*_ in r['layers']]),('chain bits',[b for r in prim for h,mm,b,t in r['layers']]),
          ('FORS height',[r['a'] for r in prim]),('tree count',[r['k'] for r in prim]),('mixed filter bits',[r['g'] for (q,f,m,fl),r in rows.items() if f=='mixed'])]
    A("**CHECKED — primary winners span** "+'; '.join(f'{n} {min(v)}–{max(v)}' for n,v in geom)+
      f". {len(set(hits))} primary cells use a C offset at its single-counter admissibility limit. The byte and work "
      "bounds extend past the winners; stock g=0 is part of its definition. Widths 1–8 are considered at every layer. Checksummed "
      "widths 9–16 fail verification even for the full message digits alone; wider digits do not fit the format. "
      "For C, three full 9-bit digits bound peak target probability by 3/(4·512), and one full digit bounds it by "
      "1/1024 at larger widths: even the loosest lifetime counter screen rejects them. The counter ablation reopens "
      "width 9 and all mean-feasible offsets; an exact-composition count rules out widths 10–16 under the remaining "
      "verification and signing-mean caps. Even g=18 misses the largest primary P99 on filter trials alone. "
      "No arbitrary high edge was used as evidence of optimality.")
    A("**CHECKED — search and ties.** The original feasible witnesses bound search wires. For low total heights a "
      "Chebyshev bound can reject a forest but never certify it. For other candidates use the binomial PMF, with "
      "a conservative omitted-tail allowance of 2^-340. Enumerate layer multisets, every distinct top and every "
      "possible bottom if a digest boundary requires it. At fixed top and forest, taking the cheapest height increments "
      "minimizes the deterministic part of both signing costs. AM–GM, wire/verification bounds and a dynamic program "
      "over integer offsets prune branches. Negative lower-layer offsets are dominated; both signs are allowed on top. "
      "Admit only fully scored witnesses. Each size is witnessed and one byte less is excluded. Except for the two "
      "published ties retained for regression, select a minimum-mean witness at the shortest size, with deterministic "
      "tie ordering. Overuse is reported for these particular winners; other byte ties need not have the same reuse.")
    A("**Scope.** These are sizes found in the two requested families under one classical cost-and-reuse accounting, "
      "not security proofs, universal size lower bounds, standardized parameters, measured implementations or quantum "
      "security claims. Mixed fixed sums, offsets, full-address stateless grinding and filter security require review. "
      "No PORS, ranked/dense encoding, linked forest, short nodes, subtree search, packed/shared certificate, "
      "stateful-path change, tree cache or change to the payment script was assumed. "
      "See [RUNS.md](RUNS.md) for reproduction and [half-wire.tsv](half-wire.tsv) for the half-wire witnesses.")
    return '\n\n'.join(s)+'\n'
