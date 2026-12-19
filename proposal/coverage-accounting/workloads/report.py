"""Explicit computed sentences and table rows, plus the fixed numbered lines."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import re
import sys
from givens import GIVENS

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from page_markup import page_text

if not __debug__:
    raise RuntimeError('Run without -O')


def row(*cells):
    return '| '+' | '.join(map(str,cells))+' |'


def table(headers,body):
    return '\n'.join([row(*headers),row('---',*['---:']*(len(headers)-1))]+body)


def bounds(v):
    a,z=v
    return str(a) if a==z else f'{a}–{z}'


def window(x,peak=True):
    z=x['peak_index']
    return bounds(x['visit_window_90'])+(f' / {z}' if peak and z is not None else '')


def claims(data,checks,tests,run):
    f,p,b,c,g = run.FORS,run.PORS,run.BP,run.CH,run.GS
    schemes = (f,p,b,c,g)
    names = {f:f,p:p,b:b,c:c,g:'BGS-CC'}
    rows = [x for x in data if x['curve']=='exact']
    main = {(x['scheme'],x['name']):x for x in rows if (x['b'],x['c'])==run.MAIN}
    ref = [x for x in main.values() if x['reference_source']=='scheme folder']
    assert {s.key for s in run.cat.settings()}==set(main)
    assert len(data)==len(main)*len(run.SWEEP)*len(run.KINDS)
    assert len({(x['scheme'],x['name'],x['curve'],x['b'],x['c']) for x in data})==len(data)
    assert all(F(x['change_interval'][0])>0 and F(x['log2_ratio_interval'][0])>0 for x in data)
    app = [x for x in main.values() if x.get('appendix_table') and x['scheme']==p]
    assert set(run.cat.TIMING)=={x['name'] for x in app}
    r,d = {},{}

    def pretty(v,n=4,side=0):
        z=run.number(F(v),n,side)
        if z=='0':
            return z
        val,ex=z.split('e')
        e=int(ex)
        if -3<=e<=2 and not val.startswith('-'):
            a=val.replace('.','')
            if e<0:
                return '0.'+'0'*(-e-1)+a
            return a[:e+1]+('.'+a[e+1:] if len(a)>e+1 else '')
        return val+'e'+str(e)

    def tex(v):
        mantissa,exponent=v.split("e")
        return mantissa+r"\times 10^{"+str(int(exponent))+"}"

    def interval(x,n=4):
        if isinstance(x,str):
            return pretty(x,n)
        a,z=x
        if pretty(a,n)==pretty(z,n):
            return pretty(a,n)
        return '['+pretty(a,n,-1)+', '+pretty(z,n,1)+']'


    def mathnum(v,n=5,side=0):
        return '$'+tex(run.number(F(v),n,side))+'$'

    def parameters(x):
        par=x['parameters']
        def seq(vals):
            return ','.join(map(str,vals))
        def vals(keys):
            return seq(par[k] for k in keys.split())
        if x['scheme']==f:
            if 't' in par:
                return str(par['k'])+', '+str(par['t'])+' leaves'
            return vals('k a a_last' if 'a_last' in par else 'k a')
        if x['scheme']==p:
            return vals('t k m_max')
        if x['scheme']==b:
            return vals('K B t k m_max')
        if x['scheme']==c:
            sizes,budgets=zip(*par['blocks'])
            return vals('b t k c E')+f' ({seq(sizes)}) ({seq(budgets)})'
        return vals('K B O L layers')+',('+seq(par['c'])+'),'+vals('E Delta')

    def label(x):
        return names[x['scheme']]+' '+x['name']

    def margin(x):
        lo,hi=map(F,x['log2_ratio_interval'])
        a,z=map(F,x['reference_recomputed_interval'])
        return a-hi if x['Q']==1<<64 else lo-z

    assert run.DRAFT==(40,45) and run.MAIN==(9,20)
    assert run.SWEEP==tuple((i,j) for i in (1,5,9) for j in (2,20,200))
    large=[x for x in main.values() if x['Q']==1<<64]
    small=[x for x in main.values() if x['Q']==1<<24]
    assert all(x['name'].endswith('-24') for x in small)
    larger=min(large,key=margin)
    smaller=min(small,key=margin)
    assert min(map(margin,large+small))>0
    low=min(rows,key=lambda x:F(x['change_interval'][0]))
    bit=min(rows,key=lambda x:F(x['log2_ratio_interval'][0]))
    assert F(low['change_interval'][0])>F(low['remainder_bound'])
    r['POLICY']=(fr"The main policy shares $b={run.MAIN[0]}$ bits in groups of $c={run.MAIN[1]}$. "
        r"The sweep crosses $b\in\{1,5,9\}$ with $c\in\{2,20,200\}$. "
        fr"The [reference workload](../README.md#notation-and-the-reference-routing) has $N=2^{{{run.DRAFT[0]}}}$ and $h={run.DRAFT[1]}$, for a mean of $1/32$. "
        "At each paper's workload we take its quota and address length. [Section 1](DETAILS.md#1-inputs-and-interpretation) gives the sources and how we read the tables.")
    r['TOTAL']=(f"**CHECKED** All {len(rows):,} comparisons have strictly positive change. "
        f"The {len(main)} scheme and setting pairs include {len(app)} appendix profiles each evaluated with a forest and a pruned single tree. "
        f"The sibling folders already contain reference results for {len(ref)} pairs. We recomputed the reference for every pair.")
    r['COMPARE']=(fr"**CHECKED** For all {len(large)} rows with $N=2^{{64}}$, the main policy's log coverage ratio is smaller than the same policy's log coverage ratio at the reference workload. "
        fr"For all {len(small)} shared limited-use rows with $N=2^{{24}}$, it is larger. "
        f"The closest gaps are at least {mathnum(margin(larger),5,-1)} bits for {label(larger)} and {mathnum(margin(smaller),5,-1)} bits for {label(smaller)}, respectively. "
        "Both comparisons hold the disclosure curve fixed.")
    r['MINIMUM']=(fr"The smallest lower bound on $\delta$ occurs for {label(low)} at $b={low['b']},c={low['c']}$. "
        f"It is at least {mathnum(low['change_interval'][0],7,-1)}, after allowing for a truncation error of at most {mathnum(low['remainder_bound'],5,1)}. "
        f"The smallest lower bound in bits is {mathnum(bit['log2_ratio_interval'][0],6,-1)} for {label(bit)} at $b={bit['b']},c={bit['c']}$. "
        "These rankings concern lower bounds. The smallest actual changes could occur elsewhere.")
    x=main[f,'ff-4']
    assert (x['appendix_table'],x['Q'],x['h'],x['parameters'],main[p,'ff-4']['parameters']['m_max'])==(10,1024,9,dict(k=19,a=13),204)
    r['CITATION']=(r"**CITED** Abri and Katz, [2025/2069](https://eprint.iacr.org/2025/2069.pdf#page=31), Appendix B.2, Table 10, PDF p. 31, list “ff-4” in the $2^{10}$ block with “24 9 1 4 13 19 204” after the ID. "
        r"Appendix B, p. 30, says “Scheme IDs and associated parameters (except for $m_{\max}$) are from Fluhrer and Dang [11]”. "
        r"In §5.1, p. 22, the authors describe their study as “using PORS+FP as the few-time signature component in the SPHINCS+ framework”.")
    ii,gg=run.certificates.whole_prefix(x['Q'],x['h'],x['c'],x['parameters']['a'],x['parameters']['k'])
    for key,value in [('sigma_i',ii),('sigma_g',gg),('change',gg-ii)]:
        lower,upper=map(F,x[key+'_interval'])
        assert lower<=value<=upper
    loglo,loghi=run.bits(gg/ii-1,False),run.bits(gg/ii-1,True)
    assert pretty(loglo,6)==pretty(loghi,6)==interval(x['log2_ratio_interval'],6)
    assert gg>10**15*ii
    groups,rem=divmod(x['Q'],x['c'])
    r['EXTREME']=(fr"**CHECKED** The forest has {x['parameters']['k']} trees of height {x['parameters']['a']}. The prefix covers all {x['h']} address bits. "
        f"Each of the {groups} full groups contributes zero visits or {x['c']}, and the last group contributes zero or {rem}. "
        f"The mean stays at {x['mean_visits']}. Independent coverage is about {mathnum(ii,6)} and grouped coverage about {mathnum(gg,6)}. The log ratio is {pretty(loglo,6)} bits.")
    law=run.route(24,21,*run.MAIN)
    mass=run.pair_mass(1<<24,21,*run.MAIN)
    band=run.window([u for _,u in law.w],mass*run.S//10-law.wtail)
    tiny=[run.box((1-F(1,2)**j)/3) for j in range(len(law.i))]
    wl,wu=run.dot(run.differences(tiny),law.w)
    ln,un=run.dot(run.change(law),tiny)
    ctrl=run.certificates.sibling_control()
    neg=max(ctrl[0],F(wl-law.wtail,run.S),F(ln-law.itail,run.S))
    u=min(ctrl[1],F(wu+law.wtail,run.S),F(un+law.gtail,run.S))
    assert neg<=u<0 and pretty(neg,7)==pretty(u,7)
    r['NEG']=(fr"**CHECKED** This four-leaf control gives $\delta\approx {tex(run.number(neg,7))}$ at $N=2^{{24}}$, $h=21$ and the main policy. "
              "It is a constructed example outside the catalogue.")
    x,y=main[f,'256-24'],main[g,'256-24']
    r['LOCATION']=(fr"At that workload and policy, indices {bounds(band)} contain at least 90% of the weight. "
        f"For FORS 256-24 the largest contribution to the change is at index {x['peak_index']}. "
        f"The first four indices account for only {pretty(x['first_four'],5)} of the increase. "
        f"For BGS-CC 256-24 the peak is at {y['peak_index']} and the first four account for {pretty(y['first_four'],5)}. "
        "The curve determines how much each weight contributes.")
    x=main[c,'256-24']
    mix=[v for v in rows if 'moment_lower' in v]
    def unresolved(v,earlier=False):
        bound=v['pointwise_lower']
        return F(v.get('earlier_pointwise_lower',bound) if earlier else bound)<=0
    uncertain=sum(unresolved(v) for v in mix)
    earlier=sum(unresolved(v,True) for v in mix)
    settled=Counter((v['scheme'],v['name']) for v in mix if unresolved(v,True) and not unresolved(v))
    assert sum(settled.values())==earlier-uncertain
    assert all(scheme==b and n==len(run.SWEEP) for (scheme,_),n in settled.items())
    changed=', '.join(name for _,name in settled)
    changed=' and '.join(changed.rsplit(', ',1))
    tilt=[v for v in mix if v['moment_tilt']]
    assert all(F(v['moment_lower'])>0 for v in mix)
    r['HARD']=(fr"**CHECKED** Summing the signed visit probabilities against separate intervals at each count leaves {uncertain} signs unresolved, down from {earlier} with the earlier inputs. "
        fr"The mixture settles all of them. For BPORS-C+BFP 256-24 the last exact input is at $r={x['exact_through']}$. "
        fr"The two-visit test still gives positive second differences through index {x['pair_certificate']}. "
        f"Under the main policy, indices zero through three supply at most {pretty(x['first_four'][1],5,1)} of the change.")
    single={name:v['exact_through'] for (scheme,name),v in main.items() if scheme==p}
    bucket={name:v['exact_through'] for (scheme,name),v in main.items() if scheme==b}
    component=single['component']
    intro=bucket['intro']
    paired=[v for v in app if single[v['name']]==2]
    assert {name for name,n in single.items() if n>1}=={'component','128s2'}|{v['name'] for v in paired}
    assert component==single['128s2']==2 and set(single.values())=={1,2}
    assert main[p,'C-1']['parameters']==main[p,'L-1']['parameters']
    standard=[name for name in run.COMMON if not name.endswith('-24')]
    assert all(bucket[name]==bucket['128s'] for name in standard+['128-24'])
    assert bucket['192-24']==bucket['GS-comp']==1
    assert {name for name,n in bucket.items() if n>=4}=={'intro'}
    published=[bucket[name] for name in run.cat.bucket.parameters.PUBLISHED]
    r['REFRESH']=(fr"**CHECKED** [PORS+FP](../curves/pors-fp/) has exact counts through $r={component}$ for the component, 128s2 and {len(paired)} appendix profiles. "
        fr"The next count is $C({component+1})$ there and $C(2)$ for the other {sum(n==1 for n in single.values())} single-tree rows. "
        fr"For [BPORS+FP](../curves/bpors-fp/) the next count is $C({intro+1})$ for intro, $C({bucket['128s']+1})$ for the {len(standard)} standard settings and 128-24, "
        f"$C({bucket['256-24']+1})$ for 256-24 and $C({bucket['192-24']+1})$ for 192-24 and GS-comp.\n\n"
        r"An exact two-visit probability fixes the mass of two suppliers. Later counts constrain the contributions from larger sets of suppliers. "
        r"These constraints can narrow the intervals for $\sigma_i$, $\delta$ and the log ratio at both workloads, even when a displayed endpoint stays the same.")

    d['MOMENTS']=(f"**CHECKED** The whole-support test proves strict positivity in all {len(mix):,} comparisons using supplier masses, including the {uncertain} whose signed pointwise sum cannot settle the sign. "
        f"The second bound is used in {len(tilt)} cases with the supplier bounds computed here. "
        "This separate test uses the same disclosure counts but no truncated visit series.\n\n"
        fr"For the earlier pointwise calculation, keep the [assignment interval](../curves/pors-fp/DETAILS.md#4-an-assignment-enclosure) for the PORS+FP component at $r=2$ "
        fr"and the BPORS+FP counts through $r=4$ for intro and $r=2$ for 128s. Use only $C(0)$ and $C(1)$ as inputs for the other rows of these two schemes. "
        fr"Leave the chain inputs unchanged. This gives {earlier} unresolved signs. With the additional inputs the pointwise sum settles {earlier-uncertain} more signs. "
        fr"These cover all {len(run.SWEEP)} policies for BPORS+FP at {changed}.")
    st=[main[c,n]['exact_through'] for n in run.COMMON if not n.endswith('-24')]
    assert len(set(st[:-1]))==1
    d['SAVED']=(fr"**CHECKED** The [single-tree record](../curves/pors-fp/selfcheck.out) supplies {len(run.cat.pair_totals())} distinct exact two-visit fractions for {len(paired)+2} rows. "
        fr"C-1 and L-1 share a parameter tuple. For each row the fraction times $TA^2$ equals the [saved number of successful triples](../curves/pors-fp/pairs.out). "
        fr"For the component, $C(2)\approx {tex(main[p,'component']['C'][2])}$." "\n\n"
        fr"The [bucket record](../curves/bpors-fp/selfcheck.out) agrees with the [joint fractions](../curves/bpors-fp/summary.json) at all {len(published)} published settings. "
        fr"Exact values reach two visits in {sum(n>=2 for n in published)} settings and three in {sum(n>=3 for n in published)}. Only intro has a [fourth count](../curves/bpors-fp/four.out). "
        f"At 192-24 the exact two-visit probability drops the target test. We use the rational enclosure for $C(2)$, which rounds outward to {interval(main[b,'192-24']['C'][2],7)}.\n\n"
        fr"The [standard block counts](../curves/chains-bfp/blocks.jsonl) give exact chain inputs through {st[0]} visits, or {st[-1]} for 256f. "
        fr"The [limited-use fractions](../curves/chains-bfp/partial.json) go through {main[c,'256-24']['exact_through']}. "
        "The resulting bounds are conditional on the saved inputs. The long sibling calculations are not repeated.")
    endpoints=[main[c,label]['pair_certificate'] for label in run.COMMON if label.endswith('-24')]
    d['CERT']=(f"**CHECKED** For BPORS-C+BFP 128-24, 192-24 and 256-24 the strict inequality holds through "
        f"indices {endpoints[0]}, {endpoints[1]} and {endpoints[2]} respectively. These are sufficient cutoffs. "
        fr"For every one of the {len(endpoints)*len(run.SWEEP)} policies and settings here, the whole retained weight prefix fits, "
        r"and $w_0\Delta^2 C(0)>\epsilon_w$ even at the lower endpoints. The first term alone exceeds the largest possible omitted contribution. "
        "The other retained terms are positive wherever their weights are positive.")
    d['TIMING']=f"**CHECKED** All {len(app)} predicted increases lie within 0.05 percentage points of the corresponding printed values."
    nlaw=len({(x['Q'],x['h'],x['b'],x['c']) for x in rows})
    d['ROUTING']=(fr"**CHECKED** For the {nlaw} distinct workload and policy combinations the scale is $2^{{{run.BITS}}}$. "
        fr"Each tail is at most $10^{{-{run.TAIL}}}$, with {min(x['terms'] for x in rows)} to {max(x['terms'] for x in rows)} retained probabilities. "
        f"The {checks} small routing configurations enumerate all addresses, including the whole-prefix case and unequal last groups. "
        r"Both visit laws and the weights agree with [routing.py](../routing.py) to absolute error below $10^{-170}$ on all 60, 60 and 58 reference coefficients, respectively.")
    d['EXTEND']=(fr"**CHECKED** With zero depths this recovers the saved BPORS+FP pair fractions for intro and 128s. "
        fr"For 128s it gives $C(2)\approx {tex(main[b,'128s']['C'][2])}$. "
        fr"With the specified depths it gives $C(2)\approx {tex(main[c,'GS-comp']['C'][2])}$ for BPORS-C+BFP GS-comp. "
        "The counts enter before any routing arithmetic.")
    # Range if the only constraints after visit two are the last known
    # value and the capped paper ceiling. No surrogate curvature is used.
    anchor=next(s for s in run.cat.settings() if s.key==(c,'256-24'))
    law=run.route(anchor.e,anchor.h,*run.MAIN)
    ceiling=run.cat.chains.comparisons.bound_curve(anchor.obj.child,len(law.i)-1)
    start=run.cat.prefix(anchor)
    loose=[run.box(y) for y in start]+[
        run.box((start[-1],v**anchor.obj.K)) for v in ceiling[len(start):]]
    loose_low,high=run.dot(run.change(law),loose)
    assert loose_low<0<high
    a,z=run.span((loose_low-law.itail,high+law.gtail),5)
    d['LOOSE']=(r"**CHECKED** For BPORS-C+BFP 256-24 under the main policy, let each unknown $C(r)$ after visit two vary between $C(2)$ and its paper ceiling. "
        f"The direct signed sum on these boxes gives [{a}, {z}]. It cannot settle the sign. "
        "One cannot infer a curvature ordering from a pointwise ceiling either. "
        r"The triples $(0,1/4,1)$ and $(0,3/4,1)$ are ordered, but their second differences are $1/2$ and $-1/2$.")

    families,passed,minimum,sample=tests
    d['TESTS']=(fr"**CHECKED** The mask test gives $C(2)={sample[0]}$ for three of eight leaves with a required sibling pair, "+str(sample[1])+
        " for two coordinates with two buckets apiece, each opening two of four leaves, with at least one sibling pair globally, and "+str(sample[2])+
        " for the first example with two buckets and one unit of depth on one of the three chains. "
        "The two calculations agree through counts 10, 9 and 9 respectively.\n\n"
        f"Across all {families:,} nonempty acceptance families of pairs on four leaves and triples on five leaves, the two-visit test certifies {passed} positive differences at indices zero through six. "
        f"The smallest second difference among those certified is {minimum}. No sign failed. "
        f"All {len(data):,} catalogue calculations including both diagnostics have positive changes. "
        "Small tests also enumerate address laws, assignments, virtual copies, guarded graphs, ratio vertices, floor crossings and contiguous windows.")
    header=['Scheme','Setting','$e,h$','Inputs','Mean',r'$\sigma_i$',r'$\delta$','Bits','Reference bits','Window / peak']
    body=[]
    order=['component','intro','GS-comp']+list(run.COMMON)+list(run.cat.MORE)+[x['name'] for x in app]
    for scheme in schemes:
        for key in order:
            if (scheme,key) not in main:
                continue
            x=main[scheme,key]
            body.append(row(names[scheme],key,f"{x['Q'].bit_length()-1},{x['h']}",parameters(x),x['mean_visits'],
                    *(interval(x[k]) for k in ('sigma_i_interval','change_interval','log2_ratio_interval','reference_recomputed_interval')),window(x)))
    assert len(body)==len(main)
    record=[
        f"{len(main)} scheme and setting pairs, {len(run.SWEEP)} policies, {len(rows)} positive event changes, {len(data)} positive including diagnostics.",
        f"{len(app)} appendix profiles, all signing increases within 0.05 percentage points. {len(ref)} matched event references.",
        f"{nlaw} routing laws, scale 2^{run.BITS}, tails <= 1e-{run.TAIL}, lengths {min(x['terms'] for x in rows)} to {max(x['terms'] for x in rows)}.",
        f"{checks} small routing laws. Reference agreement < 1e-170. Scheme and arithmetic tests passed.",
        f"{families} acceptance families, {passed} strict certificates, minimum {minimum}. Mask C(2) "+' '.join(map(str,sample))+'.',
        f"{len(mix)} whole-support signs, {len(tilt)} using the second bound, {uncertain} unresolved by the signed pointwise sum ({earlier} with earlier inputs).",
        f"Smallest change lower endpoint {label(low)} b={low['b']} c={low['c']} {low['change_interval'][0]}, tail <= {low['remainder_bound']}.",
        f"Smallest bit lower endpoint {label(bit)} b={bit['b']} c={bit['c']} {bit['log2_ratio_interval'][0]}.",
        f"{len(large)} smaller increases at 2^64, gap >= {pretty(margin(larger),6,-1)} bits. {len(small)} larger at 2^24, gap >= {pretty(margin(smaller),6,-1)} bits.",
        f"FORS ff-4 direct sigma_i {pretty(ii,9)}, sigma_g {pretty(gg,9)}, bits {pretty(loglo,6)}.",
        f"Chain strict curvature through {', '.join(map(str,endpoints))}. Loose 256-24 change [{a}, {z}].",
        f"Four-leaf sibling change {pretty(neg,7)}.",
        f"PORS+FP exact through {component} for component, 128s2 and {len(paired)} appendix rows.",
        "BPORS+FP exact counts extend through "+', '.join(f"{n} for {name}" for name,n in bucket.items())+'.'
    ]
    return {'README.md':r,'DETAILS.md':d,'TABLE.md':{'ALL':table(header,body)}},'\n'.join('CHECKED '+x for x in record)+'\n'

def numbered(text):
    return [line for line in text.splitlines() if re.search(r'[0-9]',line)]


def page_errors(folder,blocks):
    errors=[]
    for name,parts in blocks.items():
        actual=page_text((folder/name).read_text(encoding='utf8'))
        expected=Counter(GIVENS[name]+numbered('\n'.join(parts.values())))
        seen=Counter(numbered(actual))
        for line in (expected-seen).elements():
            errors.append(f"{name} missing: {line}")
        for line in (seen-expected).elements():
            errors.append(f"{name} unexpected: {line}")
        for label,block in parts.items():
            if block not in actual:
                errors.append(f"{name} differs at {label}")
    return errors

