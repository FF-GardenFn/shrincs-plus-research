"""From the workspace root: python3 -B work/second_kill.py [--write]

Default: recompute and byte-compare the JSON certificate. --write regenerates
it. All decisions use integers/Fraction. Decimal endpoints are directed.
"""
from fractions import Fraction as F
from pathlib import Path
from functools import reduce
from itertools import product
from operator import xor
import json, re, sys
from clean_mean import local_load,pmf_down,defective_masks
from short_pair import pair
from short_hybrid import hybrid
from short_occ import (U, CUT, SPLIT, SURV, POSITIONS as D, LOAD, occ, cap_direct, pmfs,
                       pow_up, ceildiv, regular, terminal)
from kill_test import wots_ranks, offsets, words
from coverage_upper import dyadic_up, upper, COLS, mul, dual_weights

ROOT=Path(__file__).resolve().parents[1]; LIVE=ROOT/'leader-2825/submission/ShrincsGolfCandidate/M167_2832'
DEST=ROOT/'work/short-forest-2.json'; RADII=(170,176,180,192,200,224,256)
# The last sparse conditional corrections are optional improvements. Beyond
# these indices the upper reverts to the full pointwise envelope; the lower
# takes zero. The binomial tail beyond 64 is always included in the uppers.
HYB_CUT=32; LOWER_CUT=26

def up(x): return ceildiv(x.numerator*U,x.denominator)
def down(x): return x.numerator*U//x.denominator
def d2(k): return F(1,2**k)
def fmt(x,k=9,hi=False):
    t=x*10**k; a=ceildiv(t.numerator,t.denominator) if hi else t.numerator//t.denominator
    n,r=divmod(abs(a),10**k); return ('-' if a<0 else '')+f'{n}.{r:0{k}d}'

def controls():
    dual_weights(); ds=list(offsets()); enc=[sum(x<<(2*j) for j,x in enumerate(w)) for w in ds]
    supports=[sum(bool(reduce(xor,(mul(x,y) for x,y in zip(row,col))))<<j for j,col in enumerate(COLS))
              for row in product(range(4),repeat=4)]
    bad={}
    for active in range(512):
        mask=sum(3<<(2*j) for j in range(9) if active>>j&1)
        factor=sum((w&active)==w for w in supports)
        assert len({v&mask for v in enc})*factor==4**active.bit_count()
        bad[active]=factor>1
    assert defective_masks()==[s for s in range(1024) if bad[(s&(s>>1))&511]]
    locfile=(LIVE/'PairDPLocalData.lean').read_text(); checks=0
    for kind,ch in [('F','0'),('M','M')]:
        for two in [0,1]:
            arr=re.search(r'def loc'+str(two+1)+'Arr'+ch+r' : Array Nat := #\[([^\]]+)\]',locfile)[1]
            vals=list(map(int,re.findall(r'\d+',arr))); assert len(vals)==504
            local=regular(kind,two)
            for v in range(7):
                for o in range(7-v):
                    for u in range(18):
                        assert vals[(v*(15-v)//2+o)*18+u]==local[v,o,u]; checks+=1
    ref_file=(LIVE/'PairDPSummary.lean').read_text()
    ref=dict((int(x),int(y)) for x,y in re.findall(r'^  \| (\d+) +=> (\d+)$',ref_file,re.M))
    assert all(pair(q,True)==ref[q] for q in range(1,18))
    # Independent direct enumeration, including different/sibling target leaves,
    # on a small constant-sum two-guard terminal. It exercises shared maxima.
    toy=((1,1,2,2),3,2); atoms=list(product(range(4),words(toy[0],toy[1])))
    masks=lambda t,u: ((int(t[0]//2!=u[0]//2 or t[1][0]<=u[1][0])) |
                      (int(u[0]==(t[0]^1) or (t[0]==u[0] and t[1][1]<=u[1][1]))<<1) |
                      sum(int(t[0]==u[0] and t[1][j]<=u[1][j])<<j for j in (2,3)))
    local=[[masks(t,u) for t in atoms] for u in atoms]; tone,ttwo=terminal(toy,3)
    counts=[sum((x|y)==15 for x,y in zip(a,b)) for a in local for b in local]
    assert tone[2]==up(F(sum(counts),len(atoms)**3))
    assert ttwo[2]==up(F(sum(t*t for t in counts),len(atoms)**4))
    return dict(live_regular_local_cells=checks,live_reference_pair_rows=17,gf4_subset_fibers=512,
                deficient_masks=48,small_terminal_two_opening_histories=len(counts),named_donor_marginal_loads=[2,4,6])

def rates():
    M=136<<120; seed=d2(128); a=F(1,M)+d2(184); C=F(1,136<<121)+d2(185)
    c=F(1,M)+d2(179); K=123361; w=K*d2(144); R=32768
    ranks=[wots_ranks(*row) for row in zip((43,43,53,43),(22,22,21,22),(413,414,466,414))]
    T=[M//n for n in ranks]; wots=[]
    for n,t,b in zip(ranks,T,(23,23,30,92)):
        assert K*t*n<2**144-1 and t*n<=M
        p=n*w; lo=0; hi=3342171
        while hi-lo>1:
            k=(lo+hi)//2
            if pow_up(1-p,k)<d2(b): hi=k
            else: lo=k
        bound=pow_up(1-p,hi); assert bound<d2(b) and hi<=3342171<1<<24
        wots.append(dict(N=n,T=t,hit=p,miss=1-p,cap=hi,tail_upper=bound,tail_exponent=b))
    costs={}
    for r in RADII:
        m1=F(1,r<<121)+d2(185)
        site={'0 ordinary chain / BGS one-hidden-input chain or guard combine':2*C,
              '0 first seed to step (BGS and HT)':seed+m1,'0 step 1 to ordinary chain':m1+C,
              '0 opened single-parent output ordinary chain':C,'0 opened first-step output':m1,
              '0 ordinary Merkle pair / multi-input HT leaf':a+a*a,
              '0 BGS binary tree to chain, both hidden':C+a*a,
              '0 opened Merkle / public top join':a,'0 selected public PK output':seed,
              '0 unopened pad join':a+R*a*a,'0 unopened searched full root':a+256*a*a,
              '1 PRF key or 2 message PRF key (including conservative malformed checks)':seed,
              '4 unsigned ordinary':w+a*a,'4 unsigned searched':w+256*a*a,
              '4 signed fresh check':w,'cache replay / no matching frame':F(0)}
        assert max(site.values())==a+R*a*a<c and 2*C==a
        h,bias=divmod(2**64,r)
        def outside(b): return F((r-b)*h+max(0,bias-b),2**64)
        costs[r]=dict(m1=m1,exact_max_first_step_atom=ceildiv(2**64,r)*d2(185),
                      first_step_hash_reject=0,uniform_129bit_range_reject=1-F(r,256),
                      first_step_exceeds_ordinary_range=outside(136),first_step_exceeds_seed_range=outside(128),sites=site)
    padp=lambda d,m: (1-(d-1)*(R+1)*a)*F((1<<120)//m,1<<120)
    pad=((992*512*416+512*416)*pow_up(1-padp(4,256),R-1,bits=512)+pow_up(1-padp(2,161),R-1,bits=512))
    assert pad<d2(157)
    assert [t['cap'] for t in wots]==[725385,715738,792045,2862950]
    return c, dict(M=M,R=R,K=K,a=a,mC=C,mS=seed,mW=w,c=c,Ra2=R*a*a,pair256a2=256*a*a,
                   pad_union_upper=pad,tag3='accepted digest: A times V; separate max with c',layers=wots,rows=costs)

def pack(x):
    if isinstance(x,F): return str(x)
    if isinstance(x,dict): return {k:pack(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)): return [pack(v) for v in x]
    return x

def combine(rows,mlo,mhi):
    pm,tail=pmfs(mlo,mhi); pm=[F(up(p),U) for p in pm]; tail=F(up(tail),U)
    avg=hi=ep=tail; lo=ep_lo=F(0)
    for row in rows:
        q=row['q']; d,b=F(row['direct_up'],U),F(row['bu_cov_up'],U); p=pm[q]
        cd=d*cap_direct(q); avg+=p*min(1,d+b); hi+=p*min(1,b+(d if q>SPLIT else 0))
        if q<=SPLIT:
            pair_bound=F(row['pair_up'],U); lo+=p*d; ep_lo+=p*pair_bound; cd=min(cd,pair_bound)
        ep+=p*min(1,cd+b*F(min(1024,q),1024))
    L=F(up(F(mlo,mlo-1)**33*lo**2+ep_lo/mlo),U)
    return dict(mean=F(up(avg),U),low_mean=F(up(lo),U),mu=F(up(hi),U),L=L,
                m2=F(up(avg*avg+ep/mlo),U),diag_low=ep_lo,diag_full=ep,
                pmf_up_num=[int(v*U) for v in pm],tail_up=tail)

def closing(B,m2,fs):
    rows=[]
    for theta,end,paid in [(d2(46),65440,2*d2(95)),(d2(78),2**95,d2(95)+2**127*d2(190))]:
        f=sum(fs.values()); coef=B+theta*paid+(m2/theta+f)/end
        rows.append(dict(theta=theta,Qden=end,B_normalized=2**127*B,theta_term=theta*paid,
                         m2_over_theta=m2/theta,m2_term=(m2/theta)/end,F_term=f/end,C=coef,
                         normalized_margin=1-2**127*coef))
    return rows

def run():
    tests=controls(); c,sites=rates(); W=D*16**9*4*402*212**9*5279
    A=F(W*(2**256//(128500*W)),2**256); scale=A*2**127
    rows=[]; lino=hino=F(0)
    for q in range(1,CUT+1):
        raw,bu=occ(q); rr=dict(q=q,quotient_direct_up=raw,bu_cov_up=bu)
        if q<=HYB_CUT:
            terms=hybrid(q); rr['hybrid_terms_up']=[up(x) for x in terms]
            raw=min(raw,up(sum(terms)))
        rr['direct_up']=raw
        if q<=SPLIT: rr['pair_up']=pair(q)
        if q<=LOWER_CUT:
            ii,jj,good=local_load(q,check_marginal=q in (2,4,6)); miss=pmf_down(q)
            rr.update(iid_direct_down=down(ii),one_named_bad_joint_up=up(jj),healthy_down=down(good),
                      pmf_D_down=down(miss))
            # Use a directly replayable 2^-256 (rational) endpoint.
            val=F(rr['healthy_down']*rr['pmf_D_down'],U*U)
            if q<=SPLIT: lino+=val
            else: hino+=val
        rows.append(rr)
    # One direct donor forces the full route and every constant-sum word.
    body=W//D
    assert F(1,body)<=F(rows[0]['direct_up'],U)<F(1001,1000*body)
    assert F(1,body**2)<=F(rows[0]['pair_up'],U)
    ref=combine(rows,D,D); full=combine(rows,SURV,D); ylo=lino*scale; yhi=hino*scale
    assert ylo>4 and yhi>F(1,4) and ref['mean']>=lino+hino
    assert full['L']>=lino**2 and full['mu']>=hino and full['m2']>=(hino+lino)**2
    B=c+A*A*full['L']/(4*c)+A*full['mu']
    fs=dict(early_tail=d2(367),cascade_exp=d2(367),bad_keys=3*d2(160),cap_plain=d2(145),
            half_cascade=d2(136),key_pad=d2(157))
    # Any admissible witnesses: Jensen + AM-GM. The second floor allows any
    # c <= 2^-127 as required to have a chance at closing. Since ylo > 2,
    # x + ylo^2/(4x) decreases for 0<x<=1. At the specified c use it directly.
    x=2**127*c; floors={'any_positive_c':ylo+yhi,'any_feasible_c':1+ylo*ylo/4+yhi,
                         'specified_c':x+ylo*ylo/(4*x)+yhi}
    limits={k:closing(v*d2(127),(lino+hino)**2,fs) for k,v in floors.items()}
    result=closing(B,full['m2'],fs)
    old={p:[dyadic_up(t) for t in upper(p)] for p in (D,SURV)}
    cert=dict(controls=tests,U=U,load=LOAD,D=D,M_PR=SURV,W=W,A=A,lower_cut=LOWER_CUT,hybrid_cut=HYB_CUT,
              local_terminal_up=terminal(),rows=rows,full_survival=ref,uniform_survival=full,
              old=dict(at_D=old[D],at_M_PR=old[SURV],normalized_D=scale*old[D][0],
                       normalized_M_PR=scale*old[SURV][0],normalized_2neg51=scale*d2(51)),
              low_lower_D=lino,high_lower_D=hino,raw_scaled_lower=ylo+yhi,raw_scaled_upper_D=scale*ref['mean'],
              raw_scaled_upper_uniform=scale*full['mean'],B=B,B_scaled=B*2**127,site_ledger=sites,
              F_components=fs,F_total=sum(fs.values()),closing_all_seven=result,
              B_scaled_floors=floors,closing_margin_upper_bounds=limits)
    print('raw 2^127 A E[V] at D:',fmt(ylo+yhi),'< mean <',fmt(scale*ref['mean'],hi=True))
    print('normalized lower split:',fmt(ylo),fmt(yhi)); print('uniform upper 2^127 A E[V]:',fmt(scale*full['mean'],hi=True))
    print('uniform upper numerators / 2^256 (L, mu, m2):',*(int(full[k]*U) for k in ('L','mu','m2')))
    print('2^127 B (upper witnesses):',fmt(B*2**127,hi=True));print('witness margins, rounded DOWN:',*(fmt(z['normalized_margin']) for z in result))
    print('best feasible margins at most:',*(fmt(z['normalized_margin'],hi=True) for z in limits['any_feasible_c']))
    print('KILL: 7/7 first-step radices; no passing size')
    return json.dumps(pack(cert),indent=2)+'\n'

if __name__=='__main__':
    blob=run()
    if sys.argv[1:]==['--write']: DEST.write_text(blob)
    elif not sys.argv[1:]: assert DEST.read_text()==blob,'certificate mismatch'
    else: raise SystemExit('usage: python3 -B work/second_kill.py [--write]')
    print(f'{DEST.name}: {len(blob.encode())} bytes')
