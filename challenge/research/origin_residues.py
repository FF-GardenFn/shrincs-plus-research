"""Necessary capacity/completeness bound for variable carries, residue probes and direct salts."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
from residue365 import ROOT, NUM

M=67<<121
BASE=(141<<121)**12*(67<<122)**128*M**35
T0=15441834
KMSG=1<<25
OTHER=F(13,16)*F(22483*5352**4,1<<64)**2
# ln(2)=2 atanh(1/3); bound the positive tail by a geometric series.
LNLO=2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(16))
LNHI=LNLO+F(2*9,8*33*3**33)

def counts(n,w,s):
    z=[1]+[0]*s;o=[0]*(s+1)
    for _ in range(n):
        zz=[];oo=[];a=b=0
        for j in range(s+1):
            a+=z[j]-(z[j-w] if j>=w else 0)
            b+=o[j]-(o[j-w] if j>=w else 0)
            k=j-(w-2)
            zz.append(a-(z[k] if k>=0 else 0))
            oo.append(b+(z[k]-o[k] if k>=0 else 0))
        z,o=zz,oo
    return [a+b for a,b in zip(z,o)]

def pow_interval(x,k):
    unit=1<<768
    lo=x.numerator*unit//x.denominator;hi=-(-x.numerator*unit//x.denominator)
    l=h=unit
    while k:
        if k&1:l,h=l*lo//unit,-(-h*hi//unit)
        lo,hi=lo*lo//unit,-(-hi*hi//unit)
        k//=2
    return F(l,unit),F(h,unit)

def guard(b,Q):
    # p_detached ranges from zero to one; it is not the raw fixed-target rate.
    qlo,qhi=F(1,1<<b),F(2,1<<b)
    eff=min(F(1,1<<93),F(1<<34,Q))
    return dict(load_at_p_one=int(Q*qlo),load_at_p_zero=int(Q*qhi),
        inherited_rate_and_load="every p" if qhi<=eff else "no p" if qlo>eff else "p=1 only" if qlo==eff else "some p")

def evaluate():
    candidates=[]
    for (n,w,s),known in zip(((20,65,524),(22,43,402)),NUM):
        v=counts(n,w,s+3);assert v[s]==known
        candidates.extend(v[s-3:s+4])
    pmax=F(489*max(candidates),1<<136)
    out={}
    for size in (2888,2889):
        blocks=size*4121//5024;extra=blocks-2-(2356-12)
        kmax=1+extra
        assert 0<kmax*pmax<1
        # For any C labels, one class hits a given label with probability r.
        # Cr<=1 and r<=kp by disjointness and a union bound. If R classes meet
        # (1-r)^R<=2^-30, then R/C >= 30 ln2 (1-r)/(Cr) >= 30 ln2 (1-kp).
        L=30*LNLO*(1-kmax*pmax)
        assert L>20
        # Each WOTS quotient has >= M/C states, so R*ceil(M/C)>=M*L.
        # The 44-bit message quotient has >= M/G states with 13*T*G<=2^44.
        # Thus N*T <= below, even allowing real rather than integral factors.
        nt=F((1<<(8*size+44)),BASE*13*M**5)/L**4
        # Even if every other verifier operation were free, each probed 64-byte frame
        # still costs one compression. Give the entire available budget to EVERY layer.
        free_L=30*LNLO*(1-(blocks-2)*pmax)
        assert free_L>0
        free_nt=F((1<<(8*size+44)),BASE*13*M**5)/free_L**4
        free_rows={}
        rows={}
        for b in range(90,95):
            ub=nt//(1<<b)
            T=min(T0,ub)
            rate=F(T,1<<40)*OTHER
            lo=KMSG*rate/LNHI;hi=KMSG*rate/((1-rate)*LNLO)
            fl,fh=pow_interval(1-rate,KMSG)
            single=fl>F(1,1<<128)
            multi=fl>F(1,1<<383)
            assert single==(hi<128) and multi==(hi<383)
            rows[b]=dict(upper_gate_width=ub,capped_at_original_width=T,
                raw_nohit_exponent_lower_millibits=(1000*lo)//1,
                raw_nohit_exponent_upper_millibits=-(-1000*hi//1),
                single_message_obstruction_even_at_optimistic_width=single,
                independent_all_message_obstruction_even_at_optimistic_width=multi,
                detached={str(j):guard(b,1<<j) for j in (126,127)})
            free_t=min(T0,free_nt//(1<<b))
            free_p=F(free_t,1<<40)*OTHER
            free_lo,free_hi=pow_interval(1-free_p,KMSG)
            free_rows[b]=dict(optimistic_T=free_t,
                raw_nohit_exponent_upper_millibits=-(-1000*KMSG*free_p//((1-free_p)*LNLO)),
                single_message_obstruction=free_lo>F(1,1<<128),
                conditional_all_message_obstruction=free_lo>F(1,1<<383))
        out[size]=dict(all_other_work_free=dict(probes_at_each_layer=blocks-2,rows=free_rows),block_ceiling=blocks,spare_reserved=2,max_wots_probes_granted_to_each_layer=kmax,
            lower_bound_R_over_C=str(L),original_gate_max_origin_upper_bound=nt//T0,rows=rows)
    assert all(out[2888]["rows"][b]["single_message_obstruction_even_at_optimistic_width"] for b in (93,94))
    assert all(out[2888]["rows"][b]["independent_all_message_obstruction_even_at_optimistic_width"] for b in (91,92))
    free=out[2888]["all_other_work_free"]["rows"]
    assert all(free[b]["single_message_obstruction"] for b in (93,94))
    assert all(free[b]["conditional_all_message_obstruction"] for b in (91,92))
    assert all(out[2889]["rows"][b]["capped_at_original_width"]==T0 for b in range(90,95))
    return dict(command="python3 -B research/origin_residues.py",image_revision="334eef7a430eefcc8ee875b48a5c6cdd01e98e90",
        counter_rule_source="2086b08ca3cb2d3589ec8f5494af1837624908cf",detached_game_source="1dd11c4f7cc45772b12d2c726e4c3ba47309a5c0",
        source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        dependencies_sha256={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in ("research/residue365.py","enum15/full/reference.py","sources/PROMOTION-2889-365.json","sources/PROMOTION-2890-356.json","research/residue-kernel.json")},
        lifetime=1<<40,message_trials=KMSG,
        uniform_origin_bits=list(range(90,95)),target_per_vector_multiplicity=489,maximum_fixed_target_wots_rate=str(pmax),
        result=out,scope="Direct salt and one message probe in verification; original 44-bit position/gate regrouping, gate width at most T0, all declared field products, WOTS sums within three of each original, arbitrary equal carry labels and first-public-hit residue counts. Two spare verifier compressions. Per-layer class miss <=2^-30; all independent-message assertions require independent message tapes conditional on the target table. Optimistic upper bounds, not existence, security or performance.",official_score=None)

if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("--record",action="store_true");a=parser.parse_args()
    r=evaluate();p=Path(__file__).with_suffix(".json");s=json.dumps(r,indent=2)+"\n"
    if a.record:p.write_text(s)
    else:assert json.loads(p.read_bytes())==json.loads(s)
    for b,x in r["result"][2888]["rows"].items():
        print(b,x["upper_gate_width"],x["raw_nohit_exponent_upper_millibits"]/1000,x["detached"]["127"]["inherited_rate_and_load"])
