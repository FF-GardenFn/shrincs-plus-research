"""Exact parameter, failure-tail, signer moment, security allowance and verifier calculations."""
import argparse,json,math
from fractions import Fraction as F
from pathlib import Path
from codec import CAP,RAD,V,LEGACY_H,SIZE,HERE
from frontier import interval,P
def falling_polynomial():
    # Product identity (x)_j (x)_k = sum binom(j,t)binom(k,t)t! (x)_(j+k-t).
    p={0:1}
    for _ in range(5):
        out={}
        for j,c in p.items():
            for k,b in [(1,393216),(2,1071399),(3,20519)]:
                for t in range(min(k,j)+1):
                    u=j+k-t;out[u]=out.get(u,0)+b*c*math.comb(j,t)*math.comb(k,t)*math.factorial(t)
        p=out
    return [p.get(i,0) for i in range(16)]
def run():
    n=sum((-1)**j*math.comb(20,j)*math.comb(V-72*j+19,19)for j in range(V//72+1))
    # Independent sliding-window DP gives the cardinality, and the evaluator is also public.
    a=[1]
    for _ in range(20):
        tot=0;b=[]
        for j in range(V+1):
            tot+=(a[j]if j<len(a)else 0)-(a[j-72]if 0<=j-72<len(a)else 0);b.append(tot)
        a=b
    assert a[V]==n
    f,h=F(82076**5,2**99),F(n,2**128);z=F(1_000_003,1_000_000);mg=lambda p:z*p/(1-z*(1-p))
    ps=[f,h];caps=[RAD[0]*65536,LEGACY_H];families=[2**256,sum(2**j for j in [42,33,24,16,8])]
    tails=[interval(p.denominator-p.numerator,p.denominator,c)[1] for p,c in zip(ps,caps)]
    upper=sum(x*y for x,y in zip(tails,families));expt=P-(upper-1).bit_length();assert expt>=128
    assert z*(1-f)<1 and z*(1-h)<1
    fac=mg(f)*mg(h)**5;assert 5*16*2987257<=64*3744996 and fac**5<=2**16
    coef=falling_polynomial();poly=sum(b*F(1,4)**j for j,b in enumerate(coef))
    alpha=poly*2**30/(3*2**26)**5
    assert alpha<=F(4,5)
    base=2830-5*(504-V);full=base+42
    assert base==2785 and full==2827 and full*5024<=4121*SIZE
    assert 19*base*6 <= 367871 and 19*(base+42)*6<=367871
    assert (CAP-1).bit_length()==46 and 4+46+13*6==128 and (27476+46+13*6)==8*SIZE
    return {'official_checker':False,'V':V,'node_and_nonce_bits':27476,'high_radices':RAD,'capacity':CAP,'packing_bits':124,'omitted_counter_bits':18,'S':SIZE,'HT_accepted_128bit_words':n,'check_inclusion_exclusion_equals_dp':True,'FTS_trials_covered':caps[0],'HT_trials_covered':caps[1],'dyadic_precision':P,'tail_upper_numerators':list(map(str,tails)),'all_message_family_counts':list(map(str,families)),'union_exponent':expt,'oracle_completeness_caveat':'Condition on all lower tag data as in #117: fixed nonces, fixed roots and distinct frames. Changing the fixed WOTS sum changes the success count, not the number of addressed sites. Full source proof still required.','keygen_blocks':367871,'sign_fixed_blocks':2987257,'mgf_trial_factors':[str(mg(x))for x in ps],'mgf_product_fifth_le_2pow16':True,'fixed_fifth_exponent_le':64,'official_mgf_exponent':16,'verification_base_blocks':base,'max_extra_blocks':42,'max_blocks':full,'allowed_blocks':SIZE*4121//5024,'coverage_falling_coefficients':coef,'coverage_fraction_of_2neg129':str(alpha),'coverage_le_four_fifths':True,'security_prepass_extra_calls_at_most':base,'minimum_Q_payback':19*base,'keygen_lower_bound_calls_via_at_most_6_blocks':(367871+5)//6,'security_caveat':'Conditional on instantiating the V495 legacy blind-game proof with sharp occupancy ≤(4/5)·2^-129 and keygen count. A successful compact forgery lifts with at most 2785 repeated full-verifier calls; weaker (Q+2785) bound alone is insufficient. Since 19*2785≤Q on any winning execution, (Q+2785)*(3+4/5)≤4Q. This is not a certificate.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();v=run()
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({k:v[k] for k in ('S','HT_accepted_128bit_words','union_exponent','max_blocks','allowed_blocks','coverage_fraction_of_2neg129')}))
