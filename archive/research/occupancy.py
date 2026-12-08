"""Independent rational checks of the comparator's concentration bounds at our (45,16,8).

All arithmetic uses integer/Fraction. Only the two finite toy populations are enumerated.
No samples are used to estimate tiny probabilities.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb
import json

B=2**45; L=2**40; FIELDS=2**173
CAP=(0,L,28257035616,292122104,2249267,13973,185,21,9,5,4,3,2,2,1,1,1,1,1,1,1,1,1)
def weight(j):return j**8-(j-1)**8
def mu(j):return F(B,32**j*factorial(j))

def toy(b,f,k,n):
    fields=list(product(range(b),*([range(f)]*k)));total=passed=0
    for tape in product(fields,repeat=n):
        bins=[[z for z in tape if z[0]==p] for p in range(b)]
        brute=sum(all(any(s[0]==u[0] and s[i+1]==u[i+1] for s in tape) for i in range(k)) for u in fields)
        count=0
        for bucket in bins:
            v=1
            for i in range(k): v*=len({s[i+1] for s in bucket})
            count+=v
        assert brute==count and brute<=sum(len(bucket)**k for bucket in bins)
        total+=len(fields);passed+=brute
    return dict(buckets=b,symbols=f,dimensions=k,signatures=n,tape_target_pairs=total,covered=passed)

def summary():
    assert 8*16+45==173 and 256-173==83
    peak=sum(weight(j)*CAP[j] for j in range(1,23))
    assert peak<=B
    terms={}
    for j in range(2,23):
        t=CAP[j]
        if j<=5:
            assert 179<=t
            excess=mu(j)**180/(180*(t+1-179)**179)
        else: excess=mu(j)**(t+1)/factorial(t+1)
        term=weight(j)*excess
        assert term<=F(B,2**139)
        terms[str(j)]=[min(9999,(term.denominator.bit_length()-term.numerator.bit_length())),t]
    tail=23**8*mu(23)
    assert tail<=F(B,2**143)
    assert F(24,23)**8<=2
    # For j>=23 this ratio decreases: ((j+1)/j)^8 / (32*(j+1)).
    assert F(24,23)**8/(32*24)<F(1,2)
    clipped=sum([F(22*B,2**139),F(2*B,2**143)])
    assert clipped<=F(B,2**133)
    assert clipped/FIELDS<=F(1,2**261)
    # A trace with at least one reserved honest call funds the excess for every Q<=2^127.
    assert F(2**127,2**261)<=F(1,2**127)
    return {"official_checker":False,"model":"iid 2^40 signing tape; numerical concentration audit, not a coupling to the actual scheme",
           "sum_of_weighted_caps":peak,"bucket_count":B,"first_nontrivial_to_last_cap":list(CAP[2:]),
           "all_21_finite_inequalities":True,"large_index_geometric_tail":True,
           "expected_clipped_volume_at_most":"2^45 / 2^133",
           "mean_excess_density_at_most":"2^-261",
           "adaptive_charge_hypotheses":["same marginal iid full history","fresh reply uniform before observing it",
             "at most Q-1 bad-event probes on a budget-Q run; one independent charged honest call","Q<=2^127"],
           "toy_counts":[toy(2,2,2,2),toy(3,2,3,2)]}
if __name__=="__main__":print(json.dumps(summary(),indent=2))
