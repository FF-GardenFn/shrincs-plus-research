"""Tight integer brackets for independent rectangular cutoffs under a six-family union proof."""
import argparse,json,math
from pathlib import Path
from bounds import FTS,HT
from wire import RADICES,LOW
P=640;DEN=1<<P
def interval(n,d,k):
    lo=lambda a,b:a*b//DEN
    hi=lambda a,b:(a*b+DEN-1)//DEN
    a=(n*DEN//d,(n*DEN+d-1)//d);r=(DEN,DEN)
    while k:
        if k&1:r=lo(r[0],a[0]),hi(r[1],a[1])
        a=lo(a[0],a[0]),hi(a[1],a[1]);k//=2
    return r
def compute():
    rows=[]
    for i,(success,lg) in enumerate(zip([FTS]+[HT]*5,[256,43,34,25,16,8],strict=True)):
        sn,d=success;n=d-sn;threshold=1<<(P-lg-128)
        def okay(k):
            l,u=interval(n,d,k)
            if u<=threshold:return True
            if l>threshold:return False
            raise ArithmeticError('rounding interval crosses the threshold')
        a,b=0,RADICES[i]*LOW;assert not okay(a) and okay(b)
        while a+1<b:
            m=(a+b)//2
            if okay(m):b=m
            else:a=m
        l0,u0=interval(n,d,a);l1,u1=interval(n,d,b);assert l0>threshold>=u1
        rows.append({'log2_message_or_positions':lg,'necessary_minimum_trials':b,'lower_bound_at_one_fewer':str(l0),'upper_bound_at_minimum':str(u1),'threshold_numerator':str(threshold)})
    prod=math.prod(v['necessary_minimum_trials']for v in rows)
    bits=(prod-1).bit_length();whole=28250+bits
    assert bits==142 and 8*3548<whole<=8*3549
    return {'official_checker':False,'denominator_log2':P,'rows':rows,'minimum_counter_product':str(prod),'counter_bits_necessary':bits,'minimum_total_bits_in_model':whole,'minimum_bytes':(whole+7)//8,'scope':'Restriction only: retain a 128-bit nonce and 218 independent 129-bit nodes; store all counter tuples in a rectangle; prove failure by summing six geometric bounds over all messages and positions. Each summand must itself meet 2^-128. Does not show impossibility for correlated counters, oracle-assisted decoding, altered schemes, or a sharper non-union probability argument.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();v=compute()
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({k:v[k] for k in ['counter_bits_necessary','minimum_total_bits_in_model','minimum_bytes']}))
