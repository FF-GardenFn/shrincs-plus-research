"""Read exported certificates, independently recompute their wire/budget/gate
and check strict exclusions using the ROUNDED published probability endpoints."""
import csv,gzip,json
from k2_run import *
from collections import Counter
from occupancy import R0,GL,G,F
def main():
    ref=Q(1506744997644522711747396022709925,U)
    assert abs(float(mom(646493))-65535.91935)<.001 and mom(646493)<=65536<mom(646494)
    assert GATE*ref<ALLOW and GATE*ref*1210>ALLOW*1209
    pts=Counter()
    for stem in ['k2-catalog','k2-fixed','k2-finalists']:
        shapes=[(tuple(a),s,bool(g)) for a,s,g in json.loads((W/(stem+'-shapes.json')).read_text())]
        rejected=eq=total=0
        with gzip.open(W/(stem+'.csv.gz'),'rt') as f:
            for r in csv.DictReader(f):
                d,m,k=map(int,(r['init_digit_bits'],r['banks'],r['root_bits']))
                ss=tuple(shapes[i] for i in map(int,r['shapes'].split()))
                code=r['insertion_rank'];ins=() if code=='cycle' else tuple(map(int,code))
                c=Case(d,m,k,ss,ins);v,V,B,S,gate,kg,D=costs(c)
                assert [v,V,B,B+2750055,S,max(S,ceil((V+1804)*5024,4121)),kg]==[int(r[t]) for t in ('values','forest_verify','build','fixed','wire_bytes','score_bytes','gate_copies')]
                lo,hi=[Q(int(r[t]),U) for t in ('P_lo_over_2^224','P_hi_over_2^224')]
                assert 0<lo<=hi<=1 and kg*D<=1<<203
                if stem=='k2-fixed':
                    rejected+=lo>ref;eq+=hi==ref
                else:
                    assert B<=646493 and max(S,ceil((V+1804)*5024,4121))<=2799 and gate*lo>ALLOW
                    if stem=='k2-catalog':pts[d,m]+=1
                    rejected+=1
                total+=1
        if stem=='k2-fixed':assert total==4096 and rejected==4094 and eq==2
        if stem=='k2-catalog':assert len(pts)==15 and total==56027
        print(stem,total,'checked;',rejected,'physical exclusions;',eq,'baseline upper endpoints')
    with (W/'k2-other-maps.csv').open() as f:
        rr=list(csv.DictReader(f))
        for row in rr:
            import ast
            ss=ast.literal_eval(row['row_codes']);R=(1<<int(row['root_bits']))*prod((1<<(len(c)-g))*count(tuple(x+1 for x in c),s) for c,s,g in ss)
            rate=Q(int(row['gate_copies'])*R,1<<219)
            l,h=Q(int(row['P_lo_over_2^224']),U),Q(int(row['P_hi_over_2^224']),U)
            assert 0<l<=h<=1
            if row['shape']!='accepted codes':assert l*rate>ALLOW
        assert len(rr)==9
    print('nine non-bank probability intervals; all six short designs excluded')
if __name__=='__main__':main()
