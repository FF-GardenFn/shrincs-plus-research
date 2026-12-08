"""Independent replay. The four literals arrays in OccDP are read ONLY as checks."""
import json, re
from pathlib import Path
from math import log2
from coverage import *

HERE=Path(__file__).resolve().parent
f=(HERE.parent/'leader-2844/submission/ShrincsGolfCandidate/F5_2871/OccDP.lean').read_text()
def arr(name):return list(map(int,re.findall(r'\d+',re.search(r'def '+name+r' : Array Nat := #\[(.*?)\]',f,re.S)[1])))
a,b,c,d=map(arr,('f5PredArr','f5Lo6Arr','f5Up6Arr','pBUArr'))
rows=score(*rootrows(),compare=list(zip(a,b,c,d,d)))
control=sum(price(rows,1<<40))
assert control==1482972697366682177608533963147670
terms=price(rows); n=sum(terms); cert=sum(price(list(zip(a,b,c,d,d))))
assert n==cert
assert F(n,U)*GATE<=ALLOW and F(n,U)*GATE*1210/1209>RATE
result=dict(load=LIFE,unit=U,terms=terms,control=control,computed=n,certificate=cert,
            gate=float(GATE),conditional_log2=log2(F(n,U)),raw_log2=log2(F(n,U)*GATE),
            allow_log2=log2(ALLOW),raw_margin=log2(ALLOW/(F(n,U)*GATE)))
print(json.dumps(result,indent=2))
(HERE/'calibration.json').write_text(json.dumps(result,indent=2)+'\n')
