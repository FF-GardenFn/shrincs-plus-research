"""Compute the twelve rounds from codewords; compare to the published DP only AFTER computation."""
from occupancy import *
from pathlib import Path
import re
BASE=Path(__file__).resolve().parents[1]/'leader-2844/submission/ShrincsGolfCandidate/F5_2871'
def published(s,n):
    return list(map(int,re.search(r'def '+n+r' : Array Nat := #\[(.*?)\]',s,re.S)[1].replace('\n','').split(',')))
def run():
    upper=list(map(row,[R0]+[GL]*4+[G]));lower=list(map(row,[GL]*5+[F]))
    pred=[halves(q,upper,lower,True) for q in range(C+1)]
    src=(BASE/'OccDP.lean').read_text()
    for i,n in enumerate(['f5PredArr','f5Lo6Arr','f5Up6Arr']):
        assert [v[i] for v in pred]==published(src,n),n
    assert [bu(q) for q in range(C+1)]==published(src,'pBUArr')
    assert sum(sums(pred,1<<40))==1482972697366682177608533963147670
    ans=sums(pred);a=sum(ans);raw=GATE*Fraction(a,U)
    print('load',L,'terms',*ans,'grand',a,'unit',U,'g',float(GATE),'conditional',bits(Fraction(a,U)),'raw',bits(raw),'allow',bits(ALLOW),'margin',bits(ALLOW/raw))
    assert a==1506744997644522711747396022709925 and U==2**224
    assert raw<=ALLOW and raw*1210/1209>Fraction(LO,1<<256)
    return Fraction(a,U)
if __name__=='__main__': run()
