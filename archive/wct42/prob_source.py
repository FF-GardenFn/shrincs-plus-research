"""Generate probability wrappers against the pinned full VCVio/Mathlib names.
Sources are staged for full elaboration, not represented as kernel or checker receipts.
"""
import argparse,json,sys,tarfile
from images import ROOT,HERE,AR,PIN,sha
from pathlib import Path
sys.path.append(str(ROOT/'wct'));from source import get,decl
N='ShrincsGolfCandidate.CounterRank';W='ShrincsGolfCandidate.Wct5'
def moments():
    assert sha(AR.read_bytes())==PIN
    with tarfile.open(AR)as f:s=get(f,'Wct5/Budgets.lean').decode().replace('@[simp] private theorem','private theorem')
    ns=N+'.Moments'
    out='import '+N+'.Charges\nimport '+W+'.Budgets\nnamespace '+ns+'\nopen ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist '+N+'\nopen scoped ENNReal\nvariable {α β : Type}\n'
    for n in ['expectedValue_pure','expectedValue_bind','expectedValue_map','withRandomOracle_map']:out+=decl(s,n)
    return out+(HERE/'BudgetBody.lean.inc').read_text()+'end '+ns+'\n'
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();a.out.write_text(moments())
