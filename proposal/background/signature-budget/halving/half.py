"""Serial lifetime × signing allowance × verification search."""
import argparse
from time import perf_counter
from regress import regressions
from checks import ROOT

def generate():
    legacy=regressions()  # fail before the new search or any filesystem write
    from grid import search,ledger
    from diagnose import diagnoses,diagnostic_ledger
    from width_bound import edge_bound
    from publish import report,runs
    from settings import HALF
    rows=search(legacy)
    diag=diagnoses(rows)
    wide=edge_bound(HALF,128.)
    assert wide==0, 'optimistic wider-width half-wire screen: unresolved candidate'
    products={'half.tsv':ledger(rows),'constraints.tsv':diagnostic_ledger(diag),
              'REPORT.md':report(rows,diag,wide)}
    products['RUNS.md']=runs(products)
    return products


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--regression-only',action='store_true')
    args=ap.parse_args()
    start=perf_counter()
    if args.regression_only: regressions()
    else:
        for name,data in generate().items():
            (ROOT/name).write_bytes(data)
    print(f'CHECKED wall {perf_counter()-start:.3f} s',flush=True)

if __name__=='__main__': main()
