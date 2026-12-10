"""Run the required regression first. Read the studies in place; use python -B.

Paths: this folder is proposal/background/signing-frontier/; the mixed-layer study is
proposal/mixed-layers/ and the specification proposal/spec/SHRINCS.md (fetched by
proposal/fetch_sources.py, not committed).
"""
from pathlib import Path
import re
import sys

OUT = Path(__file__).resolve().parent
PROPOSAL = OUT.parents[1]
MIX = PROPOSAL / 'mixed-layers'
sys.path.insert(0, str(MIX))
import model as M
import search as S
from audit import audit

D = S.D
FLOORS = (0., 2.237718)
MULTS = (1, 1.25, 1.5, 2, 3, 4)
MEAN = 1_707_229
P99 = D['p99']
KG = D['kg']
REC = (M.spec_layers([(8,'C',5,81)]*3 + [(9,'C',4,53),(8,'C',4,53)]),14,9,13)
REVIEW11 = (*M.REVIEW[:3],11)


def regression():
    spec=(PROPOSAL/'spec'/'SHRINCS.md').read_text()
    nums=[int(re.search('CONST START '+k+r' -->(\d+)<!-- CONST END',spec)[1]) for k in
          ('SPHX_LAYER_COUNT','SPHX_XMSS_HEIGHT','WOTS_TW_CHAIN_BITS','SPHX_FORS_HEIGHT','SPHX_FORS_COUNT')]
    assert nums==[5,9,4,13,10]
    assert (D['bytes'], round(D['mean']), P99, KG) == (5777, MEAN, 1707286, 292351)
    rows = []
    for floor, params, expected in zip(FLOORS, (REC, REVIEW11),
            ((5115,1570,1523530,1641678,133631,13),
             (5131,1571,1632585,1662197,267263,11))):
        # Original branch search, but raise only the reuse floor: counter
        # exhaustion still has the study's 128-bit lifetime requirement.
        class Regression(S.Search):
            def submit(self, args):
                return (M.itsr(sum(h for h,c in args[0]),args[1],args[2])+args[3]
                        >= 128+floor and super().submit(args))
        obj = Regression('all')
        obj.F = S.forests(floor)
        obj.caps['mean'] = MEAN
        best = obj.run()
        r = S.winner(params)
        assert (best['bytes'] == r['bytes'] and r['reuse'] >= 128+floor
                and r['abort'] >= 128 and all(r[k]<=obj.caps[k] for k in S.KEYS))
        assert (r['bytes'],r['max'],round(r['mean']),r['p99'],r['kg'],r['g']) == expected
        assert r['avg'] == r['max']
        audit(r)  # separate coefficient, tree, ITSR and quantile calculation
        rows.append(r)
        print(f"CHECKED V0 1x floor={floor:.6f}: search={best['bytes']} B; "
              f"published witness {r['bytes']} B, g={r['g']}, V={r['max']}, "
              f"mean={r['mean']:.6f}, P99={r['p99']}, KG={r['kg']}, "
              f"reuse margin={r['reuse']-128:.9f}",flush=True)
    return rows


if __name__ == '__main__':
    regression()
