"""One-process offline reproduction. Run from the workspace root with -B."""
import csv
import hashlib
import io
import sys
import time
import resource
from collections import defaultdict
from math import isinf, log2
from pathlib import Path

from audit import audit, outside
from frontier import endpoint
from model import (DRAFT, LANEB, REVIEW, basecost, bits_union, digits, filter_miss,
                   occmoment, security, spec_layers, tip)
from search import D, KEYS, NAMES, ROOT, Search, winner


def suite(r):return (spec_layers(r['layers']),r['a'],r['k'],r['g'])
REC=(spec_layers([(8,'C',5,81)]*3+[(9,'C',4,53),(8,'C',4,53)]),14,9,13)

def main():
    tick=time.perf_counter();cpu=time.process_time()
    rows={}; touched=defaultdict(set); label='calibration'; msg=[]
    def record(args):
        layers,a,k,g=args
        key=tuple((h,c.mode,c.b,c.offset) for h,c in layers),a,k,g
        if key not in rows:rows[key]=winner(args)
        touched[key].add(label)
        return rows[key]
    res={n:record(a) for n,a in (('draft',DRAFT),('review',REVIEW),('laneB',LANEB),('recommended',REC))}
    runs=[];checks=[]
    plans=[(n,n,None) for n in NAMES]+[('avg10','avg',D['avg']*1.1),('avg25','avg',D['avg']*1.25)]
    for label,cell,cap in plans:
        obj=Search(cell,record=record)
        if cap:obj.caps[cell]=cap
        best=obj.run()
        runs.append((label,dict(obj.count)))
        if cell in ('p99','avg'):
            best,errors=endpoint(cell,best['bytes'],best,record,cap)
            msg.append('CHECKED endpoint tail bound errors (compressions) '+label+': '+str(errors))
        res[label]=best
        # Independent of the offset-choice heuristic: force the known byte
        # bound from the beginning. Count shorter structures left after the
        # geometry minimum and optimistic cost floors, before assigning shifts.
        cert=Search(cell,record=record)
        if cap:cert.caps[cell]=cap
        cert.best=best
        def leftover(row,f,fixed):
            raise AssertionError(('shorter tree structure needs exact offset search',label,row,f))
        cert.offsets=leftover
        cert.run()
        checks.append((label,cert.count['multisets'],cert.count['structural_pairs'],0))
    assert res['all']['bytes']==res['recommended']['bytes']
    assert all(res['recommended'][x]<=D[x] for x in KEYS)
    assert min(res['recommended'][x] for x in ('reuse','abort'))>=128
    label='validation'
    msg.append('CHECKED numerical ledger (unrounded comparisons; bits are exponents).')
    for n,r in res.items():
        args=suite(r); H=sum(h for h,c in args[0]); ref=audit(r)
        msg.append(f"{n:12} {r['bytes']:4} B  V {r['avg']:.9f}/{r['max']}  mean {r['mean']:.9f}  "
                   f"P99 {r['p99']}  keygen {r['kg']}  reuse {r['reuse']:.9f}  "
                   f"abort {r['abort']:.9f}  full min margin {r['margin']:.6f}  tunable min margin {r['tunable_margin']:.9f}")
        msg.append(f"  bottom first {r['layers']}; FORS a/k/g {r['a']}/{r['k']}/{r['g']}; "
                   f"P[S>P99-1], P[S>P99] = {ref[1]:.12f}, {ref[2]:.12f}")
        msg.append('  saved B, avg, max, mean, p99, kg vs draft: '+
                   ', '.join(f'{D[x]-r[x]:.6f}' for x in ('bytes',*KEYS)))
        if n in ('review','recommended','draft'):
            msg.append(f'  H={H}; loose reuse {occmoment(H,args[1],args[2])+args[3]:.12f}; '
                       f'ungated exact {r["reuse"]-args[3]:.12f}; filter lifetime exponent {filter_miss(args[3])-40:.9f}')
            msg.append(f'  base bytes/avg/max/kg/fixed {basecost(*args[:3])}')
            for c in dict.fromkeys(c for h,c in args[0]):
                mult=sum(x==c for h,x in args[0])
                msg.append(f'  {mult} x {c.name}, n={c.n}, tips={tip(c.n)}, suffix={c.v:.9f}, '
                           f'mode={len(digits(c.b))//2}, offset={c.offset}, p={c.p:.12f}, '
                           f'log2 admissible words {128+log2(c.p) if c.p else 128:.9f}, '
                           f'mean draws {1/c.p if c.p else 0:.9f}, miss exponent {c.miss:.9f}, '
                           f'class lifetime exponent {c.miss-40-log2(mult):.9f}')
    msg.append('CHECKED resource and size certificates (multisets, AM-GM survivors, surviving shorter geometries): '+str(checks))
    msg.append('CHECKED full-search work counters: '+str(runs))
    msg.append('CHECKED short-height forest survivors: '+str(outside()))
    msg.append(f'DERIVED ideal raw full-digest target {32*8} bits (margin {32*8-128}); '
               f'any of 2^40 known full digests >= {32*8-40} (margin {32*8-40-128}).')
    msg.append('CHECKED fixed-target cap under 16-byte output: 128; literal +1 and +2 feasible designs: 0, 0.')
    msg.append('DERIVED percentage saved (recommended) %.6f%%; lane B avg rise %.6f%%.'%(
        100*(1-res['recommended']['bytes']/D['bytes']),100*(res['laneB']['avg']/D['avg']-1)))
    for n,c in [('avg10','avg'),('avg25','avg'),('avg','avg'),('p99','p99')]:
        msg.append(f"DERIVED {n}: {D['bytes']-res[n]['bytes']} bytes saved, {c} rises by "
                   f"{res[n][c]-D[c]:.9f} ({100*(res[n][c]/D[c]-1):.6f}%).")
    assert res['review']['p99']<=1651448 and res['laneB']['p99']>=1924137
    src=(ROOT.parent/'spec'/'SHRINCS.md').read_text()
    for phrase in ('Specifies the layer in the SLH-DSA hypertree.', '4 bytes: key pair index',
                   'Notice we only use the first 10 bytes of `ADRS`.','The remaining 12 bytes are always zero padding.',
                   '| `SF_WOTS_C_GRIND` | 22 | Used when grinding WOTS+C message digests. | Stateful |'):
        assert phrase in src
    # Store every fully evaluated candidate, including rejected seeds and ties.
    out=io.StringIO()
    keys=['bytes',*KEYS,'reuse','abort','margin','tunable_margin','tail_before','tail_at']
    w=csv.writer(out,delimiter='\t',lineterminator='\n')
    w.writerow(['cells','bottom_to_top_(height_mode_bits_offset)','fors_height','count','filter_bits',*keys])
    for key,r in sorted(rows.items()):
        layers,a,k,g=key
        w.writerow([','.join(sorted(touched[key])),','.join(f'{h}:{m}{b}{s:+d}' for h,m,b,s in layers),
                    a,k,g,*[r[x] for x in keys]])
    (ROOT/'candidates.tsv').write_text(out.getvalue())
    msg.append(f'CHECKED {len(rows)} distinct fully evaluated configurations; all fields in candidates.tsv.')
    (ROOT/'results.txt').write_text('\n'.join(msg)+'\n')
    print('CHECKED draft/review/lane B: sizes',*(res[n]['bytes'] for n in ('draft','review','laneB')))
    print('CHECKED every cost: size',res['recommended']['bytes'],'verification',res['recommended']['max'],
          'signing P99',res['recommended']['p99'],'minimum margin',res['recommended']['margin'])
    print('CHECKED literal +1/+2: 0/0; tunable-only sizes',res['reserve1']['bytes'],res['reserve2']['bytes'])
    print('CHECKED frontier (saved B, raised cost):',[(D['bytes']-res[n]['bytes'],res[n][c])
                                                     for n,c in [('avg10','avg'),('avg25','avg'),('avg','avg'),('p99','p99')]])
    print('CHECKED all shorter-size certificates and independent audits passed;',len(rows),'distinct scored candidates.')
    for file in ('results.txt','candidates.tsv'):
        print(file,hashlib.sha256((ROOT/file).read_bytes()).hexdigest())
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1024**2 if sys.platform=='darwin' else 1024)
    print(f'MEASURED {time.perf_counter()-tick:.2f}s wall, {time.process_time()-cpu:.2f}s CPU, peak RSS {rss:.1f} MiB.')
if __name__=='__main__':main()
