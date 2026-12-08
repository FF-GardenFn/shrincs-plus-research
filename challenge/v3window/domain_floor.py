"""Count the standalone parser's valid windows for a fixed prefix, with two independent counts."""
import argparse,json,re,subprocess,tempfile
from math import prod
from pathlib import Path
from codec import BITS,WINDOW,RAD,PREFIX,SHORT_WIDTH,rank,unrank
from screen import HERE,ROOT,N,compile_mod,sha

def count(lean):
    assert PREFIX==2912 and sum(SHORT_WIDTH[:3])==140 and (RAD,WINDOW,BITS)==((46,56,65,33),(8,8,4,4,4),(25,23,23,23,22))
    whole=adjust=0;exceptions=[];flags=1<<140;fts=2**BITS[0]//WINDOW[0]
    bucket=[8192*r//w for r,w in zip(RAD,WINDOW[1:],strict=True)]
    for code in range(3876):
        h=unrank(code);assert rank(h)==code and sum(h)<=15
        rooms=[max(0,min(8192*r,2**bits-8192*r*k))//w for r,w,bits,k in zip(RAD,WINDOW[1:],BITS[1:],h,strict=True)]
        whole+=prod(rooms)
        if rooms!=bucket:
            exceptions.append(dict(highs=h,whole_lane_windows=rooms));adjust+=prod(bucket)-prod(rooms)
    windows=fts*whole
    assert {tuple(x['highs']) for x in exceptions}=={(0,0,15,0),(0,0,0,15)}
    assert adjust==16*46*56*(33+65)*1024*2048**3
    assert windows==2**22*1024*2048**3*(3876*46*56*65*33-16*46*56*(33+65))
    grid=fts*prod(4*x for x in bucket)
    assert grid*flags>2**232 and (windows*flags-1).bit_length()==240
    cmp=ROOT/'sources/PROMOTION-2942.json';promo=json.loads(cmp.read_text());assert promo['claim']['S']==2942
    vr=HERE/'vectors/receipt.json';last=json.loads(vr.read_text())['boundary_cases']['v3last']
    assert last['exit']==0 and last['blocks']==2413 and last['blocks']>4121*2941//5024
    leanver=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in leanver and '819816b2' in leanver
    src=(HERE/'DomainFloor.lean').read_text();ns=N+'.DomainFloor'
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        facts=compile_mod(lean,Path(td),ns,src,re.findall(r'^theorem (\w+)',src,re.M))
    return dict(command='python3 -B v3window/domain_floor.py --receipt v3window/domain-floor.json',
        compiler=leanver,theorems=facts,local_source_base='cd919d4727556717c9c6e3ee1c0950bbbc66477e',
        source_sha256={p:sha((HERE/p).read_bytes()) for p in ('DomainFloor.lean','domain_floor.py','codec.py','screen.py','wire.json','vectors/receipt.json')},
        promoted_revision=promo['promoted'],comparator_receipt_sha256=sha(cmp.read_bytes()),official_bytes=2942,
        independent_message_window_count=fts,rank_tuples_checked=3876,truncated_tuples=exceptions,
        windows=windows,rectangular_witness_windows=grid,arbitrary_flags_bits=140,minimum_bits_for_all_windows_and_flags=(windows*flags-1).bit_length(),
        strict_target_bytes=2941,strict_compression_cap=2412,strict_cycle_cap=588200,current_last_hit_compressions=last['blocks'],
        official_checker=False,scope='Fixed 2,912-byte prefix and all mathematically usable counter windows with 140 independent flags. This is a limit on lossless repacking of the current standalone wire domain, not on signatures in general or a constrained cryptographic sublanguage.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args()
    r=count(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:r[k] for k in ('windows','minimum_bits_for_all_windows_and_flags','strict_compression_cap','official_checker')}))
