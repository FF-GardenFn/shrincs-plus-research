"""Count literal expand-then-verify against the fused public verifier on two real SHA-256 fixtures."""
import argparse,json,tarfile
from pathlib import Path
from codec import WINDOW,bases
from reference import verify
from screen import HERE,REV,IMG,PIN,sha
from log_source import PROJECTION,get

def streamseq(qs):
    return b''.join(len(q).to_bytes(4,'little')+q for q in qs)

def costs(requests):
    assert all(len(q) in (64,384) for q in requests)
    return dict(calls=len(requests),compressions=sum(len(q)//64 for q in requests),
                ordered_sha256=sha(streamseq(requests)))

def check():
    assert sha(IMG.read_bytes())==PIN
    with tarfile.open(IMG) as t:
        proj=get(t,'submission/'+PROJECTION.replace('.','/')+'.lean')
        table=get(t,'submission/'+PROJECTION.replace('.Projection','.Table').replace('.','/')+'.lean')
    assert 'let some w ← expand m short | return none'.encode() in proj and b'long .verify (m,pk,w)' in proj
    assert 'calls h (ideal p input) ≤ calls h (sub.run p input)'.encode() in table
    vr=HERE/'vectors/receipt.json';rr=json.loads(vr.read_bytes());out={}
    for label,v in rr['vectors'].items():
        sig=(HERE/'vectors'/(label+'.sig')).read_bytes()
        assert sha(sig)==v['signature_sha256'] and sha((HERE/'reference.py').read_bytes())==rr['local_sources']['reference.py']
        qs=[]
        assert verify(bytes.fromhex(v['public_key']),bytes.fromhex(v['message']),sig,trace=qs)
        cs=v['recovered_counters'];base=bases(sig)[2];visits=[[] for _ in range(5)];core=[];end=None;prefix_matches=None
        for i,q in enumerate(qs):
            if q[0] in (3,36):
                head=int.from_bytes(q[:8],'little')
                j=0 if q[0]==3 else 1+((head>>8)&15)
                n=head>>(8 if j==0 else 24)
                visits[j].append(n)
                if n!=cs[j]:continue    # Only unsuccessful probes are absent from the long verifier.
                if j==4:
                    assert end is None
                    end=i+1;prefix_matches=len(core)+1
            core.append(q)
        assert visits==[list(range(b,n+1)) for b,n in zip(base,cs,strict=True)]
        assert all(len(a)<=w for a,w in zip(visits,WINDOW,strict=True)) and end is not None
        assert core[prefix_matches:]==qs[end:]
        fused,expanded=costs(qs),costs(core)
        for obs,ref in [(fused,v['verify']),(expanded,v['expanded_core_verify'])]:
            assert (obs['calls'],obs['compressions'],obs['ordered_sha256'])==(ref['calls'],ref['blocks'],ref['ordered_sha256'])
        # Public extractor stops immediately after the successful top WOTS probe. It
        # has no need to finish the top chains or compare the final key to return counters.
        extractor=costs(qs[:end]);literal=costs(qs[:end]+core);shared=costs(core[:prefix_matches])
        for key in ('calls','compressions'):
            assert literal[key]==extractor[key]+expanded[key]==fused[key]+shared[key]
        assert shared['calls']>0
        out[label]=dict(fused=fused,expanded=expanded,early_stop_extractor=extractor,unfused_projection=literal,
                        reexecuted_core_prefix=shared,probe_visits=[len(xs) for xs in visits])
    return dict(command='python3 -B v3window/charged_recovery.py --receipt v3window/charges.json',
        local_source_base='ea390c6e6ee242f5f6933c723911f84ff0c66a48',source_revision=REV,
        upstream_sha256={'Projection.lean':sha(proj),'Table.lean':sha(table)},
        local_sha256={p:sha((HERE/p).read_bytes()) for p in ('charged_recovery.py','reference.py','codec.py','vectors/receipt.json')},
        vectors=out,official_checker=False,
        scope='Exact call counts for a specified early-stop public extractor followed by the changed expanded verifier on two valid signatures. This disproves a pointwise call-domination premise for that literal transfer, not security of the candidate or feasibility of a direct charged proof.')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);a=p.parse_args();r=check()
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({k:{w:v[w]['calls'] for w in ('early_stop_extractor','expanded','unfused_projection','fused','reexecuted_core_prefix')} for k,v in r['vectors'].items()}))
