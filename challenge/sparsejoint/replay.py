"""Rebuild the complete short images, compare original #270 behavior, and reproduce public fixtures."""
import argparse,json,tempfile
from pathlib import Path
from build import build
from parent import HERE,ROOT,REV,PIN,sha,sha256,get_images,save
from lab import runner,run
from wire import pack,expand,parts,parent,rank,unrank,PAY,LIMIT,RAD,fcap

def replay(write=False):
    def keep(p,b):
        if write:p.parent.mkdir(exist_ok=True);p.write_bytes(b)
        else:assert p.read_bytes()==b,p
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td);im=d/'short';meta=build(im);old=save(d/'orig',get_images());ex=runner(d)
        for p in im.iterdir():keep(HERE/'images'/p.name,p.read_bytes())
        vec={};cases={};injections={}
        def agree(pk,msg,sig):
            short,_,trace=run(ex,im,'verify',pk+msg+sig,2927,True)
            big=expand(sig)
            if big is None:
                assert short['exit']==1 and short['calls']==short['blocks']==0
            else:
                orig,_,ot=run(ex,old,'verify',pk+msg+big,2928,True)
                assert orig['exit']==short['exit'] and ot==trace
                assert orig['blocks']==short['blocks'] and orig['calls']==short['calls']
            assert short['blocks']<=2400 and short['cycles']<=585400
            return short
        tag=lambda x:sha256(b'SparseJoint independent fixture #2: '+x).digest()
        def flip(x,i=0):return x[:i]+bytes([x[i]^1])+x[i+1:]
        for label,sk,msg in [('ascending',bytes(range(32)),bytes(range(31,-1,-1))),('tagged',tag(b'synthetic seed'),tag(b'message'))]:
            k,pk,_=run(ex,im,'keygen',sk,2927)
            assert k['exit']==0 and (im/'keygen.code').read_bytes()==(old/'keygen.code').read_bytes()
            s,sig,_=run(ex,im,'sign',sk+msg,2927);so,wide,_=run(ex,old,'sign',sk+msg,2928)
            assert s['exit']==so['exit']==0 and len(sig)==2927 and pack(wide)==sig and expand(sig)==wide
            assert (s['blocks'],s['calls'],s['ordered_sha256'])==(so['blocks'],so['calls'],so['ordered_sha256'])
            v=agree(pk,msg,sig);assert v['exit']==0
            keep(HERE/'vectors'/(label+'.sig'),sig)
            vec[label]=dict(synthetic_seed=sk.hex(),message=msg.hex(),public_key=pk.hex(),counter_values=parts(wide)[1],
                signature_bytes=len(sig),signature_sha256=sha(sig),expanded_sha256=sha(wide),keygen=k,sign=s,
                parent_sign_cycles=so['cycles'],verify=v)
            for name,x,y,z in [('wrong_key',flip(pk),msg,sig),('wrong_message',pk,flip(msg),sig),
                               ('first_node',pk,msg,flip(sig,16)),('high_node_bit',pk,msg,flip(sig,2896))]:
                q=agree(x,y,z);cases[label+'_'+name]=q;assert q['exit']==1
        pre=parts(wide)[0]
        for label,n in [('first',0),('last',LIMIT-1),('first_reserved',LIMIT),('top_reserved',2**110-1)]:
            z=(pre+(n<<PAY)).to_bytes(2927,'little');q=agree(pk,msg,z);cases[label]=q
            if n<LIMIT:assert pack(expand(z))==z
            else:assert q['exit']==1 and q['calls']==0
        # Synthetic entry-state tests isolate the real emitted sign-side adapter at its parent return.
        for label,f,h in [('zero',0,(0,0,0,0)),('last_legal',fcap(60)-1,(4,5,5,46)),
                          ('forest_over',fcap(60),(4,5,5,46)),('s_over',0,(61,0,0,0)),
                          ('t_over',0,(0,57,0,0)),('u_over',0,(0,0,52,0)),('v_over',0,(0,0,0,47))]:
            gs=(f,*(x*r for x,r in zip(h,RAD,strict=True)));w=parent(pre,gs);expected=pack(w)
            q,z,_=run(ex,im,'pack',w,2927)
            assert q['calls']==0 and q['exit']==int(expected is None)
            if expected is not None:assert z==expected and expand(z)==w
            injections[label]=q
        source={n:sha((HERE/n).read_bytes()) for n in ('wire.py','verify.py','adapter.c','build.py','parent.py','lab.py','replay.py')}
        result=dict(command='python3 -B sparsejoint/replay.py',parent_revision=REV,parent_archive_sha256=PIN,
            images=meta,source_sha256=source,interpreter_sha256=sha((d/'runner.c').read_bytes()),vectors=vec,cases=cases,
            isolated_sign_adapter=injections,official_score=None,
            scope='Synthetic seeds; original authenticated #270 images vs compact RV64IM images. The separate public reference combines Python expansion with the original verification image. Every listed comparable public query stream agrees byte for byte. No universal machine or security certificate.')
        keep(HERE/'vectors/receipt.json',(json.dumps(result,indent=2)+'\n').encode())
        return result
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--write-vectors',action='store_true');r=replay(ap.parse_args().write_vectors)
    print(json.dumps(dict(vectors={l:[a['signature_bytes'],a['verify']['blocks'],a['verify']['cycles']] for l,a in r['vectors'].items()},wire_cases=len(r['cases']),isolated=len(r['isolated_sign_adapter']),score=None)))
