"""Native check of the actual ideal public-lift program and re-encoding/freshness implications."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from codec import HERE,ROOT
from images import sha,PIN,AR
from prove_window import N,U,get,decl

def main(lean):
    assert sha(AR.read_bytes())==PIN
    cache=ROOT/'.cache/window42-lift';cache.mkdir(exist_ok=True)
    roots=[ROOT/'.cache'/k for k in ['window42-lean','rank42-concrete','rank42-walk','wct-wire-proof']]
    # Lean looks up candidate roots by package directories. Populate only the necessary shared .oleans.
    def link(p,s):
        p.parent.mkdir(exist_ok=True,parents=True)
        if not p.exists():p.symlink_to(s,target_is_directory=s.is_dir())
        assert p.resolve()==s.resolve() and p.exists(),p
    for k,source in [('ShrincsGolfCandidate/Wct5',roots[3]),('ShrincsGolfCandidate/WctCompact',roots[3]),('ShrincsGolfCandidate/CounterRank',roots[2])]:
        if source is not None:link(cache/k,source/k)
    for n in ['Wire','Recovery','First']:
        k=N.replace('.','/')+'/'+n+'.olean';link(cache/k,roots[0]/k)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[cache,*roots])));hs={};facts={}
    ver=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in ver
    with tarfile.open(AR) as t: pa,sc=[get(t,'Wct5/'+n+'.lean').decode() for n in ('Params','Scheme')]
    chunks={n:decl(s,n) for s,names in [(pa,'htSigBase wctSigBase'),(sc,'decodeSig sliceNodes verifyWctLoop verifyHtLoop verifyIdeal')]for n in names.split()}
    def compile(n,s,names=()):
        f=cache/(n.replace('.','/')+'.lean');f.parent.mkdir(exist_ok=True,parents=True)
        hs[n]=sha(s.encode());f.write_text(s+'\nset_option format.width 450\n'+''.join('#print axioms '+N+'.'+k+'\n'for k in names))
        r=subprocess.run([lean,'-j1','-M520','-R',str(cache),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=40)
        if r.returncode or r.stderr or 'warning:'in r.stdout:raise RuntimeError((r.stdout+r.stderr)[:3800])
        for k in names:
            l=next(z for z in r.stdout.splitlines() if "'"+N+'.'+k+"'" in z)
            a=l.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in l else [];assert set(a)<={'propext','Quot.sound','Classical.choice'};facts[k]=a
    p='import NativeTreeCorrect\nnamespace '+U+'\n'+chunks['htSigBase']+chunks['wctSigBase']+'end '+U+'\nnamespace '+U+'.Scheme\nopen ShrincsGolf OracleComp '+U+' '+U+'.Codebook '+U+'.Wire\n'+chunks['decodeSig']+chunks['sliceNodes']+'variable [NativeFrames42]\n'+''.join(chunks[k]for k in ['verifyWctLoop','verifyHtLoop','verifyIdeal'])+'end '+U+'.Scheme\n'
    compile('NativeWindowVerifier',p)
    s=(HERE/'Ideal.lean').read_text().replace('import '+U+'.Scheme','import NativeWindowVerifier').replace('/-- Public recovery','variable [NativeFrames42]\n/-- Public recovery',1)
    compile(N+'.Ideal',s)
    s=(HERE/'Lift.lean').read_text().replace('theorem lift_repacks','variable [NativeFrames42]\ntheorem lift_repacks',1)
    compile(N+'.Lift',s,re.findall(r'^theorem (\w+)',s,re.M))
    return {'compiler':ver,'official_checker':False,'parent':PIN,'upstream_verifier_declarations':{n:sha(s.encode())for n,s in chunks.items()},'modules':hs,'theorems':facts,'scope':'Full executable oracle-program bodies for keygen, signing, public window recovery and parent verification under arbitrary deterministic frame constructors and bounded-digit gates. Every successful public lift repacks uniquely; signed-pair freshness transfers even with filtered signing failures. No bound for the repeated count or proof of legacy verifier acceptance yet.'}
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');q.add_argument('--receipt',type=Path);a=q.parse_args();v=main(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'kernel_facts':len(v['theorems']),'official_checker':False}))
