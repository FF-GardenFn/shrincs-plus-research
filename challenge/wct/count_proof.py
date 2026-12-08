"""Run the exact original WCT5 count construction against the actual VCVio free World monad."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
from interaction_proof import N,LOCK,VHASH
def run():
    pa=argparse.ArgumentParser();pa.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');pa.add_argument('--receipt',type=Path);a=pa.parse_args()
    lean=str(a.lean.resolve());c=ROOT/'.cache/wct-wire-proof';env=dict(os.environ,LEAN_PATH=str(c));prior=json.loads((LOCAL/'evidence/interaction.json').read_text())
    assert (c/(N.replace('.','/')+'/GameCore.olean')).is_file() and sha((LOCAL/'GameCore.lean').read_bytes())==prior['projected_modules_sha256'][N+'.GameCore'],'Run interaction_proof first'
    assert sha(ARCH.read_bytes())==PIN and sha((ROOT/'sources/vcvio-25f26bf.tar.gz').read_bytes())==VHASH
    with tarfile.open(ARCH) as t:oracle=get(t,'ShrincsGolf/Oracle.lean').decode();ft=get(t,'Wct5/Security/FiniteTable.lean').decode()
    with tarfile.open(ROOT/'sources/vcvio-25f26bf.tar.gz') as t:
        oc=get(t,'VCVio/OracleComp/OracleComp.lean').decode();oq=get(t,'VCVio/OracleComp/OracleQuery.lean').decode();ospec=get(t,'VCVio/OracleComp/OracleSpec.lean').decode()
    def pinned(n):
        b=(ROOT/'sources'/(n+'.lean')).read_bytes();assert sha(b)==LOCK[n];return b.decode()
    pf=pinned('mathlib-pfunctor-0df444a');fr=pinned('cslib-free-268b2bb');pieces={};mods={};facts={}
    def block(n,s,begin,stop=None):
        i=s.index(begin);v=(s[i:s.index(stop,i)] if stop else s[i:].split('\n\n',1)[0]).rstrip()+'\n'
        pieces[n]=sha(v.encode());return v
    def dd(n,s):
        v=decl(s,n);pieces[n]=sha(v.encode());return v
    t='import NativeFree\nuniverse u v w v₁ uA uB\nnotation "ℕ" => Nat\nnotation "Type*" => Type _\nnotation "Sort*" => Sort _\nnamespace PFunctor\nvariable (P : PFunctor.{uA,uB})\n'
    t+=dd('Obj',pf)+block('PFunctor.CoeFun',pf,'instance : CoeFun PFunctor')+'namespace FreeM\nvariable {P : PFunctor.{uA,uB}} {α : Type v}\n'
    t+=block('liftObj',fr,'abbrev liftObj (x')+block('liftObjInstance',fr,'instance : MonadLift P (P.FreeM)')+'end FreeM\nend PFunctor\n'
    t+='@[reducible]\n'+dd('OracleQuery',oq)+block('OracleQuery.mk',oq,'@[reducible] protected def OracleQuery.mk')+'namespace OracleSpec\nvariable {ι : Type u} {spec : OracleSpec.{u,v} ι}\n'
    t+=block('OracleSpec.query',oq,'protected def query (t :')+block('unifSpec',ospec,'@[inline, reducible] def unifSpec')+'end OracleSpec\n'
    t+='namespace OracleComp\nvariable {ι : Type u} {spec : OracleSpec.{u,v} ι}\n@[match_pattern,reducible]\n'+dd('queryBind',oc)+dd('recOn',oc)
    t+='local notation "query" => OracleSpec.query\n@[elab_as_elim]\n'+block('construct',oc,'protected def construct {α}')+'end OracleComp\nnamespace ShrincsGolf\nopen OracleSpec\n'
    for n in ['Query','HashSpec','World','hashCost']:t+=dd(n,oracle)
    t+='end ShrincsGolf\nnamespace ShrincsGolfCandidate.Wct5.Security.FiniteTable\nopen OracleSpec ShrincsGolf\n'+dd('count',ft)+'end ShrincsGolfCandidate.Wct5.Security.FiniteTable\n'
    for mod,txt,record in [('ShrincsGolfCandidate.Wct5.Security.FiniteTable',t,False),(N+'.Counted',(LOCAL/'Counted.lean').read_text(),True)]:
        names=re.findall(r'^theorem (\w+)',txt,re.M) if record else [];mods[mod]=sha(txt.encode())
        f=c/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(txt+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        p=subprocess.run([lean,'-j','1','-M','500','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=22)
        if p.returncode or p.stderr or 'warning:' in p.stdout:raise RuntimeError(p.stdout+p.stderr)
        for n in names:
            l=next(v for v in p.stdout.splitlines() if "'"+N+'.'+n+"'" in v);ax=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(ax)<={'propext','Quot.sound','Classical.choice'};facts[n]=ax
    r={'compiler':prior['compiler'],'official_checker':False,'full_vcvio_build':False,'original_items_sha256':pieces,'modules_sha256':mods,'theorems':facts,'scope':'Exact original organizer Query, HashSpec, unifSpec, World, hashCost, WCT5 FiniteTable.count, genuine primitive query lift and VCVio recursion. On every oracle branch both paired games have exactly the same natural-number charge. The original shared_count_eq_counted bridges this explicit counter to countedOracle; local checking does not rebuild that probability library.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'native_counter_facts':len(facts),'original_source_items':len(pieces),'official_checker':False}))
if __name__=='__main__':run()
