"""Check the actual search and HT sign control on the VCVio query tree, at every fixed H."""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import ROOT,HERE,AR,sha
sys.path.append(str(ROOT/'wct'));from source import get,decl
N='ShrincsGolfCandidate.CounterRank';W='ShrincsGolfCandidate.Wct5'
def run(lean):
    c=ROOT/'.cache/rank42-walk';shared=ROOT/'.cache/wct-wire-proof';fields=ROOT/'.cache/rank42-fields';rank=ROOT/'.cache/rank42-lean';c.mkdir(exist_ok=True)
    ns=c/N.replace('.','/');ns.mkdir(parents=True,exist_ok=True);env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[c,shared])))
    for f,to in [(ns/'Rank.olean',rank/N.replace('.','/')/'Rank.olean'),(c/'ShrincsGolfCandidate/Wct5',shared/'ShrincsGolfCandidate/Wct5'),(c/'ShrincsGolfCandidate/WctCompact',shared/'ShrincsGolfCandidate/WctCompact')]:
        if not f.exists():f.symlink_to(to,target_is_directory=to.is_dir())
        assert f.resolve()==to.resolve()
    fs=(fields/'NativeRankFields.lean').read_text();at=fs.index('namespace '+W+'\n');fs='import NativeOrganizer\nimport '+N+'.Rank\n'+fs[at:fs.index('\nset_option format.width 300')]
    with tarfile.open(AR)as t:
        sc,pa,co=[get(t,'Wct5/'+k+'.lean').decode()for k in ('Scheme','Params','Codebook')];orc=get(t,'ShrincsGolf/Oracle.lean').decode()
    with tarfile.open(ROOT/'sources/vcvio-25f26bf.tar.gz')as v:ev=get(v,'VCVio/OracleComp/SimSemantics/SimulateQ.lean').decode()
    mods={};facts={};pieces={}
    def dd(s,ns):
        t=''
        for n in ns.split():
            x=decl(s,n);pieces[n]=sha(x.encode());t+=x
        return t
    def build(n,s,names=()):
        f=c/(n.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);mods[n]=sha(s.encode());f.write_text(s+'\nset_option format.width 300\n'+''.join('#print axioms '+N+'.'+k+'\n'for k in names))
        v=subprocess.run([lean,'-j','1','-M','530','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,text=True,capture_output=True,timeout=28)
        if v.returncode or v.stderr or 'warning:'in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for k in names:
            z=next(x for x in v.stdout.splitlines()if "'"+N+'.'+k+"'"in x);xs=z.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in z else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[k]=xs
    build('NativeRankFields',fs)
    ff=(fields/N.replace('.','/')/'Fields.lean').read_text().split('\nset_option format.width 300',1)[0];build(N+'.Fields',ff)
    s='import '+N+'.Fields\nuniverse u\nnamespace ShrincsGolf\n'+dd(orc,'Hash')+'end ShrincsGolf\nnamespace OracleComp\n'+dd(ev,'evalWithAnswerFn evalWithAnswerFn_pure')+'''
theorem evalWithAnswerFn_bind (h : ShrincsGolf.Hash) (p : OracleComp ShrincsGolf.HashSpec α)
    (f : α → OracleComp ShrincsGolf.HashSpec β) :
    evalWithAnswerFn h (p >>= f)=evalWithAnswerFn h (f (evalWithAnswerFn h p)) := by
  induction p using PFunctor.FreeM.induction with
  | pure x => rfl
  | lift_bind q k ih => exact ih (h q)
end OracleComp
namespace ShrincsGolfCandidate.Wct5
'''+dd(pa,'htHeight HT_L WCT_K WCT_M ansNode')+'end '+W+'\nnamespace '+W+'.Codebook\n'+dd(co,'WotsDigits GoodDigest extractRawCoord decodeHMsg')+'end '+W+'.Codebook\n'
    s+='''
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
class NativeStageOps where
  wframe : Nat → Nat → Nat → Nat → Node → Query
  wdecode : BitVec 256 → Option WotsDigits
  tree : Bool → BitVec 128 → Nat → Nat → Option Nat → Option (Nat → Nat) → Nat → Nat → OracleComp HashSpec (Node × List Node × List Node)
  pframe : BitVec 128 → Message → Query
  mframe : Nat → BitVec 128 → Message → Query
  fframe : Nat → List Node → Query
  forest : BitVec 128 → Nat → (Fin 5 → Fin 512 × Fin WCT_M) → Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
namespace ShrincsGolfCandidate.Wct5.Codebook
abbrev decodeWots [NativeStageOps] := NativeStageOps.wdecode
end ShrincsGolfCandidate.Wct5.Codebook
namespace ShrincsGolfCandidate.Wct5.Wire
abbrev wireHWots [NativeStageOps] := NativeStageOps.wframe
abbrev wirePrfMsg [NativeStageOps] := NativeStageOps.pframe
abbrev wireHMsg [NativeStageOps] := NativeStageOps.mframe
abbrev wireForestRoot [NativeStageOps] := NativeStageOps.fframe
end ShrincsGolfCandidate.Wct5.Wire
namespace ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Wire
abbrev treehashM [NativeStageOps] := NativeStageOps.tree
abbrev signWctLoop [NativeStageOps] := NativeStageOps.forest
'''
    s+=dd(sc,'hQuery')+'theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) : evalWithAnswerFn h (hQuery q)=h q := rfl\n'+dd(sc,'searchLoop skPrfOf skSeedOf')+'variable [NativeStageOps]\n'+dd(sc,'signHtLoop signIdeal')+'end '+W+'.Scheme\n';build('NativeRankWalk',s)
    parts=['Search']
    if (HERE/'SignGood.lean').is_file():parts.append('SignGood')
    for n in parts:
        src=(HERE/(n+'.lean')).read_text();src='import NativeRankWalk\n'+(src if n=='SignGood'else src[src.index('namespace '+N):])
        if n=='Search':src=src.replace('def frame42','variable [NativeStageOps]\ndef frame42')
        else:src=src.replace('open ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Scheme','open ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Scheme\nvariable [NativeStageOps]')
        build(N+'.'+n,src,re.findall(r'^theorem (\w+)',src,re.M))
    return {'official_checker':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'original_declarations_sha256':pieces,'modules_sha256':mods,'theorems':facts,'scope':'Real VCVio free HashSpec and fixed-answer evaluator; verbatim bounded search, five-layer signHtLoop and signing control. Hash frames, WOTS predicate, forest and complete treehash effects are universally quantified. An early hit on each reachable path suffices; no claim of independent roots or of an official shared-oracle probability receipt.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();v=run(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'native_reachable_search_facts':len(v['theorems']),'official_checker':False}))
