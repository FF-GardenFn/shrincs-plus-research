"""Check the original signIdeal and searchLoop control flow with arbitrary fixed substage outcomes.
This is a fixed-oracle projection, not a VCVio build or a proof of the substage algorithms.
"""
import argparse,json,os,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
N='ShrincsGolfCandidate.WctCompact';W='ShrincsGolfCandidate.Wct5'
def run():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();lean=str(a.lean.resolve());assert sha(ARCH.read_bytes())==PIN
    c=ROOT/'.cache/wct-wire-proof';tmp=ROOT/'.cache/wct-sign-proof';tmp.mkdir(parents=True,exist_ok=True)
    assert (c/(N.replace('.','/')+'/Fields.olean')).is_file(),'Run wct/prove.py first'
    with tarfile.open(ARCH) as t:s=get(t,'Wct5/Scheme.lean').decode();pms=get(t,'Wct5/Params.lean').decode();code=get(t,'Wct5/Codebook.lean').decode()
    original={}
    def pick(s,n):
        q=decl(s,n);original[n]=sha(q.encode());return q
    pre='''import ShrincsGolfCandidate.WctCompact.Fields
theorem le_rfl {a : Nat} : a≤a := Nat.le_refl _
namespace ShrincsGolf
abbrev Message := Bytes 32
abbrev SecretKey := Bytes 32
abbrev Coords := Fin 5 → Fin 2048 × Fin 8192
inductive Query where
  | prf (s : BitVec 128) (m : Message)
  | hmsg (n : Nat) (r : BitVec 128) (m : Message)
  | forest (p : Nat) (roots : List (BitVec 129))
abbrev Node := BitVec 129
/-- Every original forest/HT computation returns one such value at a fixed oracle. Quantify over all of them. -/
structure Hash where
  answer : Query → BitVec 256
  forestStage : BitVec 128 → Nat → Coords → Nat → List Node → List Node → (List Node × List Node)
  htStage : BitVec 128 → Nat → Nat → Node → List Node → List (BitVec 24) → Option (List Node × List (BitVec 24))
instance : CoeFun Hash (fun _ => Query → BitVec 256) := ⟨Hash.answer⟩
def HashSpec : Unit := ()
end ShrincsGolf
structure OracleComp (_ : Unit) (α : Type) where
  run : ShrincsGolf.Hash → α
instance (s : Unit) : Monad (OracleComp s) where
  pure a := ⟨fun _ => a⟩
  bind p f := ⟨fun h => (f (p.run h)).run h⟩
namespace OracleSpec
abbrev LocalFixed := Unit
end OracleSpec
namespace OracleComp
open ShrincsGolf
def evalWithAnswerFn (h : Hash) (p : OracleComp HashSpec α) := p.run h
@[simp] theorem evalWithAnswerFn_pure (h : Hash) (x : α) : evalWithAnswerFn h (pure x)=x := rfl
theorem evalWithAnswerFn_bind (h : Hash) (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
    evalWithAnswerFn h (p >>= f)=evalWithAnswerFn h (f (evalWithAnswerFn h p)) := rfl
end OracleComp
namespace ShrincsGolfCandidate.Wct5
'''
    pre+=pick(pms,'WCT_K')+pick(pms,'ansNode')+'end '+W+'\nnamespace '+W+'.Codebook\n'
    for k in ('GoodDigest','extractWctCoord','decodeHMsg'):pre+=pick(code,k)
    pre+='''end ShrincsGolfCandidate.Wct5.Codebook
namespace ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolf
abbrev wirePrfMsg := Query.prf
abbrev wireHMsg := Query.hmsg
abbrev wireForestRoot := Query.forest
end ShrincsGolfCandidate.Wct5.Wire
namespace ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolf OracleComp ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Wire ShrincsGolfCandidate.Wct5.Codebook
def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := ⟨fun h => h q⟩
@[simp] theorem evalWithAnswerFn_hQuery (h : Hash) (q : Query) : evalWithAnswerFn h (hQuery q)=h q := rfl
def signWctLoop (seed : BitVec 128) (pos : Nat) (cs : Coords) (fuel : Nat) (roots nodes : List (BitVec 129)) :
    OracleComp HashSpec (List (BitVec 129) × List (BitVec 129)) := ⟨fun h => h.forestStage seed pos cs fuel roots nodes⟩
def signHtLoop (seed : BitVec 128) (fuel pos : Nat) (root : BitVec 129) (nodes : List (BitVec 129)) (ctrs : List (BitVec 24)) :
    OracleComp HashSpec (Option (List (BitVec 129) × List (BitVec 24))) := ⟨fun h => h.htStage seed fuel pos root nodes ctrs⟩
'''
    for k in ('skPrfOf','skSeedOf','searchLoop','evalWithAnswerFn_searchLoop_some','signIdeal'):pre+=pick(s,k)
    pre+='end '+W+'.Scheme\n'
    original_bridge=(LOCAL/'SignDomain.lean').read_text();check=pre+original_bridge.split('\n',1)[1]+'\nset_option format.width 260\n#print axioms '+N+'.sign_domain\n'
    f=tmp/'Control.lean';f.write_text(check);res=subprocess.run([lean,'-j','1','-M','600',str(f)],env=dict(os.environ,LEAN_PATH=str(c)),capture_output=True,text=True,timeout=40)
    if res.returncode or res.stderr or 'warning:' in res.stdout:raise RuntimeError(res.stdout+res.stderr)
    line=next(l for l in res.stdout.splitlines() if "'"+N+".sign_domain'" in l);ax=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else [];assert set(ax)<={'propext','Quot.sound','Classical.choice'}
    r={'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'official_checker':False,'full_vcvio_build':False,'theorem':'sign_domain','axioms':ax,'original_source_sha256':original,'overlay_bridge_sha256':sha(original_bridge.encode()),'projection_sha256':sha(check.encode()),'scope':'Verbatim original signIdeal, searchLoop, successful-search theorem, H_msg gate/coordinates and native signature encoder. Fixed-answer reader; typed PRF/HMsg/forest frames and arbitrary fixed forest/HT outcomes. Covers failure and success for any such outcomes. The same bridge is staged against real VCVio; its full-project import is not checked by this driver.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'sign_domain':True,'verbatim_original_declarations':len(original),'official_checker':False}))
if __name__=='__main__':run()
