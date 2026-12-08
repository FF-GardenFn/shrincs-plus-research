"""Check the concrete organizer game in the native kernel; distinguish probability-library scope."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
from interaction_proof import N,LOCK,VHASH
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');pa.add_argument('--receipt',type=Path);a=pa.parse_args()
    lean=str(a.lean.resolve());c=ROOT/'.cache/wct-wire-proof';env=dict(os.environ,LEAN_PATH=str(c));prior=json.loads((LOCAL/'evidence/counted.json').read_text())
    assert (c/(N.replace('.','/')+'/Counted.olean')).is_file() and sha((LOCAL/'Counted.lean').read_bytes())==prior['modules_sha256'][N+'.Counted']
    assert sha(ARCH.read_bytes())==PIN and sha((ROOT/'sources/vcvio-25f26bf.tar.gz').read_bytes())==VHASH
    with tarfile.open(ARCH) as t:
        ft=get(t,'Wct5/Security/FiniteTable.lean').decode();pr=get(t,'ShrincsGolf/Programs.lean').decode();ps=get(t,'ShrincsGolf/Parameters.lean').decode();sec=get(t,'ShrincsGolf/Security.lean').decode()
    with tarfile.open(ROOT/'sources/vcvio-25f26bf.tar.gz') as t:
        b,ad,lg=[get(t,'VCVio/OracleComp/'+s+'.lean').decode() for s in ('SimSemantics/QueryImpl/Basic','SimSemantics/Append','QueryTracking/LoggingOracle')]
    def pin(n):
        x=(ROOT/'sources'/(n+'.lean')).read_bytes();assert sha(x)==LOCK[n];return x.decode()
    fr=pin('cslib-free-268b2bb');wr=pin('mathlib-writer-0df444a');items={};modules={};facts={}
    def block(n,s,k):
        i=s.index(k);v=s[i:].split('\n\n',1)[0].rstrip()+'\n';items[n]=sha(v.encode());return v
    def dd(s,n):
        v=decl(s,n);items[n]=sha(v.encode());return v
    t='import '+N+'.Counted\nuniverse u v w uA uB\nnamespace PFunctor.FreeM\nvariable {P : PFunctor.{uA,uB}} {α β γ : Type v}\nattribute [induction_eliminator] PFunctor.FreeM.induction\n'
    for n,k in [('bind_assoc','protected theorem bind_assoc'),('pure_bind','lemma pure_bind '),('bind_pure_comp','lemma bind_pure_comp '),('id_map','theorem id_map '),('LawfulMonad','instance : LawfulMonad (P.FreeM)')]:t+=block(n,fr,k).replace('lemma ','theorem ',1)
    t+='end PFunctor.FreeM\nnamespace WriterT\nvariable {ω α : Type u} {M : Type u → Type v}\n'+block('WriterT.ext',wr,'protected theorem ext ')+ 'variable [Monad M]\n@[instance_reducible]\n'+block('WriterT.liftTell',wr,'protected def liftTell')+'instance [EmptyCollection ω] : MonadLift M (WriterT ω M) := WriterT.liftTell ∅\nend WriterT\n'
    t+='namespace QueryImpl\nlocal notation "query" => OracleSpec.query\nvariable {ι : Type u}\n'+dd(b,'ofLift')+'variable {I J : Type u} {spec₁ : OracleSpec.{u,u} I} {spec₂ : OracleSpec.{u,u} J} {m : Type u → Type v}\n'+block('QueryImpl.add',ad,'protected def add ')+block('QueryImpl.HAdd',ad,'instance : HAdd (QueryImpl')+'end QueryImpl\n'
    # For this projection use the proved public normal form of VCVio's withLogging. The
    # real overlay imports that definition and its original run_withLogging_apply theorem.
    block('run_withLogging_apply',lg,'lemma run_withLogging_apply')
    t+=r'''
namespace QueryImpl
open OracleSpec
variable {I : Type} {spec : OracleSpec.{0,0} I} {m : Type → Type} [Monad m]
def withLogging (so : QueryImpl spec m) : QueryImpl spec (WriterT (QueryLog spec) m) := fun t =>
  WriterT.mk (so t >>= fun u => pure (u, [⟨t,u⟩]))
theorem run_withLogging_apply (so : QueryImpl spec m) (t : spec.Domain) :
    (withLogging so t).run = (so t >>= fun u => (pure (u,[⟨t,u⟩]) : m (spec.Range t × QueryLog spec))) := rfl
end QueryImpl
open OracleSpec
abbrev ProbComp := OracleComp unifSpec
class NativeDraw where sampler : ProbComp ShrincsGolf.SecretKey
notation "$ᵗ " a:arg => (NativeDraw.sampler : ProbComp a)
namespace ShrincsGolf
-- Explicit injections into the genuine sum World: no draw or hash answers are supplied here.
def hashHandler (q : Query) : OracleComp World (HashSpec.Range q) :=
  liftM (World.query (.inr q))
def coinHandler (q : Nat) : OracleComp World (unifSpec.Range q) :=
  liftM (World.query (.inl q))
instance : MonadLift (OracleComp HashSpec) (OracleComp World) where monadLift p := simulateQ hashHandler p
instance : MonadLift ProbComp (OracleComp World) where monadLift p := simulateQ coinHandler p
theorem native_sim_bind {I : Type} {w : OracleSpec.{0,0} I} (H : QueryImpl w (OracleComp World)) {α β : Type}
    (p : OracleComp w α) (f : α → OracleComp w β) :
    simulateQ H (p >>= f) = (simulateQ H p >>= fun v => simulateQ H (f v)) := by
  induction p using PFunctor.FreeM.induction with
  | pure x => exact (pure_bind _ _).symm
  | lift_bind q next ih =>
    change (H q >>= fun v => simulateQ H (next v >>= f)) = ((H q >>= fun v => simulateQ H (next v)) >>= _)
    rw [bind_assoc]
    exact congrArg (fun k => H q >>= k) (funext ih)
instance : LawfulMonadLift (OracleComp HashSpec) (OracleComp World) where
  monadLift_pure _ := rfl
  monadLift_bind p f := native_sim_bind _ p f
'''
    t+=dd(ps,'Program')+dd(pr,'Input')+dd(pr,'Output')+dd(sec,'Adversary')+'end ShrincsGolf\nnamespace ShrincsGolfCandidate.Wct5.Security.FiniteTable\nopen ShrincsGolf OracleSpec\nnoncomputable section\nattribute [local instance] Classical.propDecidable\nvariable [NativeDraw]\n'
    for n in ('Programs','signingOracle','interact','checkForgery','game','signingOracle_run'):t+=('omit [NativeDraw] in\n' if n=='signingOracle_run' else '')+dd(ft,n)
    t+='end\nend ShrincsGolfCandidate.Wct5.Security.FiniteTable\n'
    src=(LOCAL/'Organizer.lean').read_text();pre=src.split('/-- Relabeling a terminal answer',1)[0]
    op='import NativeOrganizer\nimport '+N+'.Probability\nnamespace '+N+'\nopen ShrincsGolf OracleSpec OracleComp ShrincsGolfCandidate.Wct5.Security.FiniteTable\nvariable [NativeDraw]\n'+pre[pre.index('noncomputable def compactOf'):].replace('theorem official_handlers','omit [NativeDraw] in\ntheorem official_handlers')+'end '+N+'\n'
    for mod,txt,record in [('NativeOrganizer',t,False),(N+'.OrganizerGame',op,True)]:
        names=re.findall(r'^theorem (\w+)',txt,re.M) if record else [];modules[mod]=sha(txt.encode());f=c/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True)
        f.write_text(txt+'\nset_option format.width 300\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names))
        r=subprocess.run([lean,'-j','1','-M','520','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,text=True,capture_output=True,timeout=30)
        if r.returncode or r.stderr or 'warning:' in r.stdout:raise RuntimeError(r.stdout+r.stderr)
        for n in names:
            l=next(k for k in r.stdout.splitlines() if "'"+N+'.'+n+"'" in k);axs=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(axs)<={'propext','Classical.choice','Quot.sound'};facts[n]=axs
    out={'compiler':prior['compiler'],'official_checker':False,'original_items_sha256':items,'modules_sha256':modules,'checked_fragment_sha256':sha(pre.encode()),'theorems':facts,'scope':'Organizer Programs, signingOracle, interact, checkForgery, game, signingOracle_run and input/output/adversary declarations verbatim. Local projection uses genuine FreeM for coins and hashes, specialized sum injections, the proved VCVio withLogging run normal form and an arbitrary identical secret-draw program in both games. Proof applies to every such draw. The no-loss event inequality holds for every shared cache handler and every event functional with map and monotonicity. The SPMF/ENNReal instantiation and machine-to-program joins are separate.'}
    if a.receipt:a.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'official_game_facts_native':len(facts),'official_checker':False}))
if __name__=='__main__':main()
