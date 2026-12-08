"""Check the concrete trial Reader in the source-pinned VCVio and #370 counted program."""
import argparse, json, subprocess, tarfile, tempfile
from pathlib import Path
from stopproof import N, ROOT, HERE, compile_unit, sha, get, decl
from interaction_proof import LOCK, PH, VHASH
FT="ShrincsGolfCandidate.Bgs4.Security.FiniteTable"
def run(dev=False):
    lean=ROOT/".cache/lean-mini/bin/lean";ss=ROOT/"sources"
    old=json.loads((HERE/"stopped-kernel.json").read_bytes());ver=subprocess.check_output([lean,"--version"],text=True).strip();assert old["compiler"]==ver
    lock=json.loads((ss/"PROMOTION-2888-370.json").read_bytes());arc=ss/lock["archive"];assert sha(arc.read_bytes())==old["archive_sha256"]
    with tarfile.open(arc) as t:
        o=get(t,"ShrincsGolf/Oracle.lean").decode();params=get(t,"ShrincsGolf/Parameters.lean").decode()
        fin=get(t,"Bgs4/Security/FiniteTable.lean").decode();deps={p["name"]:p["rev"] for p in json.loads(get(t,"lake-manifest.json"))["packages"]}
    assert (deps["VCVio"],deps["PolyFun"],deps["cslib"],deps["mathlib"])==("25f26bfee60d6700644eb1a69f091091948f15da","2348446013d72990237232444e656955f85f97c9","268b2bb36c7ac161f3a95f97d5946097befcfdd1","0df444a360eaa60ab8c11dca51a86af692955474")
    for filename,h in LOCK.items():assert sha((ss/(filename+".lean")).read_bytes())==h
    free,pfun,writer=((ss/(x+".lean")).read_text() for x in LOCK)
    varc=ss/"vcvio-25f26bf.tar.gz";parc=ss/"polyfun-2348446.tar.gz"
    assert sha(varc.read_bytes())==VHASH and sha(parc.read_bytes())==PH
    with tarfile.open(varc) as t:
        vs,oc,oq,qi,sim=[get(t,"VCVio/OracleComp/"+n+".lean").decode() for n in ("OracleSpec","OracleComp","OracleQuery","SimSemantics/QueryImpl/Basic","SimSemantics/SimulateQ")]
    with tarfile.open(parc) as t:poly=get(t,"PolyFun/PFunctor/Basic.lean").decode()
    orig={}
    def chunk(k,s,start,stop=None):
        i=s.index(start);v=(s[i:s.index(stop,i)] if stop else s[i:].split("\n\n",1)[0]).rstrip()+"\n"
        orig[k]=sha(v.encode());return v
    def dd(k,s):
        v=decl(s,k);orig[k]=sha(v.encode());return v
    core="import PinnedQuery\nset_option linter.checkUnivs false\nuniverse u v w uA uB uA₁ uA₂\n"
    core+=dd("OracleSpec",vs)+"attribute [implicit_reducible] OracleSpec\nnamespace OracleSpec\nvariable {ι : Type u}\n"+dd("Domain",vs)+dd("Range",vs)+chunk("ofFnSingleton",vs,"@[reducible, always_inline] def ofFn","instance")+"end OracleSpec\n"
    core+=chunk("PFunctor",pfun,"structure PFunctor where")+"namespace PFunctor\n"+chunk("PFunctor.sum",poly,"abbrev sum (P :")+chunk("FreeM",free,"inductive FreeM (P :","namespace FreeM")
    core+="namespace FreeM\nvariable {P : PFunctor.{uA,uB}} {α : Type v} {β : Type w}\n"
    for k,tag in [("pureInst","instance : Pure (P.FreeM)"),("lift","def lift (a :"),("bind","protected def bind :"),("bindInst","instance : Bind (P.FreeM)"),("map","def map (f :"),("mapInst","instance : Functor (P.FreeM)"),("monadInst","instance : Monad (P.FreeM)")]:core+=chunk("FreeM."+k,free,tag)
    core+="section\nvariable {m : Type uB → Type v} {α : Type uB}\n"+chunk("FreeM.liftM",free,"protected def liftM [Pure m]")+"end\nend FreeM\nend PFunctor\nnamespace OracleSpec\nvariable {ι : Type u}\n"
    core+="@[reducible]\n"+dd("toPFunctor",vs)+"@[reducible]\n"+dd("ofPFunctor",vs)+chunk("OracleSpec.add",vs,"instance {ι ι'} :\n    HAdd")+"end OracleSpec\n"
    core+="@[reducible]\n"+dd("OracleComp",oc)+chunk("QueryImpl",qi,"@[reducible] def QueryImpl")+dd("simulateQ",sim)
    core+="namespace OracleComp\n"+dd("evalWithAnswerFn",sim)+"end OracleComp\n"
    t='import MatchVCVFree\nuniverse u v w v₁ uA uB\nnotation "ℕ" => Nat\nnotation "Type*" => Type _\nnotation "Sort*" => Sort _\nnamespace PFunctor\nvariable (P : PFunctor.{uA,uB})\n'
    t+=dd("Obj",pfun)+chunk("PFunctor.CoeFun",pfun,"instance : CoeFun PFunctor")+"namespace FreeM\nvariable {P : PFunctor.{uA,uB}} {α : Type v}\n"
    t+=chunk("liftObj",free,"abbrev liftObj (x")+chunk("liftObjInstance",free,"instance : MonadLift P (P.FreeM)")+"end FreeM\nend PFunctor\n"
    t+="@[reducible]\n"+dd("OracleQuery",oq)+chunk("OracleQuery.mk",oq,"@[reducible] protected def OracleQuery.mk")+"namespace OracleSpec\nvariable {ι : Type u} {spec : OracleSpec.{u,v} ι}\n"
    t+=chunk("OracleSpec.query",oq,"protected def query (t :")+chunk("unifSpec",vs,"@[inline, reducible] def unifSpec")+"end OracleSpec\n"
    t+="namespace OracleComp\nvariable {ι : Type u} {spec : OracleSpec.{u,v} ι}\n@[match_pattern,reducible]\n"+dd("queryBind",oc)+dd("recOn",oc)
    t+='local notation "query" => OracleSpec.query\n@[elab_as_elim]\n'+chunk("construct",oc,"protected def construct {α}")+"end OracleComp\nnamespace ShrincsGolf\nopen OracleSpec\n"
    t+="".join(dd(n,o) for n in ["HashSpec","Hash","World","hashCost"])+"end ShrincsGolf\nnamespace "+FT+"\nopen ShrincsGolf OracleSpec OracleComp\n"
    t+=dd("count",fin)+dd("calls",fin)+"end "+FT+"\n"
    src="import Init\nnamespace ShrincsGolf\n"+decl(params,"Bytes")+"\n"+decl(o,"Query")+"\nend ShrincsGolf\n"
    def build(d):
        mods={}
        for name,body in [("PinnedQuery",src),(N+".Stopped",(HERE/"Stopped.lean").read_text()),("MatchVCVFree",core),(FT,t)]:
            # Every receipt is rebuilt in an empty directory. Development also
            # rebuilds projected sources so a changed dependency cannot be hidden.
            mods[name]=compile_unit(lean,d,name,body,ns=N)[0]
        assert mods["PinnedQuery"]==old["modules_sha256"]["PinnedQuery"] and mods[N+".Stopped"]==old["modules_sha256"]["Stopped"]
        mods["CountedReader"],axs=compile_unit(lean,d,N+".CountedReader",(HERE/"CountedReader.lean").read_text(),ns=N)
        return mods,axs
    if dev:
        d=ROOT/".cache/match15-vcvdev";d.mkdir(exist_ok=True);mods,axs=build(d)
    else:
        with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:mods,axs=build(Path(td))
    return dict(command="python3 -B match15/countreader.py",source_sha256={k:sha((HERE/k).read_bytes()) for k in ("Stopped.lean","CountedReader.lean","countreader.py","stopped-kernel.json")},compiler=ver,parent=lock["promoted"],signed_image_revision=old["signed_image_revision"],parent_archive_sha256=old["archive_sha256"],dependencies={k:deps[k] for k in ("VCVio","PolyFun","cslib","mathlib")},pinned_source_sha256=dict(LOCK,VCVio=VHASH,PolyFun=PH),pinned_declarations_sha256=orig,modules_sha256=mods,checked_declarations=axs,full_vcvio_build=False,official_checker=False,official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");p.add_argument("--dev",action="store_true");a=p.parse_args();assert not(a.dev and a.record)
    r=run(a.dev);out=HERE/"counted-reader-kernel.json"
    if a.record:out.write_text(json.dumps(r,indent=2)+"\n")
    elif not a.dev:assert r==json.loads(out.read_bytes())
    print(len(r["checked_declarations"]),"counted VCVio reader declarations checked")
