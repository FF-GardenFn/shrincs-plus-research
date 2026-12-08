"""Typecheck the adaptive interaction on VCVio's own FreeM, simulateQ, WriterT and signing logs."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
from log_proof import VHASH,N
PH='9bf868fda0b5cd44e6a119da47aaaa286a294827ace0dd64281c2b3e8649a86c'
LOCK={'cslib-free-268b2bb':'d8d69797045dee264ece907af0ba6111b4cc7f20588d759c0db970e28f80c4b9','mathlib-pfunctor-0df444a':'638d68371afe6b1e9491e80f24ac7e68c789a051e48e38dceb3893cf91bc56f7','mathlib-writer-0df444a':'26be80f43486615946f4753b88aff9c481b3a990dcbe31ef1ae188e784e19f49'}
def make():
    ss=ROOT/'sources';src={}
    for n,h in LOCK.items():
        d=(ss/(n+'.lean')).read_bytes();assert sha(d)==h;src[n]=d.decode()
    assert sha((ss/'polyfun-2348446.tar.gz').read_bytes())==PH and sha((ss/'vcvio-25f26bf.tar.gz').read_bytes())==VHASH and sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:manifest=get(t,'lake-manifest.json').decode()
    for v in ('2348446013d72990237232444e656955f85f97c9','268b2bb36c7ac161f3a95f97d5946097befcfdd1','0df444a360eaa60ab8c11dca51a86af692955474'):assert v in manifest
    with tarfile.open(ss/'polyfun-2348446.tar.gz') as t:poly=get(t,'PolyFun/PFunctor/Basic.lean').decode()
    with tarfile.open(ss/'vcvio-25f26bf.tar.gz') as t:
        vs=get(t,'VCVio/OracleComp/OracleSpec.lean').decode();oc=get(t,'VCVio/OracleComp/OracleComp.lean').decode()
        sim=get(t,'VCVio/OracleComp/SimSemantics/SimulateQ.lean').decode();qi=get(t,'VCVio/OracleComp/SimSemantics/QueryImpl/Basic.lean').decode()
    free,pfun,writer=(src[n] for n in LOCK);parts={}
    def block(n,raw,begin,stop=None):
        i=raw.index(begin);chunk=raw[i:raw.index(stop,i)] if stop else raw[i:].split('\n\n',1)[0]
        x=chunk.rstrip()+'\n';parts[n]=sha(x.encode());return x
    a='import '+N+'.Logs\nset_option linter.checkUnivs false\nuniverse u v w uA uB uA₁ uA₂\n'
    a+=block('PFunctor',pfun,'structure PFunctor where')
    a+='namespace PFunctor\n'+block('sum',poly,'abbrev sum (P :')
    a+=block('FreeM',free,'inductive FreeM (P :','namespace FreeM')
    a+='namespace FreeM\nvariable {P : PFunctor.{uA,uB}} {α : Type v} {β : Type w}\n'
    a+=block('FreeM.pure',free,'instance : Pure (P.FreeM)')+block('FreeM.lift',free,'def lift (a :')
    a+=block('FreeM.bind',free,'protected def bind :')+block('FreeM.bindInst',free,'instance : Bind (P.FreeM)')
    a+=block('FreeM.map',free,'def map (f :')+block('FreeM.mapInst',free,'instance : Functor (P.FreeM)')
    a+=block('FreeM.monadInst',free,'instance : Monad (P.FreeM)')+block('FreeM.induction',free,'protected theorem induction {motive')
    a+='section\nvariable {m : Type uB → Type v} {α : Type uB}\n'+block('FreeM.liftM',free,'protected def liftM [Pure m]')+'end\nend FreeM\nend PFunctor\nnamespace OracleSpec\nvariable {ι : Type u}\n'
    a+='@[reducible]\n'+block('toPFunctor',vs,'def toPFunctor (spec')+'@[reducible]\n'+block('ofPFunctor',vs,'def ofPFunctor (P')
    a+=block('OracleSpec.add',vs,"instance {ι ι'} :\n    HAdd")+'end OracleSpec\n'
    a+='@[reducible]\n'+block('OracleComp',oc,'def OracleComp {ι')
    a+=block('QueryImpl',qi,'@[reducible] def QueryImpl')+block('simulateQ',sim,'def simulateQ {ι')
    a+=block('WriterT',writer,'def WriterT (ω')+'namespace WriterT\nvariable {ω α β : Type u} {M : Type u → Type v}\n'
    a+=block('WriterT.mk',writer,'protected def mk {ω','@[inline]')+block('WriterT.run',writer,'protected def run {ω')
    a+='variable [Monad M]\n@[reducible]\n'+block('WriterT.monad',writer,'def monad (empty')+block('WriterT.listInst',writer,'instance [EmptyCollection ω] [Append ω] : Monad (WriterT', 'instance [EmptyCollection ω] : MonadLift')
    a+='end WriterT\n'
    return a,parts
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args()
    lean=str(a.lean.resolve());cache=ROOT/'.cache/wct-wire-proof';env=dict(os.environ,LEAN_PATH=str(cache));assert (cache/(N.replace('.','/')+'/Logs.olean')).is_file(),'Run wct/log_proof.py first'
    core,parts=make();modules={};facts={}
    for mod,body,source in [('NativeFree',core,None),(N+'.Interaction','import NativeFree\n'+(LOCAL/'Interaction.lean').read_text(),LOCAL/'Interaction.lean'),(N+'.GameCore',(LOCAL/'GameCore.lean').read_text(),LOCAL/'GameCore.lean')]:
        names=re.findall(r'^theorem (\w+)',body,re.M) if source else [];modules[mod]=sha(body.encode())
        f=cache/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(body+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+name+'\n' for name in names))
        r=subprocess.run([lean,'-j','1','-M','500','-R',str(cache),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=22)
        if r.returncode or r.stderr or 'warning:' in r.stdout:raise RuntimeError(r.stdout+r.stderr)
        for n in names:
            line=next(i for i in r.stdout.splitlines() if "'"+N+'.'+n+"'" in i);ax=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else [];assert set(ax)<={'propext','Quot.sound','Classical.choice'};facts[n]=ax
    r={'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'official_checker':False,'full_vcvio_build':False,
       'sources_sha256':dict(LOCK,PolyFun=PH,VCVio=VHASH),'original_items_sha256':parts,'projected_modules_sha256':modules,'theorems':facts,'scope':'Actual Cslib PFunctor.FreeM, VCVio OracleComp, simulateQ and specification sum, actual Mathlib list WriterT monad, actual signing-log predicates. Forwarding equality for arbitrary adaptive finite clients and lawful base monads under the displayed handler equations. This does not itself certify the organizer probability experiment or full machine programs.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'native_adaptive_facts':len(facts),'original_source_items':len(parts),'official_checker':False}))
if __name__=='__main__':main()
