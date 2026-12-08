"""Check the real dependent signing-log representation and challenge predicates in the pinned kernel."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
from images import ROOT,LOCAL,ARCH,PIN
from source import sha,get,decl
VHASH='81e0c525e833cf4a5688ba93ee9647a22bf83aa75af8600ef30c6f72f2e958ec'
N='ShrincsGolfCandidate.WctCompact'
def build():
    vp=ROOT/'sources/vcvio-25f26bf.tar.gz';assert sha(vp.read_bytes())==VHASH and sha(ARCH.read_bytes())==PIN
    with tarfile.open(vp) as v,tarfile.open(ARCH) as t:
        vs=get(v,'VCVio/OracleComp/OracleSpec.lean').decode();ts=get(v,'VCVio/OracleComp/QueryTracking/Structures.lean').decode()
        ps=get(t,'ShrincsGolf/Parameters.lean').decode();ss=get(t,'ShrincsGolf/Security.lean').decode()
        assert '25f26bfee60d6700644eb1a69f091091948f15da' in get(t,'lake-manifest.json').decode()
    def section(text,start,end):
        i=text.index(start);return text[i:text.index(end,i)].rstrip()+'\n'
    parts={'OracleSpec':decl(vs,'OracleSpec'),'Domain':decl(vs,'Domain'),'Range':decl(vs,'Range'),
      'ofFn and singletonSpec':section(vs,'@[reducible, always_inline] def ofFn','instance'),
      'QueryLog':section(ts,'@[reducible] def QueryLog','namespace QueryLog'),
      'SigningSpec':decl(ss,'SigningSpec'),'SigningLog':decl(ss,'SigningLog'),'Contains':decl(ss,'Contains'),'WithinLifetime':decl(ss,'WithinLifetime')}
    for n in ('Message','PublicKey','SecretKey','Sizes','LIFETIME'):parts[n]=decl(ps,n)
    parts['Forgery']=decl(ss,'Forgery')
    ms='import ShrincsGolf.Parameters\nuniverse u v\n'+parts['OracleSpec']+'attribute [implicit_reducible] OracleSpec\nnamespace OracleSpec\nvariable {ι : Type u}\n'
    for n in ('Domain','Range','ofFn and singletonSpec','QueryLog'):ms+=parts[n]
    ms+='end OracleSpec\nnamespace ShrincsGolf\nopen OracleSpec\n'
    for n in ('Message','PublicKey','SecretKey','Sizes','LIFETIME','SigningSpec','SigningLog','Forgery'):ms+=parts[n]
    ms+='namespace SigningLog\nvariable {sizes : Sizes}\n'+parts['WithinLifetime']+parts['Contains']+'end SigningLog\nend ShrincsGolf\n'
    return ms,{k:sha(v.encode()) for k,v in parts.items()}
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--receipt',type=Path);pa.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');a=pa.parse_args()
    code,parts=build();lean=str(a.lean.resolve());cache=ROOT/'.cache/wct-wire-proof';assert (cache/'ShrincsGolfCandidate/WctCompact/Wire.olean').is_file(),'Run wct/prove.py first'
    env=dict(os.environ,LEAN_PATH=str(cache));facts={};files={}
    for mod,body,record in [('ShrincsGolf.Security',code,False),(N+'.Logs',(LOCAL/'Logs.lean').read_text(),True)]:
        files[mod]=sha(body.encode());names=re.findall(r'^theorem (\w+)',body,re.M) if record else []
        txt=body+'\nset_option format.width 260\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names)
        f=cache/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(txt)
        r=subprocess.run([lean,'-j','1','-M','500','-R',str(cache),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=15)
        if r.returncode or r.stderr or 'warning:' in r.stdout:raise RuntimeError(r.stdout+r.stderr)
        for n in names:
            l=next(k for k in r.stdout.splitlines() if "'"+N+'.'+n+"'" in k)
            av=l.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in l else [];assert set(av)<={'propext','Quot.sound','Classical.choice'};facts[n]=av
    r={'official_checker':False,'full_vcvio_build':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'vcvio_archive_sha256':VHASH,
       'declaration_sha256':parts,'module_sha256':files,'theorems':facts,'scope':'Exact VCVio dependent QueryLog, organizer SigningSpec, SigningLog.Contains and WithinLifetime. Any transcript (failed and repeated requests included), append, log length, unconditional freshness implication, and bidirectionality on domain logs. Does not prove adaptive simulation or the probability bound.'}
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'native_log_facts':len(facts),'verbatim_source_items':len(parts),'official_checker':False}))
if __name__=='__main__':main()
