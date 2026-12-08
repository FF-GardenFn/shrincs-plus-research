"""Use the actual promoted ParsedSig, raw encoder and its two exact counter-field proof fragments."""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import ROOT,HERE,AR,sha
sys.path.append(str(ROOT/'wct'));from source import decl,get
N='ShrincsGolfCandidate.CounterRank';W='ShrincsGolfCandidate.Wct5'
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();lean=str(a.lean.resolve())
    c=ROOT/'.cache/rank42-fields';c.mkdir(exist_ok=True);prior=ROOT/'.cache/rank42-lean';ns=c/(N.replace('.','/'));ns.mkdir(parents=True,exist_ok=True);rr=ns/'Rank.olean'
    if not rr.exists():rr.symlink_to(prior/(N.replace('.','/')+'/Rank.olean'))
    env=dict(os.environ,LEAN_PATH=str(c));parts={};mods={};facts={}
    def dd(s,names):
        v=''
        for n in names.split():x=decl(s,n);v+=x;parts[n]=sha(x.encode())
        return v
    with tarfile.open(AR)as t:
        pa=get(t,'ShrincsGolf/Parameters.lean').decode();pr=get(t,'Wct5/Params.lean').decode();co=get(t,'Wct5/Codebook.lean').decode();sc=get(t,'Wct5/Scheme.lean').decode()
    buf='import '+N+'.Rank\nnamespace ShrincsGolf\n'+dd(pa,'Byte Bytes')+'end ShrincsGolf\nnamespace '+W+'\nopen ShrincsGolf\n'+dd(pr,'S_BYTES TOTAL_NODES OFF_NODES OFF_HI OFF_CTR_FTS_BIT OFF_CTR_HT D_LAYERS M_FTS M_WOTS Node nodeLo nodeHi')+'end '+W+'\nnamespace '+W+'.Codebook\n'+dd(co,'bitVecOfFn getLsbD_bitVecOfFn')+'end '+W+'.Codebook\nnoncomputable section\nnamespace '+W+'.Scheme\nopen ShrincsGolf '+W+' '+W+'.Codebook\nlocal instance {k n : Nat} : DecidableEq (Fin k → BitVec n) := Classical.typeDecidableEq _\n'
    buf+=dd(sc,'ParsedSig sigBit encodeSig getLsbD_encodeSig')
    a0=sc.index('  have hfts :');b0=sc.index('  cases p\n',a0);sub=sc[a0:b0]
    buf+='theorem native_original_fields (p : ParsedSig) : (encodeSig p).extractLsb\' 27476 28=p.ctrFts ∧ ∀ l : Fin D_LAYERS, (encodeSig p).extractLsb\' (8*(OFF_CTR_HT+3*l.val)) 24=p.ctrsHt l := by\n'+sub+'  exact ⟨hfts,fun l => congrFun hht l⟩\nend '+W+'.Scheme\n';parts['two original field proof fragments']=sha(sub.encode())
    src=(HERE/'Fields.lean').read_text();src=src.replace('import ShrincsGolfCandidate.Wct5.Scheme','import NativeRankFields');i=src.index('  have hd := decodeSig_encodeSig');j=src.index('\ntheorem raw_fits',i);src=src[:i]+'  exact native_original_fields p\n'+src[j:]
    for mod,s,qual,names in [('NativeRankFields',buf,W+'.Scheme',['native_original_fields']),(N+'.Fields',src,N,re.findall(r'^theorem (\w+)',src,re.M))]:
        f=c/(mod.replace('.','/')+'.lean');f.write_text(s+'\nset_option format.width 300\n'+''.join('#print axioms '+qual+'.'+k+'\n'for k in names));mods[mod]=sha(s.encode())
        v=subprocess.run([lean,'-j','1','-M','550','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],capture_output=True,text=True,env=env,timeout=30)
        if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        for k in names:
            row=next(x for x in v.stdout.splitlines()if "'"+qual+'.'+k+"'"in x);axs=row.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in row else [];assert set(axs)<={'propext','Quot.sound','Classical.choice'};facts[k]=axs
    v={'official_checker':False,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),'source_sha256':sha((HERE/'Fields.lean').read_bytes()),'original_declarations_sha256':parts,'modules_sha256':mods,'theorems':facts,'scope':'Actual 3,453-byte promoted encoding. Each original FTS and HT counter slice, every independent 20-bit split, and positive eligibility for packing whenever the six counters are below their shorter limits. Uses the original bit-by-bit field proof fragments without taking a decoder correctness axiom.'}
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'native_encoded_facts':len(facts),'official_checker':False}))
if __name__=='__main__':main()
