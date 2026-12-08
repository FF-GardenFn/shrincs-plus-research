"""Bind the arithmetic loop to the literal SeedStream verifier. Fresh receipts never reuse objects."""
import argparse,hashlib,json,os,re,struct,subprocess,sys,tarfile,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent;N='ShrincsGolfCandidate.SeedStream'
sys.path.insert(0,str(ROOT/'bgs37/compact190'))
import machine as model
sys.path.pop(0)
def sha(b):return hashlib.sha256(b).hexdigest()
def unit(imports,body):return ''.join('import '+x+'\n' for x in imports)+'namespace '+N+'\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\n'+body+'\nend '+N+'\n'
def pc(i):return str(4096+4*i)+'#64'
def inputs():
    source,steps,pins=model.trusted()
    lock=json.loads((ROOT/'sources/PROMOTION-2935.json').read_text());ar=ROOT/'sources'/lock['archive'];assert sha(ar.read_bytes())==lock['archive_sha256']
    with tarfile.open(ar) as latest,tarfile.open(model.ARCHIVE) as original:
        files=['ShrincsGolf/Parameters.lean','ShrincsGolf/Riscv.lean','ShrincsGolf/Programs.lean','ShrincsGolf/Statements.lean','lake-manifest.json']
        contract={k:sha(model.get(latest,k)) for k in files}
        assert all(sha(model.get(original,k))==v for k,v in contract.items())
    data={};meta=json.loads((HERE/'images/manifest.json').read_text())
    price='def priced (w : BitVec 32) : Bool := match decodeInstruction w with\n  | none => false\n  | some i => instructionCycles i == (if (w.toNat%128==51 || w.toNat%128==59) && w.toNat/2^25==1 then 4 else 1)\n'
    data[N+'.Price']=unit(['ShrincsGolf.Riscv'],price)
    for role in ('keygen','sign','verify'):
        raw=(HERE/'images'/(role+'.code')).read_bytes();assert sha(raw)==meta['images'][role]['sha256'] and not (HERE/'images'/(role+'.data')).read_bytes()
        ws=struct.unpack('<%dI'%(len(raw)//4),raw);vs=[];gs=[]
        for i in range(0,len(ws),64):
            a=ws[i:i+64];n=role+'Part'+str(i//64);vs.append(n);m=N+'.'+n[0].upper()+n[1:];gs.append(m)
            decl=f'def {n} : List (BitVec 32) := ['+','.join(f'0x{v:08x}#32' for v in a)+']\n'
            data[m]=unit([N+'.Price'],decl+f'theorem {n}_ok : {n}.all priced=true := by decide\ntheorem {n}_len : {n}.length={len(a)} := by decide\n')
        names=[];deps=[]
        for i in range(0,len(vs),4):
            group=role+'Group'+str(i//4);parts=vs[i:i+4];m=N+'.'+group[0].upper()+group[1:]
            body=f'def {group} := '+' ++ '.join(parts)+'\n'
            if len(parts)>1:
                body+=f'theorem {group}_ok : {group}.all priced=true := by simp only [{group},List.all_append,Bool.true_and,'+','.join(x+'_ok' for x in parts)+']\n'
                body+=f'theorem {group}_len : {group}.length={min(256,len(ws)-64*i)} := by simp only [{group},List.length_append,'+','.join(x+'_len' for x in parts)+'] <;> decide\n'
            else:
                body+=f'theorem {group}_ok : {group}.all priced=true := {parts[0]}_ok\ntheorem {group}_len : {group}.length={min(256,len(ws)-64*i)} := {parts[0]}_len\n'
            data[m]=unit(gs[i:i+4],body);names.append(group);deps.append(m)
        vs,gs=names,deps
        body=f'def {role}Raw := '+' ++ '.join(vs)+f'\ndef {role} : Image := ⟨{role}Raw,[]⟩\n'
        body+=f'theorem {role}_prices : {role}.code.all priced=true := by simp only [{role},{role}Raw,List.all_append,Bool.true_and,'+','.join(n+'_ok' for n in vs)+']\n'
        body+=f'theorem {role}_len : {role}Raw.length={len(ws)} := by simp only [{role}Raw,List.length_append,'+','.join(n+'_len' for n in vs)+'] <;> decide\n'
        body+=f'theorem {role}_bytes : {role}.byteSize={len(raw)} := by change 4*{role}Raw.length+0=_; rw [{role}_len]\n'
        data[N+'.'+role.title()]=unit(gs,body)
    data[N+'.Images']=unit([N+'.'+r for r in ('Keygen','Sign','Verify')],'')
    data[N+'.Admission']=(HERE/'Admission.lean').read_text()
    data[N+'.Steps']=steps.replace(model.N,N)
    ops=('REMU .x9 .x6 .x16','ADD .x8 .x8 .x9','DIVU .x6 .x6 .x16','REMU .x9 .x7 .x16','ADD .x8 .x8 .x9','DIVU .x7 .x7 .x16','OR .x9 .x6 .x7','BNE .x9 .x0 8164#13','BNE .x8 .x17 8#13','JAL .x0 28#21')
    fetch=''
    for i,op in enumerate(ops,1674):
        fetch+=f'theorem digit_fetch_{i} (s : MachineState) (h : s.pc={pc(i)}) : fetch verify s=some (.base (.{op})) := by unfold fetch; rw [h]; rfl\n'
    data[N+'.DigitFetch']=unit([N+'.Verify'],fetch)
    data[N+'.DigitStep']=(HERE/'DigitStep.lean').read_text()
    data[N+'.DigitLoop']=(HERE/'DigitLoop.lean').read_text()
    return source,data,contract,pins,lock,meta
def check(lean,dev):
    ver=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in ver
    base,units,contract,pins,lock,meta=inputs();facts={};hashes={};keys={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=ROOT/'.cache/ss-digits-work' if dev else Path(td);d.mkdir(exist_ok=True)
        for m,src in (base|units).items():
            names=re.findall(r'^theorem (\w+)',src,re.M) if m in units else []
            file=d/(m.replace('.','/')+'.lean');file.parent.mkdir(parents=True,exist_ok=True)
            full=src+'\nset_option format.width 800\n'+''.join('#print axioms '+N+'.'+n+'\n' for n in names);hashes[m]=sha(full.encode())
            ds=[p for p in re.findall(r'^(?:(?:public|meta|private|all) )*import (\S+)',src,re.M) if p in keys];k=sha((ver+hashes[m]+''.join(keys[p] for p in ds)).encode());keys[m]=k
            cache=file.with_suffix('.json');obj=file.with_suffix('.olean')
            if dev and obj.is_file() and cache.is_file() and (prior:=json.loads(cache.read_text()))['key']==k:facts.update(prior['facts']);continue
            file.write_text(full);cmd=[lean,'-j1','-M540','-R',str(d),'-o',str(obj),str(file)]
            out=subprocess.run(cmd,capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(d)),timeout=38)
            if out.returncode or out.stderr or ('warning:' in out.stdout and not m.startswith('RiscvZkvm.')):raise RuntimeError(m+'\n'+(out.stdout+out.stderr).replace(str(d)+'/','')[:5000])
            got={}
            for n in names:
                matches=re.findall(re.escape("'"+N+'.'+n+"'")+r' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',out.stdout);assert len(matches)==1
                a=[u.strip() for u in matches[0].split(',') if u];assert set(a)<={'propext','Quot.sound','Classical.choice'};got[n]=a
            facts.update(got)
            if dev:cache.write_text(json.dumps({'key':k,'facts':got}))
    return dict(command='python3 -B seedstream/digit_machine.py --receipt seedstream/machine.json',local_image_revision='4a5591c499646044200ab44757e1cdd4b39e043f',upstream_contract_revision=lock['promoted'],contract_archive_sha256=lock['archive_sha256'],pinned_rv_semantics_sha256=model.RVD,compiler=ver,image_manifest=meta,source_digests={n:sha((HERE/n).read_bytes()) for n in ('digit_machine.py','DigitStep.lean','DigitLoop.lean','Admission.lean','build_rv.py')},contract_files=contract,projected_declarations=pins,module_sha256=hashes,theorems=facts,official_checker=False,scope='Concrete image admission and instruction prices, digit-loop transitions and bounded traversal under the explicit register and range hypotheses. Not a full cycle bound, security reduction or official checker receipt.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--development',action='store_true');p.add_argument('--receipt',type=Path);p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');a=p.parse_args()
    if a.development and a.receipt:p.error('fresh build required for a receipt')
    r=check(str(a.lean.resolve()),a.development)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(len(r['theorems']),'theorems,',len(r['module_sha256']),'modules; no official score')
