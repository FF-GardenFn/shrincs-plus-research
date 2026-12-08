"""Fresh Lean build of image admission/prices, changed parameter installation and retry control."""
import argparse,json,re,struct,sys,tarfile,tempfile,subprocess
from pathlib import Path
from screen import HERE,ROOT,REV,PIN,IMG,sha,N,compile_mod
from assemble import build
sys.path.insert(0,str(ROOT/'bgs37/compact190'))
import machine as parentlib
sys.path.pop(0)
def pc(i):return str(4096+4*i)+'#64'
def module(imports,body):
    return ''.join('import '+x+'\n' for x in imports)+'namespace '+N+'\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\nset_option maxRecDepth 8192\nset_option maxHeartbeats 1000000\n'+body+'\nend '+N+'\n'
def literal_images():
    out={};total=0;sz={}
    def add(k,imp,body):out[N+'.'+k]=module(imp,body)
    add('Price',['ShrincsGolf.Riscv'],'''def priced (w : BitVec 32) : Bool := match decodeInstruction w with
  | none => false
  | some i => instructionCycles i == (if (w.toNat%128==51 || w.toNat%128==59) && w.toNat/2^25==1 then 4 else 1)''')
    for role in ('keygen','sign','verify'):
        raw=(HERE/'images'/(role+'.code')).read_bytes();assert not (HERE/'images'/(role+'.data')).read_bytes();ws=struct.unpack('<%dI'%(len(raw)//4),raw)
        names=[];imports=[];sz[role]=len(raw)
        for k in range(0,len(ws),64):
            name=role+'Part'+str(k//64);names.append(name);mod=name[0].upper()+name[1:];imports.append(N+'.'+mod)
            lits=[f'0x{w:08x}#32' for w in ws[k:k+64]]
            decl=f'def {name} : List (BitVec 32) := ['+',\n'.join(','.join(lits[j:j+8]) for j in range(0,len(lits),8))+']\n'
            add(mod,[N+'.Price'],decl+f'theorem {name}_priced : {name}.all priced=true := by decide\ntheorem {name}_length : {name}.length={len(lits)} := by decide')
        groups=[];groupmods=[]
        for i in range(0,len(names),4):
            group=role+'Group'+str(i//4);mod=group[0].upper()+group[1:];pieces=names[i:i+4]
            groups.append(group);groupmods.append(N+'.'+mod)
            lens=min(256,len(ws)-64*i)
            defn=f'def {group} := '+' ++ '.join(pieces)+'\n'
            defn+=f'theorem {group}_priced : {group}.all priced=true := by simp only [{group},List.all_append,Bool.true_and,'+','.join(n+'_priced' for n in pieces)+']\n'
            defn+=f'theorem {group}_length : {group}.length={lens} := by simp only [{group},List.length_append,'+','.join(n+'_length' for n in pieces)+'] <;> decide\n'
            if len(pieces)==1:
                x=pieces[0];defn=f'def {group} := {x}\ntheorem {group}_priced : {group}.all priced=true := {x}_priced\ntheorem {group}_length : {group}.length={lens} := {x}_length\n'
            add(mod,imports[i:i+4],defn)
        names,imports=groups,groupmods
        code=role+'Code';decl=f'def {code} := '+' ++ '.join(names)+f'\ndef {role} : Image := ⟨{code},[]⟩\n'
        decl+=f'theorem {role}_prices : {role}.code.all priced=true := by simp only [{role},{code},List.all_append,Bool.true_and,'+','.join(x+'_priced' for x in names)+']\n'
        decl+=f'theorem {role}_length : {code}.length={len(ws)} := by simp only [{code},List.length_append,'+','.join(x+'_length' for x in names)+'] <;> decide\n'
        if len(names)==1:
            x=names[0]
            decl=f'def {code} := {x}\ndef {role} : Image := ⟨{code},[]⟩\ntheorem {role}_prices : {role}.code.all priced=true := {x}_priced\ntheorem {role}_length : {code}.length={len(ws)} := {x}_length\n'
        decl+=f'theorem {role}_bytes : {role}.byteSize={len(raw)} := by change 4*{code}.length+0=_; rw [{role}_length]\n'
        add(role.title(),imports,decl)
    add('Images',[N+'.'+k for k in ('Keygen','Sign','Verify')],'')
    s=(HERE/'Admission.lean').read_text()
    assert sz=={'keygen':672,'sign':6112,'verify':6360}
    out[N+'.Admission']=s
    return out
def target(role,idx):
    return module([N+'.'+role.title(),N+'.Steps'],f'''
theorem {role}_set_sum (s : MachineState) (atPC : s.pc={pc(idx)}) :
    Steps {role} s 1 1 ((s.setReg .x25 762#64).setPC (s.pc+4)) := by
  have f : fetch {role} s=some (.base (.ADDI .x25 .x0 762#12)) := by unfold fetch; rw [atPC]; rfl
  exact Steps.step f (by rfl) (Steps.refl _)
''')
def fetch_body(role,m,tr):
    names=[(m,'.ADDI .x13 .x13 4095#12'),(m+1,'.BEQ .x13 .x0 20#13'),(m+2,'.LD .x6 .x10 0#12'),(m+3,'.ADD .x6 .x6 .x14'),(m+4,'.SD .x10 .x6 0#12'),(m+5,f'.JAL .x0 {(4*(tr-m-5))%2**21}#21'),(tr,'.ECALL')]
    s=''
    for i,op in names:s+=f'theorem {role}_at{i} (s : MachineState) (p : s.pc={pc(i)}) : fetch verify s=some (.base ({op})) := by unfold fetch; rw [p]; rfl\n'
    return module([N+'.Verify'],s)
def packet(out,generated):
    out.mkdir(exist_ok=True,parents=True)
    solution="import "+N+".Admission\nimport "+N+".FtsRetry\nimport "+N+".WotsRetry\nimport "+N+".SignTarget\nimport "+N+".VerifyTarget\nnamespace ShrincsGolf.Challenge\ndef submission : ShrincsGolf.Submission := "+N+".submission\nend ShrincsGolf.Challenge\n"
    for name,src in {**generated,"Solution":solution}.items():
        f=out/(name.replace(".","/")+".lean");f.parent.mkdir(exist_ok=True,parents=True);f.write_text(src)
    claim=dict(S=2942,A=13144,C=588400,layout=dict(message=48,secret_key=0,public_key=32,signature=128))
    (out/"claim.json").write_text(json.dumps(claim)+"\n");return claim

def check(lean,dev=False,emit=None):
    ver=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in ver
    units,st,pins=parentlib.trusted()
    paths=['ShrincsGolf/Parameters.lean','ShrincsGolf/Riscv.lean','ShrincsGolf/Programs.lean','ShrincsGolf/Statements.lean','lake-manifest.json']
    shared={}
    with tarfile.open(IMG) as new,tarfile.open(parentlib.ARCHIVE) as old:
        for f in paths:
            n=parentlib.get(new,f);assert n==parentlib.get(old,f);shared[f]=sha(n)
    generated=literal_images();generated[N+'.Steps']=st.replace(parentlib.N,N)
    for role,j in [('sign',805),('verify',704)]:generated[N+'.'+role.title()+'Target']=target(role,j)
    generated[N+'.RetryCore']=(HERE/'RetryCore.lean').read_text()
    for role,m,tr in [('fts',1400,1383),('wots',1569,1553)]:
        generated[N+'.'+role.title()+'Fetch']=fetch_body(role,m,tr)
        generated[N+'.'+role.title()+'Retry']=(HERE/(role.title()+'Retry.lean')).read_text()
    facts={};hashes={};keys={}
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=ROOT/'.cache/v3w-machine-dev' if dev else Path(td);d.mkdir(exist_ok=True)
        for name,body in {**units,**generated}.items():
            checks=re.findall(r'^theorem (\w+)',body,re.M) if name in generated else []
            hashes[name]=sha(body.encode());deps=[x for x in re.findall(r'^import (\S+)',body,re.M) if x in keys]
            key=sha((ver+hashes[name]+repr(checks)+''.join(keys[x] for x in deps)).encode());keys[name]=key
            cache=d/(name+'.dev.json')
            if dev and cache.exists() and (d/(name.replace('.','/')+'.olean')).exists():
                old=json.loads(cache.read_text())
                if key==old['key']:facts.update(old['facts']);continue
            got=compile_mod(lean,d,name,body,checks) if name in generated else parentlib.compile_one(lean,d,name,body,[])
            facts.update(got)
            if dev:cache.write_text(json.dumps(dict(key=key,facts=got)))
        with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td2:
            im=Path(td2);build(im)
            for f in im.iterdir():assert f.read_bytes()==(HERE/'images'/f.name).read_bytes()
        pkt=Path(td)/'packet';claim=packet(pkt,generated)
        if emit:packet(emit,generated)
        with tarfile.open(IMG) as t:
            for rel in ('verifier/check_submission.py','verifier/promotion.py'):
                f=Path(td)/rel;f.parent.mkdir(exist_ok=True);f.write_bytes(parentlib.get(t,rel))
        policy=json.loads(subprocess.check_output([sys.executable,'-B',str(Path(td)/'verifier/check_submission.py'),str(pkt)],timeout=38,text=True))
        assert policy['ok'] and policy['claim']==claim and not policy['errors']
    return dict(source_revision=REV,local_base_revision='3589ca707eeeb4bb9dc12faa37ddd409e45d4ba4',source_policy=policy,source_policy_exit=0,certificate_exported=False,archive_sha256=PIN,riscv_sha256=parentlib.RVD,compiler=ver,command='python3 -B v3window/machine_check.py --receipt v3window/machine.json',official_checker=False,
        contract_files_checked_identical_to_projection_source=shared,module_sha256=hashes,upstream_declaration_sha256=pins,theorems=facts,
        image_manifest=json.loads((HERE/'images/manifest.json').read_text()),scope='All image bytes, Admission and price/decode; installation of changed sum 762; both concrete six-step miss-to-next-HASH paths and two-step exhausted paths with explicit entry conditions. No full certificate or end-to-end universal verification bound.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--diagnostic',action='store_true');p.add_argument('--emit',type=Path);p.add_argument('--receipt',type=Path)
    a=p.parse_args()
    if a.diagnostic and a.receipt:p.error('receipt needs a fresh native build')
    r=check(str(a.lean.resolve()),a.diagnostic,a.emit)
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(dict(theorems=len(r['theorems']),algorithm_bytes=r['image_manifest']['algorithm_bytes'],official_checker=False)))
