"""Native image-size, exact word equality and unit-cost dispatch checks using the pinned decoder."""
import argparse,json,os,re,subprocess,tarfile
from pathlib import Path
import overlay
from images import ARCH,PIN,ROOT,LOCAL
from source import get,decl,sha
NS=overlay.NS;OR=overlay.OR;RV=ROOT/'sources/riscv-4634e41.tar.gz';RVPIN='6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06'
def build(lean,include_semantics=False):
    cache=ROOT/'.cache/wct-machine-proof';cache.mkdir(parents=True,exist_ok=True);env=dict(os.environ,LEAN_PATH=str(cache))
    version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2e0a3' in version and sha(RV.read_bytes())==RVPIN and sha(ARCH.read_bytes())==PIN
    compiled={};axioms={};source={}
    def compile(mod,src,claims=[],allow_upstream_warnings=False):
        nm=cache/(mod.replace('.','/')+'.lean');nm.parent.mkdir(parents=True,exist_ok=True);compiled[mod]=sha(src.encode())
        tail=('\nset_option format.width 260\n'+''.join('#print axioms '+NS+'.'+x+'\n' for x in claims)) if claims else ''
        nm.write_text(src+tail)
        p=subprocess.run([lean,'-j','1','-M','650','-R',str(cache),'-o',str(nm.with_suffix('.olean')),str(nm)],env=env,text=True,capture_output=True,timeout=55)
        if p.returncode or p.stderr or ('warning:' in p.stdout and not allow_upstream_warnings):raise RuntimeError(p.stdout+p.stderr)
        for x in claims:
            line=next(l for l in p.stdout.splitlines() if "'"+NS+'.'+x+"' " in l)
            dep=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else []
            assert set(dep)<={'Classical.choice','propext','Quot.sound'};axioms[x]=dep
    with tarfile.open(RV) as t:
        def dependency(n):
            if n in compiled:return
            s=get(t,n.replace('.','/')+'.lean').decode()
            for k in re.findall(r'^(?:public |meta |public meta )?import (RiscvZkvm[.\w]+)',s,re.M):dependency(k)
            compile(n,s,allow_upstream_warnings=True)
        dependency('RiscvZkvm.Interpreter.Decode')
        if include_semantics:
            # Compile original executable declarations, without unrelated accelerator KAT proofs.
            # No stub opcodes: the complete execInstrBr, including its CSR arm, is preserved.
            def extracted(path,names):
                raw=get(t,'RiscvZkvm/Rv64/'+path+'.lean').decode();parts=[]
                for name in names.split():
                    part=decl(raw,name);source[path+':'+name]=sha(part.encode());parts.append(part)
                return '\n'.join(parts)
            z=get(t,'RiscvZkvm/Rv64/ZiskAccel.lean').decode()
            zs='import RiscvZkvm.Rv64.Basic\nnamespace RiscvZkvm.Rv64\nnamespace Accel\n'
            for name in re.findall(r'^(?:private )?def ([\w.]+)',z.split('end Accel',1)[0],re.M):zs+=extracted('ZiskAccel',name)
            zs+='end Accel\nnamespace MachineState\n'+extracted('ZiskAccel','csrsWrite execCsrs')+'end MachineState\nend RiscvZkvm.Rv64\n'
            compile('RiscvZkvm.Rv64.ZiskAccel',zs)
            for path,dep,names in [('Instructions','ZiskAccel','signExtend12 signExtend13 signExtend21 rv64_div rv64_divu rv64_rem rv64_remu rv64_mulh rv64_mulhsu rv64_mulhu'),('Execution','Instructions','execInstrBr'),('StepOn','Execution','memAccess')]:
                compile('RiscvZkvm.Rv64.'+path,'import RiscvZkvm.Rv64.'+dep+'\nnamespace RiscvZkvm.Rv64\n'+extracted(path,names)+'end RiscvZkvm.Rv64\n')
    with tarfile.open(ARCH) as t:
        def ds(s,names):
            data=[]
            for n in names.split():
                x=decl(s,n);source[n]=sha(x.encode());data.append(x)
            return '\n'.join(data)
        param=get(t,'ShrincsGolf/Parameters.lean').decode()
        compile('ShrincsGolf.Parameters','namespace ShrincsGolf\n'+ds(param,'Byte Bytes MEMORY_BYTES')+'end ShrincsGolf\n')
        s=get(t,'ShrincsGolf/Riscv.lean').decode()
        inc='import RiscvZkvm.Interpreter.Decode\nimport ShrincsGolf.Parameters\n'
        names='Image Image.byteSize WordOp Instruction decodeInstruction instructionCycles'
        if include_semantics:inc+='import RiscvZkvm.Rv64.StepOn\n';names+=' rangeValid accessValid wordResult memoryArgumentsValid ordinaryStep fetch'
        compile('ShrincsGolf.Riscv',inc+'namespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64 RiscvZkvm.Interpreter\n'+ds(s,names)+'end ShrincsGolf.Riscv\n')
        s=get(t,'Wct5/Machine/Images.lean').decode();src='import ShrincsGolf.Riscv\nnamespace '+OR+'\nopen ShrincsGolf ShrincsGolf.Riscv\n'
        for n in ['keygenCode','signCode','verifyCode']:
            i=s.index('def '+n+' :');j=s.index('\n]\n',i)+2;x=s[i:j]+'\n';src+=x;source[n]=sha(x.encode())
        src+=ds(s,'keygenImage signImage verifyImage')+'end '+OR+'\n';compile(OR,src)
    for n in ('keygen','sign','verify'):
        mod=NS+'.'+n.title();compile(mod,overlay.module(n),[n+s for s in ('_raw','_bytes','_unit_dispatch')])
    return cache,compile,{'compiler':version,'official_checker':False,'full_organizer_build':False,'native_words_checked':1368,'original_code_archive':PIN,'riscv_archive':RVPIN,'modules_sha256':compiled,'extracted_declarations_sha256':source,'theorems':axioms,'scope':'Exact compact words, image lengths, and every decoded instruction has unit basic dispatch cost, on unmodified RiscvZkvm decoder modules and original organizer decoder/pricing declarations. ECALL is handled and charged separately.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();_,_,r=build(str(a.lean.resolve()))
    if a.receipt:a.receipt.parent.mkdir(parents=True,exist_ok=True);a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'words':r['native_words_checked'],'claims':len(r['theorems']),'official_checker':False}))
