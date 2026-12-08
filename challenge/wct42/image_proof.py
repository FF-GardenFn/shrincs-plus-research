"""Replay image admission, length and every raw instruction's modeled price in pinned Lean."""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from images import ROOT,HERE,AR,PIN,sha
from overlay import N,O,image_module
sys.path.append(str(ROOT/'wct'));from source import get,decl
def run(lean):
    c=ROOT/'.cache/rank42-machine';c.mkdir(exist_ok=True);env=dict(os.environ,LEAN_PATH=str(c))
    rv=ROOT/'sources/riscv-4634e41.tar.gz';rp='6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06'
    assert sha(AR.read_bytes())==PIN and sha(rv.read_bytes())==rp;mods={};pieces={};facts={}
    version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in version
    def comp(n,body,names=(),up=False):
        f=c/(n.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);mods[n]=sha(body.encode())
        f.write_text(body+'\nset_option format.width 300\n'+''.join('#print axioms '+N+'.'+k+'\n'for k in names))
        v=subprocess.run([lean,'-j','1','-M','610','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,text=True,capture_output=True,timeout=40)
        if v.returncode or v.stderr or ('warning:' in v.stdout and not up):raise RuntimeError(v.stdout+v.stderr)
        for k in names:
            l=next(z for z in v.stdout.splitlines()if "'"+N+'.'+k+"'" in z);xs=l.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in l else [];assert set(xs)<={'propext','Classical.choice','Quot.sound'};facts[k]=xs
    with tarfile.open(rv) as t:
        def dep(n):
            if n in mods:return
            v=get(t,n.replace('.','/')+'.lean').decode()
            for q in re.findall(r'^(?:public |meta |public meta )?import (RiscvZkvm[.\w]+)',v,re.M):dep(q)
            comp(n,v,up=True)
        dep('RiscvZkvm.Interpreter.Decode')
    def ss(s,names):
        out=''
        for k in names.split():
            v=decl(s,k);out+=v;pieces[k]=sha(v.encode())
        return out
    with tarfile.open(AR)as t:
        pa,rs,ps,st=[get(t,'ShrincsGolf/'+k+'.lean').decode()for k in ['Parameters','Riscv','Programs','Statements']]
        comp('ShrincsGolf.Parameters','namespace ShrincsGolf\n'+ss(pa,'Byte Bytes MEMORY_BYTES MAX_PROGRAM_BYTES MAX_SIGNATURE_BYTES VERIFICATION_CYCLES_PER_BYTE Program Sizes Layout Sizes.Valid')+'end ShrincsGolf\n')
        comp('ShrincsGolf.Riscv','import RiscvZkvm.Interpreter.Decode\nimport ShrincsGolf.Parameters\nnamespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64 RiscvZkvm.Interpreter\n'+ss(rs,'Image Image.byteSize WordOp Instruction decodeInstruction instructionCycles dataBase layoutBuffers DisjointBuffers LayoutValid Image.Valid')+'end ShrincsGolf.Riscv\n')
        comp('ShrincsGolf.Statements','import ShrincsGolf.Riscv\nnamespace ShrincsGolf\n'+ss(ps,'Submission')+ss(st,'Submission.Admission')+'end ShrincsGolf\n')
        s=get(t,'Wct5/Machine/Images.lean').decode();body='import ShrincsGolf.Riscv\nnamespace '+O+'\nopen ShrincsGolf ShrincsGolf.Riscv\n'
        for n in ('keygenCode','signCode','verifyCode'):
            i=s.index('def '+n+' :');j=s.index('\n]\n',i)+2;v=s[i:j]+'\n';body+=v;pieces[n]=sha(v.encode())
        comp(O,body+ss(s,'keygenImage signImage verifyImage')+'end '+O+'\n')
    for n,s in [('Images',image_module()),('Submission',(HERE/'Submission.lean').read_text())]:
        comp(N+'.'+n,s,re.findall(r'^theorem (\w+)',s,re.M))
    return {'official_checker':False,'compiler':version,'original_riscv_archive':rp,'source_archive':PIN,'modules_sha256':mods,'original_declarations_sha256':pieces,'theorems':facts,'words_checked':1708,'scope':'Pinned complete RISC-V instruction decoder, verbatim original pricing and admission definitions, literal 1,708-word candidate. Every word decodes and has the claimed ordinary dispatch price (four for MUL, DIVU and REMU, one for the other instructions, ECALL pricing separate). Actual Admission and numerical cycleLimit proposition shapes; run-time refinement and all other certificate fields require separate proof.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();r=run(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'image_admission_facts':len(r['theorems']),'words':r['words_checked'],'official_checker':False}))
