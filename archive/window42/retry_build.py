"""Small clean-room build of the *unchanged* interpreter declarations used by Retry.
Only proof-irrelevant imports and unrelated lemmas are omitted; digests include every declaration.
"""
import re,tarfile
from prove_window import get,decl,N
from image_window import image_source,O
from images import AR,sha
def trusted_sources(rv):
    units={};parts={}
    def ds(s,names,k):
        v=[]
        for n in names.split():
            a=decl(s,n);v.append(a);parts[k+':'+n]=sha(a.encode())
        return '\n'.join(v)
    with tarfile.open(rv) as t:
        def dep(n):
            if n in units:return
            s=get(t,n.replace('.','/')+'.lean').decode()
            for j in re.findall(r'^(?:public |meta |public meta )?import (RiscvZkvm[.\w]+)',s,re.M):dep(j)
            units[n]=s
        dep('RiscvZkvm.Interpreter.Decode')
        def orig(n):return get(t,'RiscvZkvm/Rv64/'+n+'.lean').decode()
        z=orig('ZiskAccel');part=' '.join(re.findall(r'^(?:private )?def ([\w.]+)',z.split('end Accel',1)[0],re.M))
        start='namespace RiscvZkvm.Rv64\n';end='end RiscvZkvm.Rv64\n'
        units['RiscvZkvm.Rv64.ZiskAccel']='import RiscvZkvm.Rv64.Basic\n'+start+'namespace Accel\n'+ds(z,part,'ZiskAccel')+'end Accel\nnamespace MachineState\n'+ds(z,'csrsWrite execCsrs','ZiskAccel')+'end MachineState\n'+end
        for name,imp,names in [('Instructions','ZiskAccel','signExtend12 signExtend13 signExtend21 rv64_div rv64_divu rv64_rem rv64_remu rv64_mulh rv64_mulhsu rv64_mulhu'),('Execution','Instructions','execInstrBr'),('StepOn','Execution','memAccess')]:
            units['RiscvZkvm.Rv64.'+name]='import RiscvZkvm.Rv64.'+imp+'\n'+start+ds(orig(name),names,name)+end
    with tarfile.open(AR)as t:
        pa=get(t,'ShrincsGolf/Parameters.lean').decode();rs=get(t,'ShrincsGolf/Riscv.lean').decode()
        units['ShrincsGolf.Parameters']='namespace ShrincsGolf\n'+ds(pa,'Byte Bytes MEMORY_BYTES','Parameters')+'end ShrincsGolf\n'
        units['ShrincsGolf.Riscv']='import RiscvZkvm.Interpreter.Decode\nimport ShrincsGolf.Parameters\nimport RiscvZkvm.Rv64.StepOn\nnamespace ShrincsGolf.Riscv\nopen RiscvZkvm.Rv64 RiscvZkvm.Interpreter\n'+ds(rs,'Image Image.byteSize WordOp Instruction decodeInstruction instructionCycles rangeValid accessValid wordResult memoryArgumentsValid ordinaryStep fetch','Riscv')+'end ShrincsGolf.Riscv\n'
        rvn='ShrincsGolfCandidate.Wct5.Machine.Rv'
        units[rvn]='import ShrincsGolf.Riscv\nnamespace '+rvn+'\nopen RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv\n'+ds(get(t,'Wct5/Machine/Rv.lean').decode(),'Steps','Rv')+'end '+rvn+'\n'
        s=get(t,'Wct5/Machine/Images.lean').decode();im='import ShrincsGolf.Riscv\nnamespace '+O+'\nopen ShrincsGolf ShrincsGolf.Riscv\n'
        # Window42.Images uses only the parent's exact, unchanged key generator.
        i=s.index('def keygenCode :');j=s.index('\n]\n',i)+2;part=s[i:j]+'\n';parts['Images:keygenCode']=sha(part.encode())
        units[O]=im+part+ds(s,'keygenImage','Images')+'end '+O+'\n'
    units[N+'.Images']=image_source()
    return units,parts
