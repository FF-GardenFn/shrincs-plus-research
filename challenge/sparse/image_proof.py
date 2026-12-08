"""Bind the actual word files to native Lean assembly, using pinned original source declarations.
No probability, path coverage, or official Certificate is inferred from image equality.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,tarfile,sys
import overlay
ROOT=Path(__file__).resolve().parents[1];SP=ROOT/'sparse';CACHE=ROOT/'.cache';OUT=CACHE/'sparse-native-images'
RV=ROOT/'sources/riscv-4634e41.tar.gz';RVPIN='6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06'
def sha(b):return hashlib.sha256(b).hexdigest()
def get(t,ending):return t.extractfile(next(m for m in t if m.isfile() and m.name.endswith('/'+ending))).read()
def raw_defs(source):
    # Mask comments with spaces to keep offsets into the original source. End the body
    # after its last non-comment, indented line; retain the original Lean expressions.
    s=list(source);i=level=0
    while i<len(s):
        if source.startswith('/-',i):s[i:i+2]=[' ',' '];i+=2;level+=1
        elif level and source.startswith('-/',i):s[i:i+2]=[' ',' '];i+=2;level-=1
        elif not level and source.startswith('--',i):
            j=source.find('\n',i);j=len(s) if j<0 else j;s[i:j]=[' ']*(j-i);i=j
        else:
            if level and s[i]!='\n':s[i]=' '
            i+=1
    assert not level
    lines=''.join(s).splitlines(keepends=True);bases=[];pos=0
    for line in lines:bases.append(pos);pos+=len(line)
    ret={}
    for i,line in enumerate(lines):
        m=re.match(r'^(?:def|abbrev|inductive|structure)\s+([\w.]+)',line)
        if not m:continue
        end=i
        for j in range(i+1,len(lines)):
            if lines[j].strip() and not lines[j][0].isspace():break
            if lines[j].strip():end=j
        ret[m[1]]=source[bases[i]:bases[end]+len(lines[end])].rstrip()+'\n'
    return ret
def assemble(archives,imgs):
    t=archives;parts=['import RiscvZkvm.Rv64.Basic','import RiscvZkvm.Interpreter.Decode','set_option maxRecDepth 20000','set_option maxHeartbeats 12000000']
    origin={}
    def subset(path,names=None):
        src=get(t,path).decode();ds=raw_defs(src)
        if names is not None:ds={n:ds[n] for n in names}
        for n,d in ds.items():origin[path+':'+n]=sha(d.encode())
        parts.extend(ds.values())
    def ns(n,opens):parts.extend(['namespace '+n,'open '+opens])
    def end(n):parts.append('end '+n)
    ns('ShrincsGolf','RiscvZkvm.Rv64');subset('ShrincsGolf/Parameters.lean',['Byte','Bytes']);end('ShrincsGolf')
    ns('ShrincsGolf.Riscv','RiscvZkvm.Rv64 RiscvZkvm.Interpreter');subset('ShrincsGolf/Riscv.lean',['Image','Image.byteSize','WordOp','Instruction','decodeInstruction','instructionCycles']);end('ShrincsGolf.Riscv')
    ns('ShrincsGolfCandidate.W2.Asm','RiscvZkvm.Rv64 RiscvZkvm.Interpreter ShrincsGolf.Riscv')
    for source in ('Encode','Macro','MemUtil'):subset('W2/Asm/'+source+'.lean')
    end('ShrincsGolfCandidate.W2.Asm')
    for leaf,group in [('Common',''),('Keygen','.Keygen'),('Sign','.Sign'),('Verify','')]:
        n='ShrincsGolfCandidate.W2.Prog'+group;ns(n,'ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.W2.Asm')
        subset('W2/Prog/'+leaf+'.lean');end(n)
    code=imgs[imgs.index('def keygen :'):imgs.index('theorem original_sign_room')]
    headings={'keygen':'def keygen :','sign':'def signTail :','verify':'def verifyTail :'}
    stages={'AsmBase':'\n\n'.join(parts)+'\n'}
    std='namespace ShrincsGolfCandidate.Sparse\nopen ShrincsGolf ShrincsGolfCandidate.W2.Prog\nset_option maxRecDepth 20000\nset_option maxHeartbeats 12000000\n'
    close='\nend ShrincsGolfCandidate.Sparse\n'
    checks={}
    for i,(mode,pat) in enumerate(headings.items()):
        start=code.index(pat);end=code.index(list(headings.values())[i+1]) if i+1<len(headings) else len(code)
        asc=mode.title();mod='Bind'+asc;names=[mode+'_raw_words'];stages[mod]='import AsmBase\n'+std+code[start:end]+close;checks[mod]=names
    stages['Measure']='import BindKeygen\nimport BindSign\nimport BindVerify\n'+std+"""theorem all_word_sizes : keygen.byteSize=672 ∧ sign.byteSize=2736 ∧ verify.byteSize=2056 := by
  simp only [Riscv.Image.byteSize, keygen_raw_words, sign_raw_words, verify_raw_words]
  decide
def singleCycle (w : BitVec 32) : Bool := match Riscv.decodeInstruction w with
  | none => false | some ins => decide (Riscv.instructionCycles ins=1)
theorem sign_tail_decode : signTail.all singleCycle=true := by decide
theorem verify_tail_decode : verifyTail.all singleCycle=true := by decide
"""+close;checks['Measure']=['all_word_sizes','sign_tail_decode','verify_tail_decode']
    for mod,names in checks.items():stages[mod]+=''.join('#print axioms ShrincsGolfCandidate.Sparse.'+n+'\n' for n in names)
    return stages,checks,origin
def main():
    arg=argparse.ArgumentParser();arg.add_argument('--lean',type=Path,default=CACHE/'lean-mini/bin/lean');arg.add_argument('--receipt',type=Path);a=arg.parse_args()
    lean=str(a.lean.resolve());version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2e0a3' in version
    assert sha(RV.read_bytes())==RVPIN and sha(overlay.ARCH.read_bytes())==overlay.PIN
    OUT.mkdir(parents=True,exist_ok=True);package=OUT/'sources';package.mkdir(exist_ok=True);env=dict(os.environ,LEAN_PATH=str(package));deps={}
    def run(src,out,root,seconds):
        v=subprocess.run([lean,'-M','650','-R',str(root),'-o',str(out),str(src)],env=env,text=True,capture_output=True,timeout=seconds)
        if v.returncode or v.stderr or 'warning:' in v.stdout:raise RuntimeError(v.stdout+v.stderr)
        return v.stdout
    with tarfile.open(RV) as rv:
        for n in ('Rv64/Word','Rv64/Basic','Interpreter/Decode'):
            rel='RiscvZkvm/'+n+'.lean';p=package/rel;p.parent.mkdir(parents=True,exist_ok=True)
            original=get(rv,rel);p.write_bytes(original);deps[rel]=sha(original)
            run(p,p.with_suffix('.olean'),package,45)
    od=OUT/'review-overlay';overlay.write(od);imgs=(od/'ShrincsGolfCandidate/Sparse/Images.lean').read_text()
    with tarfile.open(overlay.ARCH) as t:stages,theorem_lists,defs=assemble(t,imgs)
    checks={}
    for mod,src in stages.items():
        p=package/(mod+'.lean');p.write_text(src);stdout=run(p,p.with_suffix('.olean'),package,60)
        for n in theorem_lists.get(mod,[]):
            line=next(x for x in stdout.splitlines() if "'ShrincsGolfCandidate.Sparse."+n+"' " in x)
            depset=line.split('axioms: [',1)[1][:-1].split(', ') if 'axioms: [' in line else []
            assert set(depset)<={'propext','Quot.sound','Classical.choice'};checks[n]=depset
    result={'compiler':version,'official_checker':False,'official_interpreter_execution':False,'full_vcvio_build':False,
      'w2a_archive_sha256':overlay.PIN,'riscv_archive_sha256':RVPIN,'unaltered_riscv_modules':deps,
      'extracted_declarations':len(defs),'declarations_sha256':sha(json.dumps(defs,sort_keys=True).encode()),
      'native_source_sha256':{k:sha(v.encode()) for k,v in stages.items()},'overlay_images_sha256':sha(imgs.encode()),
      'code':{n:sha((SP/'images'/(n+'.code')).read_bytes()) for n in ['keygen','sign','verify']},
      'scope':'Native word equality by reflexivity for all three raw files and original Lean assembler definitions; original register types and the exact organizer decoder/unit ordinary-instruction costs for both appended adapter lists. HASH itself is priced separately. Does not establish path behavior or the organizer certificate.','theorems':checks}
    if a.receipt:a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'native_raw_words':1366,'theorems':len(checks),'official_checker':False}))
if __name__=='__main__':main()
