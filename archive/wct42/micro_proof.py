"""Native RV64 instruction semantics, image-PC certification, and conditional path-cost refinement."""
import argparse,json,os,re,struct,subprocess,sys,tarfile
from pathlib import Path
from images import HERE,ROOT,AR,PIN,originals,sha
from adapter_solver import branch,jump
sys.path.append(str(ROOT/'wct'));from source import get,decl
N='ShrincsGolfCandidate.CounterRank';RVN='ShrincsGolfCandidate.Wct5.Machine.Rv'
RV='6f717244e7d67bef46e0424664e37520a3c03c627308d897c06eebaa81cd9e06'
def reg(i):return '.x'+str(i)
def ir(w):
    o=w&127;d=w>>7&31;f=w>>12&7;a=w>>15&31;b=w>>20&31;i=w>>20
    if o==0x37:return f'.lui {reg(d)} {w>>12}#20'
    if o==0x13:
        op={0:'addi',7:'andi',1:'shl',5:'shr'}[f];n=6 if f in (1,5)else 12;assert i<1<<n
        return f'.{op} {reg(d)} {reg(a)} {i}#{n}'
    if o==0x33:
        op={(0,0):'plus',(0,6):'bor',(1,0):'mul',(1,5):'divu',(1,7):'remu'}[w>>25,f]
        return f'.{op} {reg(d)} {reg(a)} {reg(b)}'
    if o==3:assert f==4;return f'.load {reg(d)} {reg(a)} {i}#12'
    if o==35:assert f==0;return f'.store {reg(a)} {reg(b)} {(w>>25)<<5|d}#12'
    if o==99:assert f==7;return f'.guard {reg(a)} {reg(b)} {branch(w)%8192}#13'
    if o==111:assert d==0;return f'.jump {jump(w)%2097152}#21'
    assert w==0x73;return '.halt'
def words(n):return [i[0]for i in struct.iter_unpack('<I',(HERE/'images'/(n+'.code')).read_bytes())]
def decode_paths(n,base,ws):
    start=208 if n=='sign' else 0
    for fail in [None,*range(6 if n=='sign' else 1)]:
        pc=start;b=0;seq=[]
        while (n=='sign' or pc!=1) and ws[pc]!=0x73:
            assert pc not in seq and (pc==start or pc>=base)
            seq.append(pc);x=ws[pc];np=pc+1
            if x&127==111:np=pc+jump(x)//4
            if x&127==99:
                if b==fail:np=pc+branch(x)//4
                b+=1
            pc=np
        assert seq==sorted(seq)
        price=sum(4 if (ws[i]&127,ws[i]>>25)==(51,1)else 1 for i in seq)
        yield ('Valid'if fail is None else 'Reject'+str(fail)),seq,pc,price
def row_source():
    src=['import '+N+'.Micro','import '+N+'.Images','namespace '+N+'.RawRows','open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv '+RVN+' '+N+'.Micro','set_option maxRecDepth 8192','set_option maxHeartbeats 5000000'];claims=[];stats={}
    for n,base in [(x,len(originals()[x]))for x in ('sign','verify')]:
        ws=words(n);hole=208 if n=='sign'else 0;idx=[hole,*range(base,len(ws))];groups=[]
        for j in [0,*range(1,len(idx),12)]:
            g=n+'Part'+str(len(groups));groups.append(g);pcs=idx[j:j+(1 if not j else 12)]
            src.append('private def '+g+' : List Row := [\n  '+',\n  '.join(f'⟨{4096+4*i}#64,{ir(ws[i])}⟩'for i in pcs)+']')
            data='['+', '.join('0x%08x#32'%ws[i]for i in pcs)+']'
            pr='Matches.nil'
            for _ in pcs:pr='Matches.cons (by decide) (by decide) rfl ('+pr+')'
            src.append(f'private theorem {g}Match : Matches {pcs[0]} {g} {data} := '+pr)
            src.append(f'private theorem {g}Ok : Certified {n} {g} := cert_segment (more := {n}.code.drop {pcs[-1]+1}) {g}Match rfl')
        src.append('def '+n+'Rows := '+' ++ '.join(groups));k=n+'Certified';claims.append(k)
        pr=groups[0]+'Ok'
        for g in groups[1:]:pr=f'cert_join ({pr}) {g}Ok'
        src.append(f'theorem {k} : Certified {n} {n}Rows := '+pr)
        for tag,seq,end,cost in decode_paths(n,base,ws):
            # Turn the sorted literal instruction offsets into 2–3 fast closed intervals.
            spans=[]
            for x in seq:
                if spans and x==spans[-1][1]+1:spans[-1][1]=x
                else:spans.append([x,x])
            pccond=' || '.join(f'(p=={4096+4*l}#64)' if l==r else f'({4096+4*l}#64≤p && p≤{4096+4*r}#64)' for l,r in spans)
            p=n+tag;src.extend([f'def {p} := {n}Rows.filter (fun r => let p := r.pc; {pccond})',
                        f'theorem {p}Size : {p}.length={len(seq)} ∧ ({p}.map (fun r => r.op.price)).sum={cost} := by decide',
                        f'theorem {p}Steps {{s t : MachineState}} {{k : Nat}} (h : walk s {p}=some (t,k)) :\n    Steps {n} s {len(seq)} {cost} t := by\n  have v : ∀ r∈{p},r.Valid {n} := fun _ hr => certified_mem {n}Certified (List.mem_filter.mp hr).1\n  have c := (walk_cost h).trans {p}Size.2\n  have run := real_path v h\n  rwa [{p}Size.1,c] at run'])
            claims.extend([p+'Size',p+'Steps']);stats[p]={'ordinary_steps':len(seq),'ordinary_cycles':cost,'next_word':end,'terminal_halt_cycle':int(ws[end]==0x73)}
    src.append('end '+N+'.RawRows');return '\n\n'.join(src)+'\n',claims,stats
def run(lean):
    shared=ROOT/'.cache/wct-machine-proof';c=ROOT/'.cache/rank42-isa';c.mkdir(exist_ok=True)
    (c/'ShrincsGolfCandidate').mkdir(exist_ok=True)
    for rel in ('ShrincsGolf','RiscvZkvm','ShrincsGolfCandidate/Wct5'):
        dest=c/rel
        if not dest.exists():dest.symlink_to(shared/rel,target_is_directory=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[c,shared])));version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '819816b2' in version and sha(AR.read_bytes())==PIN and sha((ROOT/'sources/riscv-4634e41.tar.gz').read_bytes())==RV
    facts={};mods={};hashes={}
    # Verify every reused declaration in the shared RV projection against the two pinned source archives.
    with tarfile.open(AR)as a,tarfile.open(ROOT/'sources/riscv-4634e41.tar.gz')as rv:
        for f in [*sorted((shared/'RiscvZkvm').rglob('*.lean')),shared/'ShrincsGolf/Parameters.lean',shared/'ShrincsGolf/Riscv.lean',shared/(RVN.replace('.','/')+'.lean')]:
            k=f.relative_to(shared).as_posix();orig=get(rv if k.startswith('RiscvZkvm/')else a,k.removeprefix('ShrincsGolfCandidate/')).decode();local=f.read_text()
            if orig==local:hashes[k]=sha(local.encode());continue
            for name in re.findall(r'^(?:(?:noncomputable |private )?)(?:abbrev|def|theorem|structure|inductive) ([\w.]+)',local,re.M):
                assert decl(local,name)==decl(orig,name),(k,name);hashes[k+':'+name]=sha(decl(orig,name).encode())
    def comp(mod,s,names=()):
        f=c/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);mods[mod]=sha(s.encode())
        tail='\nset_option format.width 400\n'+''.join('#print axioms '+N+'.'+k+'\n'for k in names)
        f.write_text(s+tail)
        v=subprocess.run([lean,'-j1','-M530','-R',str(c),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=55)
        if v.returncode or v.stderr or 'warning:'in v.stdout:raise RuntimeError((v.stdout+v.stderr)[:4500])
        for k in names:
            line=next(x for x in v.stdout.splitlines() if "'"+N+'.'+k+"'" in x)
            ax=line.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in line else [];assert set(ax)<={'propext','Classical.choice','Quot.sound'};facts[k]=ax
    # The separate image receipt proves the actual patched image definitions equal these literal words.
    s='import ShrincsGolf.Riscv\nnamespace '+N+'\nopen ShrincsGolf.Riscv\n'
    for n in ['sign','verify']:s+='def '+n+' : Image := ⟨['+', '.join('0x%08x#32'%x for x in words(n))+'],[]⟩\n'
    comp(N+'.Images',s+'end '+N+'\n')
    s=(HERE/'Micro.lean').read_text();comp(N+'.Micro',s,['Micro.'+x for x in re.findall(r'^theorem (\w+)',s,re.M)])
    raw,names,paths=row_source();comp(N+'.RawRows',raw,['RawRows.'+x for x in names])
    return {'official_checker':False,'compiler':version,'source_archive':PIN,'riscv_archive':RV,'module_sha256':mods,'reused_source_sha256':hashes,'theorems':facts,'paths':paths,'adapter_rows':303,'scope':'Exact official fetch, decoder, ordinaryStep, price, access checks and upstream Steps. All 303 adapter rows match the actual raw images. A successful checked walk on any of nine paths implies official Steps with exact length and cost, before a terminal ECALL or verifier handoff. Existence of every walk and the adapter data postconditions are separate; the external symbolic solver is not an axiom in this proof.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args();v=run(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'judgments':len(v['theorems']),'adapter_words':v['adapter_rows'],'paths':len(v['paths']),'official_checker':False}))
