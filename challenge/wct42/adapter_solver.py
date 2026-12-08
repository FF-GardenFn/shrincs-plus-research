"""Symbolically execute the *literal* H42 adapter words for all source bytes and incoming registers.
One satisfiable path and one UNSAT counterexample query per exit; zero branch sampling.
The SMT model implements the declared RV64 subset, not the full official Lean execution relation.
"""
import argparse,hashlib,json,struct,subprocess
from pathlib import Path
from images import ROOT,HERE,PIN,sha,originals
from wire import AT,CAP,RADICES
def bv(v,n=64):return '(_ bv%d %d)'%(v%(1<<n),n)
def ext(s,lo,w):return '((_ extract %d %d) %s)'%(lo+w-1,lo,s)
def wide(s,w):return s if w==64 else '((_ zero_extend %d) %s)'%(64-w,s)
def op(f,*xs):return '('+f+' '+' '.join(xs)+')'
def cat(lowfirst):
    v=lowfirst[0]
    for x in lowfirst[1:]:v=op('concat',x,v)
    return v
def sx(v,n):return v-(1<<n)if v>>(n-1)else v
def jump(w):return sx((w>>31)<<20|(w&0xff000)|((w>>20)&1)<<11|((w>>21)&1023)<<1,21)
def branch(w):return sx((w>>31)<<12|((w>>7)&1)<<11|((w>>25)&63)<<5|((w>>8)&15)<<1,13)
def model(mode,fail):
    sg=mode=='sign';base=originals()[mode];hole=208 if sg else 0;source=HERE/'images'/(mode+'.code');ws=[x[0]for x in struct.iter_unpack('<I',source.read_bytes())]
    assert ws[:hole]==base[:hole] and ws[hole+1:len(base)]==base[hole+1:] and base[hole]==(0x73 if sg else 0x12b7)
    origin=152 if sg else 144;script=['(set-logic QF_BV)','(set-option :timeout 9000)',f'(declare-const input (_ BitVec {origin}))']
    def define(t,w,tag):
        k=tag+str(len(script));script.append(f'(define-fun {k} () (_ BitVec {w}) {t})');return k
    def specbool(t,k):script.append(f'(define-fun {k} () Bool {t})');return k
    Z=bv(0);O=bv(1);P=ext('input',0,4);scratch={6,7,13,14,15,16,17,18,19,20,29,31}
    regs=[Z];known={0:0}
    for r in range(1,32):
        if sg and r in (5,10) or not sg and r in scratch:
            x=int(sg and r==5);regs.append(bv(x));known[r]=x
        else:
            n=f'i{r}';script.append(f'(declare-const {n} (_ BitVec 64))');regs.append(n)
    initial=regs.copy();mem={j:ext('input',8*j,8)for j in range(origin//8)}
    script.append('(declare-const spare (_ BitVec 8))')
    if not sg:mem[18]='spare'
    before=mem.copy();loads=[];stores=[];edge=[];specchecks=[];lo=[]
    if sg:
        pos=4;hi=[];rank=Z
        for i,(w,r)in enumerate(zip((28,24,24,24,24,24),RADICES,strict=True)):
            lo.append(ext('input',pos,20));h=wide(ext('input',pos+20,w-20),w-20);hi.append(h)
            rank=define(op('bvadd',op('bvmul',rank,bv(r)),h),64,'sr');pos+=w
            specchecks.append(specbool(op('bvult',h,bv(r)),f'fit{i}'))
        want=cat([P,ext(rank,0,20),*lo])
    else:
        r=wide(ext('input',4,20),20);specchecks.append(specbool(op('bvult',r,bv(CAP)),'fit'))
        decoded=['']*6
        for j in range(5,-1,-1):
            rad=bv(RADICES[j]);hi=op('bvurem',r,rad) if j else r
            decoded[j]=cat([ext('input',24+20*j,20),ext(hi,0,8 if not j else 4)])
            if j:r=define(op('bvudiv',r,rad),64,'sq')
        want=cat([P,*decoded])
    good='(and '+' '.join(specchecks)+')';pc=hole;seen=[];cycles=brs=0
    while True:
        assert pc not in seen and (pc==hole or len(base)<=pc<len(ws)),pc;seen.append(pc)
        w=ws[pc];oo=w&127;f=w>>12&7;rd=w>>7&31;aa=w>>15&31;bb=w>>20&31
        a,b=regs[aa],regs[bb];nxt=pc+1;t=None;const=None;cycles+=1
        if oo==0x73:
            assert w==0x73;break
        if oo==0x6f:
            assert rd==0;nxt=pc+jump(w)//4
        elif oo==0x63:
            assert f==7;cond=op('bvuge',a,b);take=brs==fail
            edge.append(cond if take else op('not',cond));brs+=1
            if take:nxt=pc+branch(w)//4
        elif oo==0x37:
            const=sx(w&0xfffff000,32);t=bv(const)
        elif oo in (3,0x23):
            assert aa==31 and known.get(31)==4096 and f==(4 if oo==3 else 0)
            imm=sx(w>>20 if oo==3 else ((w>>25)<<5)|((w>>7)&31),12)
            j=4096+imm-80-AT;assert 0<=j<19
            if oo==3:
                loads.append(j);t=wide(mem[j],8)
            else:
                stores.append(j);mem[j]=define(ext(b,0,8),8,'m')
        elif oo==0x13:
            imm=sx(w>>20,12)
            if f==0:
                t=op('bvadd',a,bv(imm));const=known[aa]+imm if aa in known else None
            elif f==7:t=op('bvand',a,bv(imm))
            elif f in (1,5):
                assert w>>26==0;t=op('bvshl' if f==1 else 'bvlshr',a,bv((w>>20)&63))
            else:raise AssertionError(hex(w))
        elif oo==0x33:
            ft=w>>25;m={(0,0):'bvadd',(0,6):'bvor',(1,0):'bvmul',(1,5):'bvudiv',(1,7):'bvurem'}
            t=op(m[ft,f],a,b)
            if ft==1:cycles+=3
        else:raise AssertionError(hex(w))
        if t is not None and rd:
            regs[rd]=define(t,64,'r');known.pop(rd,None)
            if const is not None:known[rd]=const%(1<<64)
        pc=nxt
        if not sg and pc==1:break
    assert brs==(fail+1 if fail is not None else (6 if sg else 1))
    reject=fail is not None
    if reject:assert not stores
    else:assert stores==list(range(18 if sg else 19))
    expected=[op('not',good) if reject else good]
    if reject:
        expected.extend([op('=',regs[5],O),op('=',regs[10],O)]);assert pc==len(ws)-1
    else:
        expected.append(op('=',cat([mem[i]for i in stores]),want))
        if sg:expected.extend([op('=',regs[5],O),op('=',regs[10],Z)]);assert w==0x73
        else:
            expected.extend(op('=',regs[i],bv(4096)if i==5 else v)for i,v in enumerate(initial));assert pc==1
    expected.extend(op('=',mem[j],v)for j,v in before.items() if j not in stores)
    for v in edge:script.append('(assert '+v+')')
    script+=['(check-sat)','(assert (not (and '+' '.join(expected)+')))','(check-sat)']
    return '\n'.join(script)+'\n',{'cycles_including_entry':cycles,'branches_taken_or_not':brs,'instruction_words':len(seen),'terminal_word':pc,'read_offsets':sorted(set(AT+i for i in loads)),'store_offsets':sorted(set(AT+i for i in stores)),'image_sha256':sha(source.read_bytes())}
def run(z,out):
    rows={};union={}
    for mode,branches in [('sign',6),('verify',1)]:
        for fail in [None,*range(branches)]:
            s,row=model(mode,fail);name=mode+('_valid'if fail is None else '_reject_'+str(fail))
            if out:out.mkdir(exist_ok=True,parents=True);(out/(name+'.smt2')).write_text(s)
            v=subprocess.run([str(z),'-in','-smt2'],input=s,capture_output=True,text=True,timeout=22)
            if v.returncode or v.stderr or v.stdout.split()!=['sat','unsat']:raise RuntimeError(name+' '+repr((v.stdout,v.stderr)))
            rows[name]={**row,'path':'sat','counterexample':'unsat','smt2_sha256':sha(s.encode())}
    return {'official_checker':False,'solver':subprocess.check_output([str(z),'--version'],text=True).strip(),'solver_sha256':sha(Path(z).read_bytes()),'rows':rows,'scope':'Every path, all 152 or 144 symbolic input bits. Independent bitvector codec versus decoded literal adapter instructions, using standard RV64 unsigned DIVU/REMU and byte-addressable RAM. All paths feasible; no wrong result, store byte or signer exit/verification handoff register. Stores outside the listed fixed addresses excluded statically. Natural-number wire bijection and official machine interpretation are separately checked obligations.'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--z3',type=Path,default=ROOT/'.cache/z3');p.add_argument('--emit',type=Path);p.add_argument('--receipt',type=Path);a=p.parse_args();v=run(a.z3.resolve(),a.emit)
    if a.receipt:a.receipt.write_text(json.dumps(v,indent=2)+'\n')
    print(json.dumps({'feasible_paths':len(v['rows']),'counterexamples':0,'official_checker':False}))
