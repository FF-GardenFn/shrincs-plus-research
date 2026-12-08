"""Prove the concrete adapters against wire/ABI postconditions using independent RV64I decoding."""
import argparse,importlib.util,hashlib,json,struct,subprocess
from pathlib import Path
from images import originals,ROOT,LOCAL
from codec import PAD,TOP,TAIL
src=ROOT/'sparse/machine_smt.py';spec=importlib.util.spec_from_file_location('terms',src);lib=importlib.util.module_from_spec(spec);spec.loader.exec_module(lib)
K,Terms,sx,raw=lib.K,lib.Terms,lib.sx,lib.raw
def run(z):
    t=Terms();orig=originals();pieces={}
    for mode,entry,tail in [('sign',206,579),('verify',0,473)]:
        code=(LOCAL/'images'/(mode+'.code')).read_bytes();ws=struct.unpack('<%dI'%(len(code)//4),code)
        assert all(w==ws[j] for j,w in enumerate(orig[mode]) if j!=entry) and orig[mode][entry]==(0x73 if mode=='sign' else 0x12b7)
        if mode=='verify':
            regs=[K(64,(1<<24) if i==2 else 0) for i in range(32)]
        else:regs=[(K(64,1 if i==5 else 0) if i in (0,5,10) else t.var('reg%d'%i,64)) for i in range(32)]
        start_regs=regs[:];mem={};pc=entry;path=[];reads=[];writes=[]
        def init(addr):return t.var(mode+'_'+str(addr),8)
        def byte(off):return init(80+off)
        while True:
            if mode=='verify' and pc==1:break
            assert pc in [entry,*range(tail,len(ws))] and pc not in path;path.append(pc);word=ws[pc];op=word&127;f=word>>12&7
            dest=word>>7&31;ra=word>>15&31;rb=word>>20&31;imm=sx(word>>20,12);val=None;nxt=pc+1
            if op==0x6f:
                assert dest==0
                diff=sx((word>>31)<<20|(word&0xff000)|(word>>20&1)<<11|(word>>21&1023)<<1,21);assert diff%4==0;nxt=pc+diff//4
            elif op==0x37:val=K(64,sx(word&0xfffff000,32))
            elif op==3:
                assert f==4 and raw(regs[ra]);addr=(regs[ra][1]+imm)%(1<<64);assert 0<=addr<1<<24;reads.append(addr)
                val=t.zeroext(mem.get(addr,init(addr)),64)
            elif op==0x23:
                assert f==0 and raw(regs[ra]);addr=(regs[ra][1]+sx((word>>25)<<5|(word>>7&31),12))%(1<<64);assert 0<=addr<1<<24;writes.append(addr)
                mem[addr]=t.ext(regs[rb],7,0)
            elif op==0x13:
                assert f in (0,1,5,7)
                if f in (1,5):assert word>>26==0
                val=t.op({0:'bvadd',1:'bvshl',5:'bvlshr',7:'bvand'}[f],regs[ra],K(64,imm))
            elif op==0x33:
                assert f==6 and word>>25==0;val=t.op('bvor',regs[ra],regs[rb])
            elif op==0x73:
                assert mode=='sign' and word==0x73 and regs[5]==K(64,1) and regs[10]==K(64,0);break
            else:raise ValueError(hex(word))
            if val is not None and dest:regs[dest]=val
            pc=nxt
        assert path==[entry,*range(tail,len(ws))]
        if mode=='sign':
            expected={PAD:t.cat([t.ext(byte(PAD),4,0),t.ext(byte(TOP),0,0),t.ext(byte(PAD),7,6)]),TOP:byte(TAIL)}
            for i in range(32):
                if i not in (6,7,31):t.eq(start_regs[i],regs[i])
        else:
            expected={PAD:t.cat([t.ext(byte(PAD),4,0),K(1,0),t.ext(byte(PAD),7,6)]),TOP:t.zeroext(t.ext(byte(PAD),5,5),8),TAIL:byte(TOP)}
            for i in range(32):t.eq(K(64,4096) if i==5 else start_regs[i],regs[i])
        assert {80+i for i in expected}==set(writes)
        for i,q in expected.items():t.eq(mem[80+i],q)
        t.end(mode,[]);pieces[mode]={'words':path,'RAM_read':reads,'RAM_written':writes,'calls':0,'steps_including_replaced_word':len(path),'extra_cycles':len(path)-1,'image_sha256':hashlib.sha256(code).hexdigest()}
    s='\n'.join(t.code)+'\n';p=subprocess.run([z,'-in','-smt2','-T:10'],input=s,capture_output=True,text=True,timeout=15);assert p.returncode==0 and not p.stderr and p.stdout.splitlines()==['sat','unsat','sat','unsat'],p
    return {'official_checker':False,'solver':subprocess.check_output([z,'--version'],text=True).strip(),'paths':pieces,'results':p.stdout.splitlines(),'smt_sha256':hashlib.sha256(s.encode()).hexdigest(),'scope':'The two local raw-word paths are reachable, and cannot disagree with the wire bytes and explicit register handoff under arbitrary input bytes. All other RAM is unchanged because no other address is stored. This does not establish the original control flow or replace the official interpreter proof.'},s
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--z3',type=Path,default=ROOT/'.cache/z3');ap.add_argument('--receipt',type=Path);ap.add_argument('--smt',type=Path);a=ap.parse_args();r,s=run(str(a.z3.resolve()));print(json.dumps(r['results']))
    if a.receipt:a.receipt.parent.mkdir(parents=True,exist_ok=True);a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    if a.smt:a.smt.write_text(s)
