"""Symbolically execute the exact two adapter regions over arbitrary bytes and HASH answers.

Concrete addresses are checked for every elementary memory operation. Unwritten bytes retain
their initial value by construction. Model RV64I loads, stores, modulo arithmetic, branches,
HASH and HALT independently of the assembler. The official Lean interpreter is still a separate gate.
"""
from pathlib import Path
import argparse,hashlib,json,struct,subprocess,tempfile
ROOT=Path(__file__).resolve().parents[1];IMG=ROOT/'sparse/images';HI=[1911,2378,2845,3312,3779]
def sx(v,n):return (v^(1<<(n-1)))-(1<<(n-1))
def K(w,v):return (w,v%2**w)
def raw(x):return isinstance(x[1],int)
def st(x):return '(_ bv%d %d)'%(x[1],x[0]) if raw(x) else x[1]
class Terms:
    def __init__(self):self.code=['(set-logic QF_BV)'];self.seen={};self.vars={};self.mism=[];self.stages=[]
    def var(self,n,w):
        if n not in self.vars:self.vars[n]=w;self.code+=['(declare-const %s (_ BitVec %d))'%(n,w)]
        assert self.vars[n]==w;return w,n
    def defn(self,w,e):
        if e not in self.seen:
            v='n'+str(len(self.seen));self.seen[e]=v;self.code+=['(define-fun %s () (_ BitVec %d) %s)'%(v,w,e)]
        return w,self.seen[e]
    def op(self,m,a,b):
        assert a[0]==b[0];w=a[0]
        if raw(a) and raw(b):
            v,k=a[1],b[1];j={'bvadd':lambda:v+k,'bvor':lambda:v|k,'bvand':lambda:v&k,'bvshl':lambda:(v<<k if k<w else 0),'bvlshr':lambda:v>>k if k<w else 0}[m]()
            return K(w,j)
        return self.defn(w,'(%s %s %s)'%(m,st(a),st(b)))
    def ext(self,x,hi,lo):
        assert 0<=lo<=hi<x[0];w=hi-lo+1
        if raw(x):return K(w,x[1]>>lo)
        if w==x[0]:return x
        return self.defn(w,'((_ extract %d %d) %s)'%(hi,lo,st(x)))
    def cat(self,arr):
        assert arr;v=arr[-1]
        for x in reversed(arr[:-1]):
            if raw(v) and raw(x):v=K(v[0]+x[0],(v[1]<<x[0])|x[1])
            else:v=self.defn(v[0]+x[0],'(concat %s %s)'%(st(v),st(x)))
        return v
    def zeroext(self,x,w):
        if x[0]==w:return x
        if raw(x):return K(w,x[1])
        return self.defn(w,'((_ zero_extend %d) %s)'%(w-x[0],st(x)))
    def eq(self,a,b):
        assert a[0]==b[0]
        if a!=b:self.mism.append('(not (= %s %s))'%(st(a),st(b)))
    def bool_eq(self,a,b):
        if a!=b:self.mism.append('(not (= %s %s))'%(a,b))
    def end(self,name,pred):
        self.code+=['(push)','(assert '+('(and '+' '.join(pred)+')' if pred else 'true')+')','(check-sat)','(pop)',
                    '(push)','(assert '+'(or false '+' '.join(self.mism)+'))','(check-sat)','(pop)']
        self.stages.append({'case':name,'disagreement_comparisons':len(self.mism),'reachability_constraints':len(pred)});self.mism=[]
def check(z):
    t=Terms();records=[];seen={'sign':set(),'verify':set()}
    def state(mode,last):
        data=(IMG/(mode+'.code')).read_bytes();words=struct.unpack('<%dI'%(len(data)//4),data)
        start=627 if mode=='sign' else 406;pc=start
        assert words[191 if mode=='sign' else 0]&127==0x6f
        def init(i):
            if mode=='sign':return t.var('old%d'%i,8)
            if i<32 or 64<=i<80 or 128<=i<128+4226:return t.var('compact%d'%i,8)
            return K(8,0)
        initreg=[(K(64,0) if mode=='verify' or j==0 else t.var('r%d'%j,64)) for j in range(32)]
        if mode=='verify':initreg[2]=K(64,1<<24)
        r=initreg[:];mem={};asks=0;steps=0;guards=[];outcome=None
        def rd(a,n):
            assert a% n==0 and 0<=a<=(1<<24)-n
            return t.cat([mem.get(i,init(i)) for i in range(a,a+n)])
        def wr(a,n,v):
            assert a%n==0 and 0<=a<=(1<<24)-n
            for j in range(n):mem[a+j]=t.ext(v,8*j+7,8*j)
        def ad(v,imm):
            assert raw(v);return (v[1]+imm)%2**64
        def byte(off):return init(128+off)
        def chunks(v,k):return [t.ext(v,i*8+7,i*8) for i in range(k)]
        high=t.cat([K(5,0),byte(17),byte(18)]+[t.ext(byte(o),7,7) for o in HI]) if mode=='verify' else None
        def wantp(i):return t.op('bvadd',t.zeroext(high,32),K(32,i))
        # Model all possible responses, including repeats; the universal statement includes every fixed H.
        def good(ans):return '(bvult %s (_ bv150 24))'%st(t.ext(ans,23,0))
        while True:
            if pc==197 and mode=='verify':outcome='handoff';break
            assert start<=pc<len(words) and steps<600
            seen[mode].add(pc);x=words[pc];steps+=1;nxt=pc+1
            op=x&127;d=x>>7&31;a=x>>15&31;b=x>>20&31;f=x>>12&7;i=sx(x>>20,12);v=None
            if op==0x37:v=K(64,sx(x&0xfffff000,32))
            elif op==0x13:
                if f in (0,6,7):v=t.op({0:'bvadd',6:'bvor',7:'bvand'}[f],r[a],K(64,i))
                elif f in (1,5):
                    assert x>>26==0;v=t.op('bvshl' if f==1 else 'bvlshr',r[a],K(64,x>>20&63))
                elif f==3:
                    v=t.defn(64,'(ite (bvult %s %s) (_ bv1 64) (_ bv0 64))'%(st(r[a]),st(K(64,i))))
                else:raise ValueError(hex(x))
            elif op==0x33:
                assert x>>25==0 and f in (0,6);v=t.op('bvadd' if f==0 else 'bvor',r[a],r[b])
            elif op==3:
                n={3:8,4:1,6:4}[f];v=t.zeroext(rd(ad(r[a],i),n),64)
            elif op==0x23:
                n={0:1,2:4,3:8}[f];off=sx((x>>25)<<5|x>>7&31,12);wr(ad(r[a],off),n,r[b])
            elif op==0x63:
                off=sx((x>>31)<<12|(x>>7&1)<<11|(x>>25&63)<<5|(x>>8&15)<<1,13)
                assert off%4==0
                if raw(r[a]) and raw(r[b]):
                    take={1:r[a][1]!=r[b][1],6:r[a][1]<r[b][1]}[f]
                else:
                    assert mode=='verify' and f==1 and b==0 and 1<=asks<=32
                    g=good(t.var('answer%d'%(asks-1),256))
                    t.bool_eq('(not (= %s %s))'%(st(r[a]),st(r[b])),g)
                    take=asks-1==last;guards.append(g if take else '(not '+g+')')
                if take:nxt=pc+off//4
            elif op==0x6f:
                off=sx((x>>31)<<20|(x&0xff000)|(x>>20&1)<<11|(x>>21&1023)<<1,21)
                assert not d and off%4==0;nxt=pc+off//4
            elif op==0x73:
                assert x==0x73 and raw(r[5])
                if r[5][1]==1:
                    assert raw(r[10]);outcome='halt'+str(r[10][1]);break
                assert r[5][1]==0 and ad(r[10],0)==8192 and ad(r[11],0)==64 and ad(r[12],0)==8256
                # Compare the *entire* raw query, not just its tag, counter or low digest bits.
                expected=[K(8,2)]+[K(8,0)]*3+chunks(wantp(asks),4)+[init(i) for i in range(32)]+[byte(i) for i in range(17)]+[K(8,0)]*7
                actual=[mem.get(8192+i,init(8192+i)) for i in range(64)]
                for aa,bb in zip(actual,expected,strict=True):t.eq(aa,bb)
                ans=t.var('answer%d'%asks,256);asks+=1
                for j,bb in enumerate(chunks(ans,32)):mem[8256+j]=bb
            else:raise ValueError(hex(x))
            if v is not None and d:r[d]=v
            pc=nxt
        if mode=='sign':
            assert outcome=='halt0' and asks==0
            pv=t.cat([byte(j) for j in range(17,21)])
            want={17:t.ext(pv,12,5),18:t.ext(pv,20,13),19:byte(4226),20:byte(4227)}
            for j,o in enumerate(HI):want[o]=t.cat([t.ext(byte(o),6,0),t.ext(pv,21+j,21+j)])
            assert set(mem)=={128+i for i in want}
            for i,y in want.items():t.eq(mem[128+i],y)
        elif last==32:assert outcome=='halt1' and asks==32
        else:
            assert asks==last+1 and outcome=='handoff'
            want=dict(zip(range(17,21),chunks(wantp(last),4)));want.update({4226:byte(19),4227:byte(20)})
            for o in HI:want[o]=t.zeroext(t.ext(byte(o),6,0),8)
            assert set(mem)=={128+i for i in want}|set(range(8192,8288))
            for i,actual in mem.items():t.eq(actual,want.get(i-128,init(i)))
            for a,b in zip(r,initreg):t.eq(a,b)
        name=mode+('-success-'+str(last) if mode=='verify' and last<32 else '-exhausted' if mode=='verify' else '')
        t.end(name,guards);records.append({'path':name,'instructions_including_ecalls':steps,'calls':asks,'cycles':steps+129*asks})
    state('sign',0)
    for j in range(33):state('verify',j)
    for m,n in [('sign',627),('verify',406)]:assert seen[m]==set(range(n,(IMG/(m+'.code')).stat().st_size//4))
    script='\n'.join(t.code)+'\n'
    p=subprocess.run([z,'-in','-smt2','-T:45'],input=script,capture_output=True,text=True,timeout=55)
    rows=p.stdout.splitlines()
    if p.returncode or p.stderr or rows!=['sat','unsat']*34:raise RuntimeError((p.returncode,p.stderr[:500],rows[:75]))
    return {'official_checker':False,'solver':subprocess.check_output([z,'--version'],text=True).strip(),'exact_words_covered':{k:len(v) for k,v in seen.items()},
            'input_bytes_and_HASH_answers':'arbitrary bit-vectors; unaffected RAM preserved by finite store footprint','all_success_final_states':'same RAM and all 32 registers as an expanded fresh original verifier after its entry jump',
            'results':'34 reachable paths; 34 unsatisfiable disagreement queries','smt_sha256':hashlib.sha256(script.encode()).hexdigest(),
            'sha256_images':{m:hashlib.sha256((IMG/(m+'.code')).read_bytes()).hexdigest() for m in seen},'checks':t.stages,'path_costs':records,
            'exact_longest_adapter_path_cycles':max(r['cycles'] for r in records if r['path'].startswith('verify'))},script
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--z3',default='z3');ap.add_argument('--receipt',type=Path);ap.add_argument('--smt',type=Path);args=ap.parse_args()
    r,s=check(args.z3)
    if args.receipt:args.receipt.parent.mkdir(parents=True,exist_ok=True);args.receipt.write_text(json.dumps(r,indent=2)+'\n')
    if args.smt:args.smt.write_text(s)
    print(json.dumps({k:v for k,v in r.items() if k not in ('checks','path_costs')},indent=2))
