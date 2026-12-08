"""Generate the exact RV64IM adapters. No C compiler, operating system, library or keys in an image."""
import argparse,hashlib,json,struct
from pathlib import Path
from base_images import ROOT,REGS,I,R,S,B,J,image_words
from codec import OFF,HEIGHTS
TEMP=0x100000
WORK=0x102000
SIG=128
class Asm:
    def __init__(self,at):
        self.at=at;self.rows=[];self.lab={};self.fix=[];self.loops=[];self.serial=0;self.charges={}
    def new(self,p):
        self.serial+=1;return p+str(self.serial)
    def label(self,l):
        assert l not in self.lab;self.lab[l]=len(self.rows)
    def emit(self,w,txt):
        assert 0<=w<1<<32;self.rows.append([w,txt])
    def i(self,m,d,a,n):
        op,f={'addi':(19,0),'andi':(19,7),'ori':(19,6),'sltiu':(19,3),'srli':(19,5),'slli':(19,1),
              'ld':(3,3),'lwu':(3,6),'lbu':(3,4)}[m]
        assert -(1<<11)<=n<(1<<11) and (m not in ('srli','slli') or 0<=n<64)
        self.emit(I(op,f,REGS.index(d),REGS.index(a),n),f'{m} {d} {a} {n}')
    def r(self,m,d,a,b):
        self.emit(R(0,{'add':0,'sll':1,'srl':5,'or':6,'and':7}[m],*[REGS.index(x) for x in (d,a,b)]),f'{m} {d} {a} {b}')
    def st(self,m,v,b,n):
        assert -2048<=n<2048
        self.emit(S({'sb':0,'sh':1,'sw':2,'sd':3}[m],REGS.index(b),REGS.index(v),n),f'{m} {v} {b} {n}')
    def li(self,d,n):
        if -2048<=n<2048:self.i('addi',d,'zero',n);return
        assert 0<=n<1<<30
        top=(n+2048)>>12;self.emit(top<<12|REGS.index(d)<<7|0x37,f'lui {d} {top}')
        low=n-(top<<12)
        if low:self.i('addi',d,d,low)
    def addr(self,d,a,n):
        if -2048<=n<2048:self.i('addi',d,a,n)
        else:
            assert d!=a;self.li(d,n);self.r('add',d,d,a)
    def b(self,m,a,b,l,loop=None):
        at=len(self.rows);self.fix.append((at,l,(m,a,b)));self.emit(0,f'{m} {a} {b} {l}')
        if loop:self.loops.append((self.lab[l],at,loop[0],loop[1]))
    def j(self,l):
        at=len(self.rows);self.fix.append((at,l,None));self.emit(0,f'j {l}')
    def hash(self,n):
        self.i('addi','a0','s9',0);self.li('a1',n);self.i('addi','a2','s10',0);self.li('t0',0)
        self.charges[len(self.rows)]=n//64;self.emit(0x73,'HASH '+str(n))
    def halt(self,result):
        self.li('t0',1);self.li('a0',result);self.emit(0x73,'HALT '+str(result))
    def resolve(self):
        for ix,l,c in self.fix:
            dst=self.at+self.lab[l] if isinstance(l,str) else l;off=(dst-(self.at+ix))*4
            if c:
                m,a,b=c;assert -4096<=off<=4094,(ix,l,off)
                self.rows[ix][0]=B({'beq':0,'bne':1,'bltu':6,'bgeu':7}[m],REGS.index(a),REGS.index(b),off)
            else:
                assert -(1<<20)<=off<1<<20
                self.rows[ix][0]=J(0,off)
        return [w for w,t in self.rows]
    def copy(self,d,do,s,so,n):
        # Byte-wise: old counters, the node stream at byte 33 and old layer boundaries are unaligned.
        self.addr('t0',d,do);self.addr('t1',s,so);self.li('t2',n)
        loop=self.new('copy');self.label(loop)
        self.i('lbu','t3','t1',0);self.st('sb','t3','t0',0)
        self.i('addi','t0','t0',1);self.i('addi','t1','t1',1)
        self.i('addi','t2','t2',-1);self.b('bne','t2','zero',loop,(n,'decrement t2'))
    def clear(self,reg,off,n,word=True):
        sz=8 if word else 1;assert n%sz==0 and (not word or off%8==0)
        self.addr('t0',reg,off);self.li('t1',n//sz);loop=self.new('clear');self.label(loop)
        self.st('sd' if word else 'sb','zero','t0',0);self.i('addi','t0','t0',sz)
        self.i('addi','t1','t1',-1);self.b('bne','t1','zero',loop,(n//sz,'decrement t1'))
    def bits(self,d,db,s,sb,n):
        self.addr('t0',d,db//8);self.addr('t1',s,sb//8);self.li('t2',sb%8);self.li('t3',db%8);self.li('t4',n)
        loop=self.new('bits');self.label(loop)
        self.i('srli','t5','t2',3);self.r('add','t5','t5','t1');self.i('lbu','t5','t5',0)
        self.i('andi','t6','t2',7);self.r('srl','t5','t5','t6');self.i('andi','t5','t5',1)
        self.i('srli','t6','t3',3);self.r('add','t6','t6','t0');self.i('andi','a3','t3',7)
        self.r('sll','t5','t5','a3');self.i('lbu','a3','t6',0);self.r('or','t5','t5','a3');self.st('sb','t5','t6',0)
        self.i('addi','t2','t2',1);self.i('addi','t3','t3',1);self.i('addi','t4','t4',-1)
        self.b('bne','t4','zero',loop,(n,'decrement t4'))
    def stat(self):
        nonhash=blocks=0
        for i in range(len(self.rows)):
            count=1
            for lo,hi,n,_ in self.loops:
                if lo<=i<=hi:count*=n
            if i in self.charges:blocks+=count*self.charges[i]
            else:nonhash+=count
        return {'instructions':len(self.rows),'non_hash_cycle_bound':nonhash,'hash_compression_bound':blocks,
                'cycle_bound':nonhash+130*blocks,'loop_count':len(self.loops)}
def relocate_fields(a,encode):
    fields=[(26,0,134),(5,134,21),(OFF[0]*8+6,155,17)]+[(OFF[i]*8,172+23*(i-1),23) for i in range(1,5)]
    for old,new,n in fields:
        a.bits('s0',new if encode else old,'s1',old if encode else new,n)
    spans=[(20,33,1920)];at=1953
    for off,h in zip(OFF,HEIGHTS):
        n=(20+h)*16;spans.append((off+3,at,n));at+=n
    assert at==4241
    for old,new,n in spans:a.copy('s0',new if encode else old,'s1',old if encode else new,n)
def prefix(a):
    a.li('s0',TEMP);a.li('s1',SIG);a.li('s2',WORK)
def sign_adapter(a):
    prefix(a);a.clear('s0',0,40);relocate_fields(a,True)
    a.copy('s1',0,'s0',0,4241);a.halt(0)
def verify_adapter(a):
    prefix(a);relocate_fields(a,False) # Fresh initial high RAM in verifier is zero.
    a.addr('s9','s2',0);a.addr('s10','s2',192);a.addr('s11','s2',256)
    a.li('t0',2);a.st('sd','t0','s9',0)
    a.copy('s9',8,'s0',0,20);a.copy('s9',32,'zero',0,32)
    a.li('s3',0);a.label('pow')
    a.i('lbu','t1','s9',8);a.i('andi','t1','t1',224);a.r('or','t1','t1','s3');a.st('sb','t1','s9',8)
    a.hash(64);a.i('lwu','t0','s10',0);a.i('slli','t0','t0',40);a.i('srli','t0','t0',40)
    a.i('sltiu','t0','t0',110);a.b('bne','t0','zero','pow_found')
    a.i('addi','s3','s3',1);a.li('t1',32);a.b('bltu','s3','t1','pow',(32,'increment s3 to 32'));a.j('reject')
    a.label('pow_found');a.i('lbu','t0','s9',8);a.st('sb','t0','s0',0)
    a.copy('s2',224,'s10',0,32);a.i('ld','s4','s10',8);a.i('slli','s4','s4',21);a.i('srli','s4','s4',21)
    a.clear('s9',0,192);a.addr('s8','s0',20);a.li('s5',0);a.label('fors_tree')
    a.i('srli','t0','s5',2);a.i('slli','t0','t0',3);a.r('add','t0','t0','s2');a.i('ld','t0','t0',240)
    a.i('andi','t1','s5',3);a.i('slli','t2','t1',4);a.i('slli','t1','t1',1)
    # 14*i = 16*i - 2*i for i in [0,3].
    a.emit(R(32,0,REGS.index('t1'),REGS.index('t2'),REGS.index('t1')),'sub t1 t2 t1')
    a.r('srl','s6','t0','t1');a.i('slli','s6','s6',50);a.i('srli','s6','s6',50)
    a.i('slli','t0','s4',16);a.i('ori','t0','t0',9);a.st('sd','t0','s9',0)
    a.st('sd','zero','s9',8);a.st('sh','s5','s9',8);a.st('sh','s6','s9',10)
    a.copy('s9',16,'s8',0,16);a.clear('s9',32,32);a.hash(64)
    a.addr('s8','s8',16);a.li('s7',1);a.label('fors_parent')
    a.li('t0',10);a.st('sb','t0','s9',0);a.st('sh','s7','s9',10)
    a.i('srli','t0','s6',1);a.st('sh','t0','s9',12)
    # Choose payload slots by parity without duplicating the copy or HASH.
    a.i('andi','t0','s6',1);a.i('slli','t0','t0',4);a.addr('a4','s9',16);a.r('add','a4','a4','t0')
    a.i('addi','t1','zero',16)
    a.emit(R(32,0,REGS.index('t0'),REGS.index('t1'),REGS.index('t0')),'sub t0 t1 t0')
    a.addr('a5','s9',16);a.r('add','a5','a5','t0')
    a.copy('a4',0,'s10',0,16);a.copy('a5',0,'s8',0,16);a.hash(64)
    a.addr('s8','s8',16);a.i('srli','s6','s6',1);a.i('addi','s7','s7',1);a.li('t1',15)
    a.b('bltu','s7','t1','fors_parent',(14,'increment s7 from 1 to 15'))
    a.i('slli','t0','s5',4);a.r('add','a4','s11','t0');a.copy('a4',0,'s10',0,16)
    a.i('addi','s5','s5',1);a.li('t1',8);a.b('bltu','s5','t1','fors_tree',(8,'increment s5 to 8'))
    a.li('t0',11);a.st('sb','t0','s9',0);a.st('sd','zero','s9',8);a.copy('s9',16,'s11',0,128);a.hash(192)
    a.clear('s9',0,64);a.i('srli','t0','s4',9);a.i('slli','t0','t0',16);a.i('ori','t0','t0',7);a.st('sd','t0','s9',0)
    a.i('andi','t0','s4',511);a.st('sh','t0','s9',8);a.copy('s9',16,'s10',0,16);a.copy('s9',32,'s0',1940,3)
    a.li('s3',0);a.label('wots')
    a.i('lbu','t1','s9',32);a.i('andi','t1','t1',192);a.r('or','t1','t1','s3');a.st('sb','t1','s9',32)
    a.hash(64);a.i('ld','a3','s10',0);a.i('ld','a4','s10',8);a.r('or','t0','a3','a4');a.i('srli','t0','t0',60);a.b('bne','t0','zero','wots_next')
    a.li('a5',0);a.li('t2',10);a.label('sum')
    for reg in ['a3','a4']:
        a.i('andi','t1',reg,63);a.r('add','a5','a5','t1');a.i('srli',reg,reg,6)
    a.i('addi','t2','t2',-1);a.b('bne','t2','zero','sum',(10,'decrement t2'))
    a.li('t0',660);a.b('beq','a5','t0','wots_found')
    a.label('wots_next');a.i('addi','s3','s3',1);a.li('t1',64)
    a.b('bltu','s3','t1','wots',(64,'increment s3 to 64'));a.j('reject')
    a.label('wots_found');a.i('lbu','t0','s9',32);a.st('sb','t0','s0',1940);a.copy('s1',0,'s0',0,4243)
    # Restore the exact fresh old verifier data memory and all writable registers except untouched sp.
    a.clear('s0',0,4248);a.clear('s2',0,384)
    for reg in REGS[1:]:
        if reg!='sp':a.li(reg,0)
    a.j(197);a.label('reject');a.halt(1)
def generate(out):
    out.mkdir(parents=True,exist_ok=True);words=image_words();stats={}
    for mode,old in words.items():
        image=list(old);a=Asm(len(old))
        if mode=='sign':
            assert old[187:193]==[0x100293,0x513,0x73,0x100293,0x100513,0x73]
            image[187]=J(0,(len(old)-187)*4);sign_adapter(a)
        if mode=='verify':
            assert old[0]==J(0,197*4)
            image[0]=J(0,len(old)*4);verify_adapter(a)
        image+=a.resolve();buf=struct.pack('<%dI'%len(image),*image)
        (out/(mode+'.code')).write_bytes(buf);(out/(mode+'.data')).write_bytes(b'')
        stats[mode]={'base_instructions':len(old),'image_bytes':len(buf),'sha256':hashlib.sha256(buf).hexdigest(),'adapter':a.stat()}
        if mode!='keygen':
            lines=[f'{i+a.at:4}  {w:08x}  {t}' for i,(w,t) in enumerate(a.rows)]
            (out/(mode+'.asm')).write_text('\n'.join(lines)+'\n')
            (out/(mode+'.loops.json')).write_text(json.dumps([{'start':lo+a.at,'end':hi+a.at,'bound':n,'counter':s} for lo,hi,n,s in a.loops],indent=2)+'\n')
    stats['algorithm_bytes']=sum(stats[m]['image_bytes'] for m in words)
    stats['signature_bytes']=4241;stats['official_checker']=False
    (out/'manifest.json').write_text(json.dumps(stats,indent=2)+'\n');return stats
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=ROOT/'.cache/packed-images')
    print(json.dumps(generate(ap.parse_args().out),indent=2))
