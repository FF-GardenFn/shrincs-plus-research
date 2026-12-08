"""Evaluate only the public W2 assembler's closed lists, without executing third-party code.

The input archive is pinned. The small list/arithmetic parser has no shell or Python evaluation.
Official-format cross-check declarations for the word lists are generated separately.
"""
from pathlib import Path
import argparse,hashlib,json,re,struct,tarfile
ROOT=Path(__file__).resolve().parents[1];ARCH=ROOT/"sources/golf-e652525.tar.gz"
PIN="b03780caf6a5db62511d3abb046fd7859ba549294eee037670537ecba039bd6f"
REGS="zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split()
def I(op,f,d,a,n):return ((n&4095)<<20)|(a<<15)|(f<<12)|(d<<7)|op
def R(f7,f,d,a,b):return f7<<25|b<<20|a<<15|f<<12|d<<7|0x33
def S(f,a,b,n):return (n>>5&127)<<25|b<<20|a<<15|f<<12|(n&31)<<7|0x23
def B(f,a,b,n):return (n>>12&1)<<31|(n>>5&63)<<25|b<<20|a<<15|f<<12|(n>>1&15)<<8|(n>>11&1)<<7|0x63
def J(d,n):return (n>>20&1)<<31|(n>>1&1023)<<21|(n>>11&1)<<20|(n&0xff000)|d<<7|0x6f
def ops():
    env={n:i for i,n in enumerate(REGS)};fs={}
    def put(n,k,f):fs[n]=(k,f)
    for n,f,f7 in [('add',0,0),('sub',0,32),('sll',1,0),('slt',2,0),('sltu',3,0),('xor',4,0),('srl',5,0),('or',6,0),('and',7,0),('mul',0,1)]:
        put(n,3,lambda d,a,b,f=f,f7=f7:R(f7,f,d,a,b))
    for n,o,f in [('addi',19,0),('xori',19,4),('ori',19,6),('andi',19,7),('sltiu',19,3),('slli',19,1),('srli',19,5),
                   ('ld',3,3),('lw',3,2),('lwu',3,6),('lbu',3,4),('lh',3,1),('lhu',3,5),('jalr',0x67,0)]:
        put(n,3,lambda d,a,v,f=f,o=o:I(o,f,d,a,v))
    for n,f in [('sd',3),('sw',2),('sh',1),('sb',0)]:put(n,3,lambda a,b,v,f=f:S(f,a,b,v))
    for n,f in [('beq',0),('bne',1),('blt',4),('bge',5),('bltu',6),('bgeu',7)]:put(n,3,lambda a,b,v,f=f:B(f,a,b,v))
    for n,d in [('j',0),('call',1)]:put(n,1,lambda v,d=d:J(d,v))
    put('jal',2,J);put('mv',2,lambda d,a:I(19,0,d,a,0))
    put('lui',2,lambda d,v:(v&0xfffff)<<12|d<<7|0x37)
    env.update(ecall=0x73,nop=0x13,ret=0x8067)
    put('BitVec.ofInt',2,lambda n,v:v%(1<<n));put('BitVec.ofNat',2,lambda n,v:v%(1<<n))
    for n,bits in [('rel21',21),('rel13',13)]:put(n,2,lambda a,b,bits=bits:4*(b-a)%(1<<bits))
    for n,bits in [('back21',21),('back13',13)]:put(n,2,lambda a,b,bits=bits:(-4*max(0,a-b))%(1<<bits))
    for n,bits in [('fwd21',21),('fwd13',13)]:put(n,2,lambda a,b,bits=bits:4*max(0,b-a)%(1<<bits))
    put('callBack',2,lambda a,b:J(1,-4*max(0,a-b)))
    put('hashScratch',3,lambda a,b,d:[I(19,0,10,3,a),I(19,0,11,0,b),I(19,0,12,3,d),I(19,0,5,0,0),0x73])
    return env,fs

def strip(s):
    out=[];i=depth=0
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2
        elif depth and s.startswith('-/',i):depth-=1;i+=2
        elif not depth and s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:
            if not depth or s[i]=='\n':out.append(s[i])
            i+=1
    assert not depth
    return ''.join(out)

TOK=re.compile(r'\+\+|[\[\](),+*^:-]|(?:0x[0-9A-Fa-f]+|[0-9]+)(?:#[0-9]+)?|[A-Za-z_][\w.]*')
def tokens(s):
    out=[];pos=0
    for m in TOK.finditer(s):
        assert not s[pos:m.start()].strip(),s[pos:m.start()]
        out.append(m[0]);pos=m.end()
    assert not s[pos:].strip(),s[pos:]
    return out
def defs(src):
    out={}
    lines=strip(src).splitlines()
    for i,line in enumerate(lines):
        match=re.match(r'^(?:def|abbrev)\s+(\w+)\s*:\s*(Nat|List\s+\(BitVec 32\))\s*:=\s*(.*)',line)
        if not match:continue
        value=[match[3]];j=i+1
        while j<len(lines) and (not lines[j].strip() or lines[j][0].isspace()):
            value.append(lines[j]);j+=1
        out[match[1]]=' '.join(value)
    return out

def evaluate(source):
    env,func=ops()
    def resolve(n):
        if n not in env:
            if n not in source:raise ValueError("unknown "+n)
            env[n]=read(source[n],n)
        return env[n]
    def read(s,owner):
        ts=tokens(s);k=0
        def atom():
            nonlocal k
            t=ts[k];k+=1
            if t=='(':
                a=expr()
                assert ts[k]==')',(owner,ts[k:]);k+=1;return a
            if t=='[':
                a=[]
                while ts[k]!=']':
                    a.append(expr())
                    if ts[k]!=',':break
                    k+=1
                assert ts[k]==']',(owner,ts[k:]);k+=1;return a
            if t=='-':return -atom()
            if t[0].isdigit():
                parts=t.split('#');n=int(parts[0],0)
                if len(parts)==2:assert n<1<<int(parts[1])
                return n
            if t in func:
                argc,f=func[t];return f(*[atom() for _ in range(argc)])
            return resolve(t)
        def expr(level=0):
            nonlocal k
            a=atom();prec={'++':1,'+':2,'-':2,'*':3,'^':4}
            while k<len(ts) and prec.get(ts[k],-1)>=level:
                op=ts[k];k+=1;b=expr(prec[op]+1)
                if op in ('+','++'):a=a+b
                elif op=='*':a*=b
                elif op=='^':a**=b
                else:a=max(0,a-b)
            return a
        a=expr();assert k==len(ts),(owner,ts[k:]);return a
    return resolve
def image_words(archive=ARCH,pin=PIN,lengths=(168,623,402)):
    assert hashlib.sha256(archive.read_bytes()).hexdigest()==pin
    with tarfile.open(archive) as tar:
        files={m.name.split('/W2/',1)[1]:tar.extractfile(m).read().decode() for m in tar if m.isfile() and '/W2/' in m.name}
    common={}
    for n in ('Asm/Macro.lean','Asm/MemUtil.lean','Prog/Common.lean'):common.update(defs(files[n]))
    images={}
    for mode,length in zip(('keygen','sign','verify'),lengths,strict=True):
        prog=defs(files['Prog/'+mode.title()+'.lean'])
        get=evaluate(dict(common,**prog));ws=get(mode+'Code')
        assert len(ws)==length and all(type(w) is int and 0<=w<1<<32 for w in ws)
        images[mode]=ws
    return images
def emit(out):
    out.mkdir(parents=True,exist_ok=True);digests={}
    for name,words in image_words().items():
        b=struct.pack('<%dI'%len(words),*words);(out/(name+'.code')).write_bytes(b);(out/(name+'.data')).write_bytes(b'')
        digests[name]={'instructions':len(words),'code_sha256':hashlib.sha256(b).hexdigest()}
    return {'upstream':'e6525251c23886d0659c40027564cf6eb5eb8257','archive_sha256':PIN,'images':digests}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=ROOT/'.cache/w2-base');print(json.dumps(emit(ap.parse_args().out),indent=2))
