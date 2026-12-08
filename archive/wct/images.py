"""Build literal WCT5 and compact WCT5 RV64I images from the pinned organizer source."""
from pathlib import Path
import argparse,hashlib,json,re,struct,tarfile,sys
ROOT=Path(__file__).resolve().parents[1];LOCAL=ROOT/'wct';CACHE=ROOT/'.cache'
sys.path.insert(0,str(ROOT/'packed'));from base_images import I,R,S,J
sys.path.pop(0)
ARCH=ROOT/'sources/golf-15a012a.tar.gz';PIN='7f9fcf90a91c9a5ebf8bc075bdbbaca10c33296a9b35c837e039ccea8289745c'
def sha(b):return hashlib.sha256(b).hexdigest()
def originals():
    assert sha(ARCH.read_bytes())==PIN
    with tarfile.open(ARCH) as t:s=t.extractfile(next(m for m in t if m.name.endswith('/Wct5/Machine/Images.lean'))).read().decode()
    out={}
    for name,size in zip(('keygen','sign','verify'),(291,579,473),strict=True):
        ls=s.split('def '+name+'Code : List (BitVec 32) := [',1)[1].split(']',1)[0]
        assert re.fullmatch(r'(?:\s*0x[0-9a-fA-F]{8}#32\s*,?)+\s*',ls)
        out[name]=[int(x,16) for x in re.findall(r'0x([0-9a-fA-F]+)#32',ls)];assert len(out[name])==size
    return out
class Tail:
    def __init__(self,start):self.start=start;self.w=[];self.lines=[]
    def put(self,x,label):self.lines.append(f'{self.start+len(self.w):3} {x:08x}  {label}');self.w.append(x)
    def lbu(self,d,idx):self.put(I(3,4,d,31,80+idx-4096),f'lbu x{d}, sig[{idx}]')
    def sb(self,d,idx):self.put(S(0,31,d,80+idx-4096),f'sb x{d}, sig[{idx}]')
    def imm(self,f,d,a,v,n):self.put(I(19,f,d,a,v),f'{n} x{d}, x{a}, {v}')
def generate(out,base):
    orig=originals();im={n:ws.copy() for n,ws in orig.items()};tail={};a=Tail(579)
    assert im['sign'][204:207]==[0x100293,0x513,0x73]
    im['sign'][206]=J(0,4*(579-206))
    a.put(0x1fb7,'lui x31,1');a.lbu(6,3579);a.lbu(7,3583);a.imm(7,6,6,223,'andi');a.imm(7,7,7,1,'andi');a.imm(1,7,7,5,'slli')
    a.put(R(0,6,6,6,7),'or x6,x6,x7');a.sb(6,3579);a.lbu(6,3598);a.sb(6,3583);a.put(0x73,'HALT (original successful x5=1,x10=0)')
    tail['sign']=a;im['sign']+=a.w
    a=Tail(473);assert im['verify'][0]==0x12b7
    im['verify'][0]=J(0,4*473);a.put(0x1fb7,'lui x31,1');a.lbu(6,3579);a.lbu(7,3583);a.sb(7,3598)
    a.imm(5,7,6,5,'srli');a.imm(7,7,7,1,'andi');a.sb(7,3583);a.imm(7,6,6,223,'andi');a.sb(6,3579)
    for r in (6,7,31):a.imm(0,r,0,0,'addi')
    a.put(orig['verify'][0],'replay original instruction 0: lui x5,1')
    a.put(J(0,4*(1-(a.start+len(a.w)))),'j original word 1');tail['verify']=a;im['verify']+=a.w
    result={'source':'15a012a61b44310584e650c10585b4470f0c2621','archive_sha256':PIN,'signature_bytes':3598,'images':{}}
    for d,images in ((base,orig),(out,im)):
        d.mkdir(parents=True,exist_ok=True)
        for name,ws in images.items():
            data=struct.pack('<%dI'%len(ws),*ws);(d/(name+'.code')).write_bytes(data);(d/(name+'.data')).write_bytes(b'')
            if d==out:
                result['images'][name]={'words':len(ws),'bytes':len(data),'sha256':sha(data)}
                if name in tail:(d/(name+'.asm')).write_text('\n'.join(tail[name].lines)+'\n')
    result['algorithm_bytes']=sum(q['bytes'] for q in result['images'].values())
    (out/'manifest.json').write_text(json.dumps(result,indent=2)+'\n');return result
if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('--out',type=Path,default=CACHE/'wct-compact');arg.add_argument('--base',type=Path,default=CACHE/'wct-base');a=arg.parse_args();print(json.dumps(generate(a.out,a.base)))
