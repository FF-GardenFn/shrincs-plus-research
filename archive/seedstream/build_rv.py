"""Assemble SeedStream against the pinned full-counter V3 core. No compiler or network needed."""
import argparse,json,struct,sys
from pathlib import Path
from seedwire import *
HERE=Path(__file__).resolve().parent; ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'v3window'))
from assemble import Code,orig,I,J,REV,PIN,sha
sys.path.pop(0)
sys.path.insert(0,str(ROOT/'packed'))
from base_images import R
sys.path.pop(0)
def reg(a,f,d,x,y):a.emit(R(0,f,d,x,y),f'RV64 register op {f} x{d},x{x},x{y}')
def mv(a,d,s):a.ri(0,d,s,0)
def divmodreg(a,q,r,x,z):
    assert q!=r and r!=x
    a.li(30,z);a.rr(7,r,x,30,1);a.rr(5,q,x,30,1)
def mad(a,d,x,z,y):
    a.li(30,z);a.rr(0,d,x,30,1);a.rr(0,d,d,y)
def tail(mode,old):
    a=Code(len(old));a.li(31,4096)
    fullregs=(8,13,9,14,15,16,11,12,17);shortregs=(8,9,12,10,17)
    if mode=='sign':
        a.fields(fullregs,LONG_WIDTH);a.ri(1,17,17,16);a.rr(6,11,11,17)
        a.li(30,13);a.rr(5,11,11,30,1);a.li(29,FG);a.br(7,11,29,'fail')
        a.li(27,0)
        for i,z in enumerate(RAD):
            v=13+i;a.li(30,13);a.rr(5,v,v,30,1)
            a.li(29,(1<<BITS[i+1])//13);a.br(7,v,29,'fail')
            divmodreg(a,18+i,22+i,v,z);a.rr(0,27,27,18+i)
        a.li(26,60);a.br(6,26,27,'fail')
        a.li(27,0);a.li(17,0)
        for i in (3,2,1,0):
            a.rr(0,27,27,18+i);a.ri(0,26,27,3-i);a.choose(4-i);a.rr(0,17,17,29)
        mad(a,10,24,RAD[0],22);mad(a,10,10,FG,11)
        mad(a,17,17,RAD[3],25);mad(a,17,17,RAD[1],23)
        a.put(list(zip(shortregs,SHORT_WIDTH,strict=True)));a.halt(0)
    else:
        a.fields(shortregs,SHORT_WIDTH)
        for v,cap in [(10,A_LIMIT),(17,B_LIMIT)]:a.big(28,cap);a.br(7,v,28,'fail')
        divmodreg(a,10,11,10,FG);divmodreg(a,24,22,10,RAD[0])
        divmodreg(a,17,23,17,RAD[1]);divmodreg(a,17,25,17,RAD[3])
        a.li(26,63)
        for i,k in enumerate((4,3,2,1)):
            a.label('bar'+str(k));a.choose(k);a.br(7,17,29,'got'+str(k))
            a.ri(0,26,26,-1);a.jump('bar'+str(k));a.label('got'+str(k))
            mv(a,18+i,26);a.rr(0,17,17,29,32);a.ri(0,26,26,-1)
        for i,z in enumerate(RAD):
            if i<3:a.rr(0,18+i,18+i,19+i,32);a.ri(0,18+i,18+i,-1)
            mad(a,13+i,18+i,z,22+i);a.li(29,(1<<BITS[i+1])//13);a.br(7,13+i,29,'fail')
            a.li(30,13);a.rr(0,13+i,13+i,30,1)
        a.li(30,13);a.rr(0,11,11,30,1);a.ri(5,17,11,16);a.low(11,11,16)
        a.put(list(zip(fullregs,LONG_WIDTH,strict=True)))
        for r in range(6,32):a.li(r,0)
        a.emit(old[0],'replay initial LUI');a.jump_old(1)
    a.label('fail');a.halt(1);a.end();return a

def pool(start,kind,pos):
    """Changes only the original 32-byte answer, private scratch and the per-role cache.
    A group caches a full stream; valid+tree protects against reuse across different tree addresses.
    All eight request words are retained except for the new domain and group block number.
    """
    a=Code(start);bgs=kind=='bgs';shift=18 if bgs else 24
    save=(*range(6,11),*range(12,24));a.li(11,0x100000)
    for i,r in enumerate(save):a.sd(r,11,8*i)
    a.ld(6,10,0);a.ld(7,10,8);a.ri(5,8,6,8);a.ri(7,8,8,15)
    a.ri(5,9,6,12);a.low(9,9,shift-12)
    a.ri(5,13,6,shift);mv(a,19,12)
    a.ri(1,14,8,6 if bgs else 10);a.rr(0,14,14,9);a.ri(1,14,14,11 if bgs else 9)
    a.li(15,0x200000 if bgs else 0x400000);a.rr(0,14,14,15)
    a.ld(15,14,0);a.br(0,15,0,'fill');a.ld(15,14,8);a.br(0,15,7,'extract')
    a.label('fill');a.li(15,1);a.sd(15,14,0);a.sd(7,14,8)
    a.li(18,0x100200)
    for i in range(1,8):a.ld(15,10,8*i);a.sd(15,18,8*i)
    a.low(20,6,shift);a.ri(0,20,20,64)
    if bgs:
        a.li(16,33);a.li(15,7);a.br(1,8,15,'count');a.li(16,17)
    else:
        a.li(16,11);a.ri(7,15,8,1);a.br(0,15,0,'count');a.li(16,12)
    a.label('count');a.li(17,0);mv(a,10,18);a.li(11,64)
    a.label('next');a.ri(1,15,17,shift);a.rr(6,15,15,20);a.sd(15,18,0)
    a.ri(1,12,17,5);a.rr(0,12,12,14);a.ri(0,12,12,16);a.emit(0x73,'HASH private pool block')
    a.ri(0,17,17,1);a.br(6,17,16,'next')
    a.label('extract');a.ri(1,17,13,7);a.rr(0,17,17,13);a.ri(7,15,17,63)
    a.ri(5,17,17,6);a.ri(1,17,17,3);a.rr(0,17,17,14)
    for i in range(3):a.ld(20+i,17,16+8*i)
    a.br(0,15,0,'store');a.rr(0,23,0,15,32)
    reg(a,5,20,20,15);reg(a,1,6,21,23);a.rr(6,20,20,6)
    reg(a,5,21,21,15);reg(a,1,6,22,23);a.rr(6,21,21,6);reg(a,5,22,22,15)
    a.label('store');a.ri(7,22,22,1);a.sd(20,19,0);a.sd(21,19,8);a.sd(22,19,16);a.sd(0,19,24)
    a.li(11,0x100000)
    for i,r in enumerate(save):a.ld(r,11,8*i)
    a.li(11,64);a.jump_old(pos+1);a.end();return a

def config(start,i,end):
    a=Code(start);w,n=W[i],L[i];a.li(19,w);a.li(20,n)
    a.li(21,n//2);a.li(22,n-n//2);a.big(23,w**(n//2));a.big(24,w**(n-n//2))
    a.li(25,SUM[i]);a.jump_old(end+1);a.end();return a

def probe(start,site,old_call):
    a=Code(start);save=(6,7,8,9,13,14,15,16,17,18,19,20)
    # x10,x12 are the parent's query and response pointers. x11=64 at both one-block calls.
    a.li(11,0x100000)
    for i,r in enumerate(save):a.sd(r,11,8*i)
    if site=='fts':
        a.li(13,WINDOW[0]);a.li(14,256)
        a.li(16,152000);a.li(17,384);a.big(18,7640**4);a.big(19,7640**3*3150)
    else:
        a.li(14,1<<24);a.ld(15,10,0);a.ri(5,15,15,8);a.ri(7,15,15,15)
        for l in range(3):a.li(6,l);a.br(0,15,6,'config'+str(l))
        for l in (3,0,1,2):
            a.label('config'+str(l));a.li(13,WINDOW[l+1]);a.li(16,W[l]);a.li(17,SUM[l])
            a.big(18,W[l]**(L[l]//2));a.big(19,W[l]**(L[l]-L[l]//2));a.jump('ready')
        a.label('ready')
    a.li(11,64);a.label('try');a.emit(0x73,'HASH one block, retain answer')
    a.ld(6,12,0)
    if site=='fts':
        a.low(7,6,32);a.br(7,7,16,'miss')
        a.ri(5,7,6,32);a.ri(7,7,7,511);a.br(7,7,17,'miss')
        a.ld(7,12,16);a.low(7,7,52);a.br(7,7,18,'miss')
        a.ld(7,12,24);a.low(7,7,51);a.br(7,7,19,'miss')
    else:
        a.ld(7,12,8);a.br(7,6,18,'miss');a.br(7,7,19,'miss');a.li(8,0)
        a.label('digits');a.rr(7,9,6,16,1);a.rr(0,8,8,9);a.rr(5,6,6,16,1)
        a.rr(7,9,7,16,1);a.rr(0,8,8,9);a.rr(5,7,7,16,1)
        a.rr(6,9,6,7);a.br(1,9,0,'digits')
        a.br(1,8,17,'miss')
    a.jump('done');a.label('miss');a.ri(0,13,13,-1);a.br(0,13,0,'done')
    a.ld(6,10,0);a.rr(0,6,6,14);a.sd(6,10,0);a.jump('try')
    a.label('done');a.li(11,0x100000)
    for i,r in enumerate(save):a.ld(r,11,8*i)
    a.li(11,64);a.jump_old(old_call+1);a.end();return a

def build(out,core=None):
    parent=orig();ims={k:v.copy() for k,v in parent.items()};regions={}
    def hook(role,pos,a,name):
        ws=ims[role];assert a.start==len(ws);ws[pos]=J(0,4*(a.start-pos));ws.extend(a.w);regions[role+'_'+name]=dict(site=pos,start=a.start,words=len(a.w))
    for role,offset in [('sign',0),('verify',-101)]:
        ws=ims[role]
        for i,(first,end) in enumerate(zip((733,760,785,813),(753,778,805,833),strict=True)):
            first+=offset;end+=offset
            assert ws[first]==I(19,0,19,0,(54,44,66,46)[i]) and ws[end]==I(19,0,25,0,(639,534,746,580)[i])
            hook(role,first,config(len(ws),i,end),'params'+str(i))
    for role,pos,kind in [('keygen',31,'wots'),('sign',351,'bgs'),('sign',966,'wots')]:
        ws=ims[role];assert ws[pos-4:pos+1]==[0x293,0xf8513,0x4000593,0x18613,0x73]
        hook(role,pos,pool(len(ws),kind,pos),'pool_'+kind)
    def save(d,images):
        d.mkdir(parents=True,exist_ok=True)
        for k,v in images.items():
            (d/(k+'.code')).write_bytes(struct.pack('<%dI'%len(v),*v));(d/(k+'.data')).write_bytes(b'')
    if core:save(core,ims)
    for role,pos in [('sign',1215),('verify',0)]:
        ws=ims[role];assert ws[pos]==(0x73 if role=='sign' else 0x2fb7)
        hook(role,pos,tail(role,ws),'tail')
    for site,pos in [('fts',76),('wots',773)]:
        ws=ims['verify'];assert ws[pos]==0x73
        hook('verify',pos,probe(len(ws),site,pos),site+'_probe')
    save(out,ims)
    meta=dict(parent=REV,source_sha256=PIN,signature_bytes=2941,regions=regions,images={k:dict(words=len(v),sha256=sha((out/(k+'.code')).read_bytes())) for k,v in ims.items()},algorithm_bytes=sum(len(v)*4 for v in ims.values()),official_checker=False)
    (out/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n');return meta
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--core',type=Path)
    a=p.parse_args();print(json.dumps(build(a.out,a.core)))
