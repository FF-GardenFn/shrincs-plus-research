"""Assemble the 3,450-byte window verifier from pinned #117 words and a new literal adapter."""
import argparse,json,struct
from pathlib import Path
from codec import HERE,ROOT,RAD,CAP,SIZE,V
from images import A,I,R,S,B,J,originals,sha,PIN
def jump(a,to):
    pc=a.start+len(a.w);a.emit(J(0,(to-pc)*4),f'j word {to}')
def emit(mode,old):
    ws=old.copy();start=len(ws);a=A(start);rs=list(range(13,19));pc=208 if mode=='sign'else 0
    assert ws[pc]==(0x73 if mode=='sign'else 0x12b7)
    ws[pc]=J(0,4*(start-pc));dac=332 if mode=='sign'else 453
    assert ws[dac]==I(19,0,30,0,504);ws[dac]=I(19,0,30,0,V)
    a.li(31,4096);a.get(20,0,4)
    if mode=='sign':
        a.li(19,0);pos=4
        for r,width,rad in zip(rs,[28]+[24]*5,RAD,strict=True):
            a.get(r,pos,width);pos+=width;a.ri(5,7,r,16);a.li(29,rad);a.br(7,7,29,'bad')
            if r!=13:a.rr(0,19,19,29,1)
            a.rr(0,19,19,7)
            # Discard the low 3 and high bits, keep bits 3..15.
            a.ri(1,r,r,48);a.ri(5,r,r,51)
        a.put([(20,4),(19,46)]+[(r,13) for r in rs]);a.emit(0x73,'HALT success')
    else:
        a.get(19,4,46)
        for j,r in enumerate(rs):a.get(r,50+13*j,13);a.ri(1,r,r,3)
        a.li(29,153)
        for j in range(5,-1,-1):
            r=rs[j]
            if j:
                a.rr(7,7,19,29,1);a.rr(5,19,19,29,1);a.ri(1,7,7,16)
            else:
                a.li(29,702);a.br(7,19,29,'bad');a.ri(1,7,19,16)
            a.rr(6,r,r,7)
        a.put([(20,4),(13,28)]+[(r,24)for r in rs[1:]])
        for r in sorted(set(rs+[6,7,19,20,29,31])):a.li(r,0)
        a.emit(old[0],'original LUI x5');jump(a,1)
    a.label('bad');a.li(5,1);a.li(10,1);a.emit(0x73,'HALT reject')
    changes={pc:'enter wire adapter',dac:'WOTS fixed sum'}
    if mode=='verify':
        for nm,site,opened,setup,passing,shift,basereg in [('fts',29,459,22,30,32,7),('ht',161,425,154,162,24,6)]:
            assert old[site]==B(0,10,0,4*(179-site))
            # This jump comes after the original HASH and gate subroutine. A successful
            # probe reuses the digest and decoded digits without querying a second time.
            changes[site]=nm+' gate continuation';entry=start+len(a.w);ws[site]=J(0,4*(entry-site))
            a.br(0,10,0,nm+'retry');jump(a,passing);a.label(nm+'retry')
            a.li(basereg,4096);a.emit(I(3,3,28,basereg,0),'ld x28, 0(HBUF)')
            a.ri(5,29,28,shift);a.ri(7,29,29,7);a.li(30,7)
            here=start+len(a.w);a.emit(B(0,29,30,4*(179-here)),'beq x29,x30,original reject')
            a.li(30,1);a.ri(1,30,30,shift);a.rr(0,28,28,30)
            a.emit(S(3,basereg,28,0),'sd incremented header, 0(HBUF)');jump(a,setup)
    a.end();ws+=a.w
    return ws,a,changes
def generate(out):
    out.mkdir(parents=True,exist_ok=True);base=originals();ims={};links={}
    for mode,old in base.items():
        if mode=='keygen':ws=old
        else:
            ws,a,chg=emit(mode,old);links[mode]=chg
            listing=[f'{i+a.start:4} {w:08x}  {s}'for i,(w,s)in enumerate(zip(a.w,a.names,strict=True))];(out/(mode+'.asm')).write_text('\n'.join(listing)+'\n')
        b=struct.pack('<%dI'%len(ws),*ws);(out/(mode+'.code')).write_bytes(b);(out/(mode+'.data')).write_bytes(b'')
        ims[mode]={'words':len(ws),'bytes':len(b),'sha256':sha(b)}
    r={'origin_hash':PIN,'source_parent':'407df772d59e7586c6afce77e397b6d68ee1a542','reference_promotion':'e5b0f4707eb3719884e3eb2a0b65b5a8a72c1282','S':SIZE,'A':sum(i['bytes']for i in ims.values()),'images':ims,'patched_original_words':links,'official_checker':False}
    (out/'manifest.json').write_text(json.dumps(r,indent=2)+'\n');return r
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=ROOT/'.cache/window42-rebuild');a=p.parse_args();print(json.dumps(generate(a.out)))
