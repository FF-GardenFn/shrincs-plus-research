"""Rebuild the compact comparator's real keygen; check this component on public fixtures."""
import argparse,json,re,struct,sys,tarfile,tempfile
from pathlib import Path
from hashlib import sha256
from tree import (CAP,Key,Meter,keygen,original,node,physical,carry370,padOK,path,climb,
                  search,leaf,merge,MASK128)
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"root20"))
from rootlab import runner,run
def sh(b):return sha256(b).hexdigest()
def code370():
    pin=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes());p=ROOT/"sources"/pin["archive"]
    assert sh(p.read_bytes())==pin["archive_sha256"]
    with tarfile.open(p) as t:
        suf="/submission/ShrincsGolfCandidate/CompactKeygenBgs4/Compact.lean"
        src=t.extractfile(next(x for x in t.getnames() if x.endswith(suf))).read().decode()
    words=re.search(r"def keygenCode : List \(BitVec 32\) := \[(.*?)\n\]",src,re.S)[1]
    ws=[int(x,16) for x in re.findall(r"0x([a-fA-F0-9]+)#32",words)]
    code=struct.pack(f"<{len(ws)}I",*ws)
    assert len(code)==484
    return code,pin
def verify_component():
    code,pin=code370();sk=sha256(b"upperpad published synthetic key one, 2026-12-05").digest()
    seed=sk[16:]
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as temp:
        d=Path(temp);(d/"keygen.code").write_bytes(code);(d/"keygen.data").write_bytes(b"")
        ex=runner(d);cost,pk,log=run(ex,d,"keygen",sk,trace=True)
        H=Meter();r=original(H,seed)
        assert cost["exit"]==0 and pk==(r&MASK128).to_bytes(16,"little")
        assert H.blocks==cost["blocks"]==392639 and H.calls==cost["calls"]
        assert len(log)==68 and log[4:]==H.last and H.log.hexdigest()==cost["ordered_sha256"]
    original370=dict(public_key=pk.hex(),code_sha256=sh(code),ordered_sha256=H.log.hexdigest(),blocks=H.blocks,calls=H.calls)
    variants={}
    for name,g,cr,sr in (("compact370",7,132,137),("root20control",8,134,141)):
        H=Meter();k=keygen(H,seed,g,cr=cr,sr=sr);assert k is not None
        assert k.charges==(391867,4*k.trials[0],3*k.trials[1],1)
        assert sum(k.charges)==391875+4*(k.trials[0]-1)+3*(k.trials[1]-1)==H.blocks
        assert all(padOK(c,g) for c in k.children)
        for i in range(416):
            a=path(k,i,cr);j=physical(i);assert a[-1]==k.children[1-(j//256)]
            assert climb(Meter(),k.raw[0,j],i,a,cr)==k.root
        boundaries={}
        for i in (0,223,224,255,256,415):
            j=physical(i);a=path(k,i,cr);sib=a[-1];P=Meter();assert climb(P,k.raw[0,j],i,a,cr)==k.root
            old=climb(Meter(),k.raw[0,j],i,a,cr,logical_address_control=True)
            if i>=224:assert old!=k.root
            if name=="compact370":
                low=sib%2**106;short=(low>>23)<<16 | low%2**16
                restore=(short>>16)<<23 | short%2**16
                high=sib>>106;quot,carry=divmod(high,82014)
                assert restore+((quot*82014+carry)<<106)==sib
            else:
                f=sib%65536;n=sib>>24;q,trial=divmod(n,20)
                assert ((q*20+trial)<<24)+f==sib
            boundaries[str(i)]=dict(physical=j,sibling_side=1-j//256,top_carry=carry370(sib) if name=="compact370" else sib%65536,old_address_agrees=old==k.root,ordered_path_sha256=P.log.hexdigest())
        # Force deterministic exhaustion of a copied path and a one-probe positive control.
        class Miss(Meter):
            def __call__(self,b):super().__call__(b);return 1<<16
        dead=Miss();assert search(dead,seed,dict(k.raw),0,g,3,cr) is None and dead.blocks==12
        hit=Meter();assert search(hit,seed,dict(k.raw),1,0,1,cr)==1 and hit.blocks==3
        variants[name]=dict(known_bits=g,cap_per_side=CAP,public_key=(k.root&MASK128).to_bytes(16,"little").hex(),children=[hex(x) for x in k.children],trials=k.trials,blocks=H.blocks,calls=H.calls,charge_split=k.charges,ordered_sha256=H.log.hexdigest(),all_416_paths=True,boundary_paths=boundaries,forced_miss_charge=dead.blocks)
    return dict(command="python3 -B upperpad/replay.py",parent_revision=pin["promoted"],source_sha256={s:sh((HERE/s).read_bytes()) for s in ("tree.py","replay.py")},synthetic_secret_key=sk.hex(),parent_control=original370,variants=variants,scope="Complete modified top key generation and all 416 public authentication paths; no complete modified signer, RISC-V candidate, security or official score.",official_score=None)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--record",action="store_true");a=p.parse_args();r=verify_component();dest=HERE/"top-receipt.json"
    if a.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(dest.read_bytes())==json.loads(json.dumps(r))
    print({k:(v["trials"],v["blocks"]) for k,v in r["variants"].items()})
