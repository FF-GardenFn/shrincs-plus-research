"""Independently price the verifier CFG from raw RV words. Loop-visit assumptions are explicit.
This is a checkable potential certificate, not a proof of the semantic loop assumptions in Lean."""
import hashlib, json, struct
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
IMAGE=ROOT/"rv/images/verify.code"
START=0x1000
FUN={0x1000:("entry",1),0x1010:("run",1),0x143c:("climb",13),0x1564:("digits",5),
     0x1638:("wleaf",5),0x177c:("memset",5),0x1798:("memcpy",0)}
# Global upper bounds on each backward intra-function edge. Mutually exclusive
# branches are conservatively charged separately. See the annotated listings.
BACK={0x11b0:7, 0x1510:5*9, 0x1550:8*16,
      0x160c:5*29,0x1614:5*29,0x161c:5*29*25,0x1620:5*29*25,0x1624:5*29,
      0x16e8:5*29,0x173c:5*29*23,0x1740:5*29,0x1790:5*495,0x17b4:0}
# All HASH sites and upper bounds (call count, compressions per call).
HASH={0x10e4:(1,2),0x116c:(8,1),0x1268:(1,3),0x14b8:(5*9,1),0x154c:(8*16,1),
      0x1724:(5*29*24,1),0x1754:(5,8)}

def sx(n,width):
    return (n^(1<<(width-1)))-(1<<(width-1))

def check():
    code=IMAGE.read_bytes()
    assert hashlib.sha256(code).hexdigest()=="93627a9c495fa2531c608ac5bb5f9330c56015d32b79d34fe107dc3d86d284df"
    raw=dict(zip(range(START,START+len(code),4),struct.unpack("<%dI"%(len(code)//4),code)))
    calls=[];seen=set();ecalls=set();result={};isum=0
    starts=list(FUN)+[START+len(code)]
    for (lo,hi) in zip(starts,starts[1:]):
        name,ncalls=FUN[lo];edges={};potential={};cut=[]
        for pc in range(lo,hi,4):
            w=raw[pc];op=w&127;future=[pc+4]
            if op==0x63:
                d=sx((w>>31<<12)|((w>>7&1)<<11)|((w>>25&63)<<5)|((w>>8&15)<<1),13)
                future.append(pc+d)
            elif op==0x6f:
                assert (w>>7&31)==0
                d=sx((w>>31<<20)|(w&0xff000)|((w>>20&1)<<11)|((w>>21&1023)<<1),21)
                future=[pc+d]
            elif op==0x67:
                if w==0x8067: future=[]
                else:
                    prev=raw[pc-4];assert prev&0xfff==0x097 and (w&0xfffff)==0x080e7
                    dest=pc-4+sx(prev&0xfffff000,32)+sx(w>>20,12); assert dest in FUN
                    calls.append((pc,FUN[dest][0]))
            elif op==0x73:
                assert w==0x73;ecalls.add(pc)
                if pc==0x100c:future=[]
            else:
                assert op in (0x37,0x17,0x13,0x1b,0x33,0x3b,0x23,0x03)
                assert not (op in (0x33,0x3b) and w>>25==1)
            assert all(lo<=v<hi for v in future)
            for v in future:
                if v<=pc:
                    seen.add(pc);cut.append((pc,v))
            edges[pc]=future
        for pc in reversed(range(lo,hi,4)):
            potential[pc]=1+max([potential[v] for v in edges[pc] if v>pc] or [0])
        surcharges={}
        for pc,v in cut:
            # If I bounds remaining ordinary visits, every traversal of an edge
            # disallowed by the forward DAG can add at most this many visits.
            surcharges[pc]=max(0,1+potential[v]-potential[pc])
        for pc,vs in edges.items():
            for v in vs:
                fee=surcharges[pc] if v<=pc else 0
                assert 1+potential[v]<=potential[pc]+fee
        visits=ncalls*potential[lo]+sum(BACK[pc]*sur for pc,sur in surcharges.items())
        result[name]={"entries":ncalls,"entry_potential":potential[lo],"visits_bound":visits,
                      "charged_backedges":{hex(pc):[BACK[pc],fee] for pc,fee in surcharges.items()}}
        isum+=visits
    assert seen==set(BACK) and ecalls==set(HASH)|{0x100c}
    # Exactly one verifier call to run; eight FORS climbs share their one call site;
    # the five XMSS calls for each routine are unrolled. wleaf calls memset once.
    unrolled={name:sum(8 if pc==0x1190 else 5 if pc==0x1670 else 1 for pc,x in calls if x==name)
              for name,_ in FUN.values()}
    assert all(name=="entry" or unrolled[name]==n for name,n in FUN.values())
    blocks=sum(n*b for n,b in HASH.values());upper=isum+130*blocks
    assert 5024*blocks<=4121*5232 and upper<=200*5232
    return {"scope":"decoded image CFG; conditional on documented semantic call/edge/HASH bounds and intact returns",
            "visits_bound":isum,"compressions_bound":blocks,"cycles_bound":upper,
            "included_HALT_and_rejection":True,"official_checker":False,"routines":result}

if __name__=="__main__": print(json.dumps(check(),indent=2))
