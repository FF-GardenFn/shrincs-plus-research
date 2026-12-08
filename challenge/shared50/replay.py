"""SHA-256 component vectors, counted public queries, toy exhaustive inverses and an RV boundary case."""
import argparse, hashlib, itertools, json, os, shlex, shutil, struct, subprocess, tempfile
from pathlib import Path
from codec import RANGES, BUDGET, COUNTER_STATES, HIGH_BASES, LOW_BITS, S, capacity, rows, encode, recover, pack, unpack
from screen import LAYERS, HIT
from build import HERE, ROOT, build, sha

def bits(label):
    return int.from_bytes(hashlib.sha256(label).digest(),"little")

def frames(label):
    # Fixed public child-root contexts isolate the changed WOTS search from the forest and Merkle walk.
    res=[]
    for i in range(4):
        def field(tag):return bits(label+bytes([i])+tag)
        left,right=field(b"left")%2**129,field(b"right")%2**129
        leaf=field(b"leaf")%(512,512,1024,416)[i]
        tree=field(b"tree")%2**(28,19,9,0)[i]
        head=4|(i<<8)|(leaf<<12)|((left>>128)<<48)|((right>>128)<<49)
        words=(head,tree,left%2**64,(left>>64)%2**64,right%2**64,(right>>64)%2**64,0,0)
        res.append(struct.pack("<8Q",*words))
    return res

def query(base,c):
    return base[:3]+c.to_bytes(3,"little")+base[6:]

def decode_digits(layer,digest):
    L,w,v=LAYERS[layer]; half=L//2;box=w**half
    u=int.from_bytes(digest[:8],"little");v1=int.from_bytes(digest[8:17],"little")
    if u>=box or v1>=HIT*box:return None
    digits=[]
    for x in (u,v1%box):
        for _ in range(half):
            x,d=divmod(x,w);digits.append(d)
    return bytes(digits) if sum(digits)==v and digits.count(w-2)<=1 else None

def forced_answers():
    out=[]
    for L,w,v in LAYERS:
        d=[v//L+(i<v%L) for i in range(L)]
        x,y=(sum(d[i+j]*w**j for j in range(L//2)) for i in (0,L//2))
        out.append(x.to_bytes(8,"little")+(y+(HIT-1)*w**(L//2)).to_bytes(9,"little")+bytes(15))
    return out

def runner(d):
    original=(ROOT/"rv/runner.c").read_bytes()
    assert sha(original)==json.loads((ROOT/"joint39/vectors/receipt.json").read_text())["interpreter_sha256"]
    core=original.decode().split("int main(int argc,char **argv){")[0]
    def one(old,new):
        nonlocal core
        assert core.count(old)==1;core=core.replace(old,new)
    one("static int watch_handoff;","static U fixctr[4];static unsigned char fixans[4][32];\nstatic int watch_handoff;")
    one('else stop("unimplemented M instruction");','else if(word && f==5){W x=(W)a,y=(W)b;v=y?x/y:UINT32_MAX;divrems++;}\n'+
        'else if(word && f==7){W x=(W)a,y=(W)b;v=y?x%y:x;divrems++;}\nelse stop("unimplemented M instruction");')
    one('else if(!strcmp(oracle,"zero"))', 'else if(!strcmp(oracle,"known")) {U h=get(src,8), l=(h>>8)&15,c=(h>>24)&0xffffff;'+
        'if((h&255)!=4 || l>=4)stop("wrong hash frame");if(c>=fixctr[l])memcpy(digest,fixans[l],32);else memset(digest,255,32);}\n'+
        'else if(!strcmp(oracle,"zero"))')
    code=core+(HERE/"fixture-main.cinc").read_text()
    f=d/"driver.c";f.write_text(code);exe=d/"runner"
    args=[os.getenv("HOST_CC","cc"),"-O2","-Wno-deprecated-declarations",str(f)]
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        args+=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        args+=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:args+=["-lcrypto"]
    subprocess.run([*args,"-o",exe],check=True,timeout=25)
    return exe,sha(original),sha(code.encode())

def exhaustive():
    tuples=accepted=0
    for rs,b in [((3,4,2),3),((3,4,2),5),((3,4,2),8),((1,4,1,3),6)]:
        for xs in itertools.product(*(range(r) for r in rs)):
            calls=[]
            def pred(pref,c):
                calls.append(c)
                return c==xs[len(pref)] or (c>xs[len(pref)] and (sum(pref)+c)%2==0)
            s=encode(xs,rs,b);assert recover(s,pred,rs,b)==xs and len(calls)<=b
            tuples+=1
        for s in range(capacity(rs,b)):
            for mask in range(16):
                out=recover(s,lambda pref,c:(mask>>(c%4))&1,rs,b)
                if out is not None:
                    assert encode(out,rs,b)==s
                    accepted+=1
    return {"tuples":tuples,"accepted_state_predicate_pairs":accepted}

def replay(save=False):
    vdir=HERE/"vectors"
    if save:vdir.mkdir(exist_ok=True)
    cases={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d=Path(tmp);im=d/"images";manifest=build(im)
        assert json.loads((HERE/"images/manifest.json").read_text())==manifest
        for n in ("code","data"):
            assert (im/("recovery."+n)).read_bytes()==(HERE/"images"/("recovery."+n)).read_bytes()
        exe,original,driver=runner(d);answers=forced_answers()
        for label in ("ascending","tagged","all-50","no-hit","reserved"):
            tag=("Shared50 component: "+label).encode();fs=frames(tag); known=label in ("all-50","no-hit")
            xs=[]
            if label in ("ascending","tagged"):
                for i,base in enumerate(fs):
                    x=next(c for c in range(RANGES[i]) if decode_digits(i,hashlib.sha256(query(base,c)).digest()) is not None)
                    xs.append(x)
                state=encode(tuple(xs))
            elif label=="all-50":
                rs,b=RANGES,BUDGET
                while rs:
                    k,start,w,_=next(r for r in reversed(rows(rs,b)) if r[2])
                    xs.append(start); rs,b=rs[1:],b-k
                state=encode(tuple(xs));assert state==0
            elif label=="no-hit":xs=[2**24]*4;state=0
            else:state=COUNTER_STATES
            hist=hashlib.sha256();public=[];digits=[]
            def pred(prefix,c):
                i=len(prefix);q=query(fs[i],c);public.append((i,c));hist.update(struct.pack("<I",len(q))+q)
                digest=(answers[i] if c>=xs[i] else b"\xff"*32) if known else hashlib.sha256(q).digest()
                result=decode_digits(i,digest)
                if result is not None:digits.append(result)
                return result is not None
            got=recover(state,pred)
            inp=d/"input";out=d/"output";fix=d/"oracle"
            inp.write_bytes(struct.pack("<Q",state)+b"".join(fs))
            if known:fix.write_bytes(struct.pack("<4Q",*xs)+b"".join(answers))
            res=subprocess.run([exe,im/"recovery.code",im/"recovery.data",inp,"known" if known else "sha256",fix,out],
                capture_output=True,text=True,timeout=12)
            if res.returncode:raise RuntimeError(res.stderr+res.stdout)
            measured=json.loads(res.stdout)
            assert measured["exit"]==(got is None) and measured["calls"]==measured["blocks"]==len(public)<=50
            assert measured["trace"]==hist.hexdigest()
            row=dict(counter_state=state,counters=got,measured=measured)
            if got is not None:
                assert tuple(xs)==got and encode(got)==state
                blob=out.read_bytes(); vals=struct.unpack_from("<5Q",blob)
                assert vals[:4]==got and all(blob[40+24*i:40+24*i+len(ds)]==ds for i,ds in enumerate(digits))
                row["remaining_slots"]=vals[-1]
                if label=="all-50":assert vals[-1]==0 and len(public)==50
                if not known:
                    highs=tuple(bits(tag+b"h"+j.to_bytes(2,"little"))%r for j,r in enumerate(HIGH_BASES))
                    lows=tuple(bits(tag+b"l"+j.to_bytes(2,"little"))%(2**r) for j,r in enumerate(LOW_BITS))
                    wire=pack(got,highs,lows)
                    assert len(wire)==S and unpack(wire)==(state,highs,lows)
                    vp=vdir/(label+".wire")
                    if save:vp.write_bytes(wire)
                    assert vp.read_bytes()==wire
                    row.update(wire_sha256=sha(wire),sha256_signer_search_queries=sum(x+1 for x in xs))
            cases[label]=row
    assert unpack(bytes(S-1)) is None and unpack(b"\xff"*S) is None
    return dict(command="python3 -B shared50/replay.py",parent_revision="1c9a69efa50180c93d497817654399e11216bea0",
        component_manifest=manifest,interpreter_sha256=original,test_driver_sha256=driver,exhaustive=exhaustive(),cases=cases,
        scope="Two real SHA-256 WOTS search/recovery examples on supplied public child roots and two codec wire fixtures. They are not complete signatures. The forced boundary uses a synthetic oracle; no official score.")

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--write-vectors",action="store_true");args=p.parse_args();r=replay(args.write_vectors)
    path=HERE/"vectors/receipt.json"
    if args.write_vectors:path.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(path.read_text())==json.loads(json.dumps(r))
    print({k:(v["measured"]["calls"],v["measured"]["cycles"]) for k,v in r["cases"].items()})
