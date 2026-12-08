"""Replay candidate and #156 side by side with synthetic messages and both real/fixed test oracles."""
import argparse, hashlib, json, os, re, shlex, shutil, struct, subprocess, tempfile
from pathlib import Path
from design import HERE,ROOT,SLOTS,sha,generate,pack,base_fields,parent_group,full_wire,old_tail,resolve
import build as jbuild
import codec as joint

def make_runner(tmp):
    src=ROOT/"rv/runner.c";orig=src.read_bytes()
    assert sha(orig)==json.loads((ROOT/"joint39/vectors/receipt.json").read_text())["interpreter_sha256"]
    patched=tmp/"runner.c"
    subprocess.run(["patch","-s","-o",str(patched),str(src),str(HERE/"runner.patch")],check=True,capture_output=True,text=True)
    cc=[os.getenv("CC","cc"),"-O2","-Wall","-Wextra",str(patched)]
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        cc+=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        cc+=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:cc+=["-lcrypto"]
    ex=tmp/"runner";subprocess.run([*cc,"-o",str(ex)],check=True);return ex,sha(patched.read_bytes())

def machine(ex,d,im,mode,abi,inp,oracle="sha256",log=False):
    i,o,q=d/"input",d/"output",d/"queries";i.write_bytes(inp)
    cmd=[str(ex),mode,str(im/(mode+".code")),str(im/(mode+".data")),str(i),str(o),oracle,abi]
    if log:cmd.append(str(q))
    proc=subprocess.run(cmd,capture_output=True,text=True,timeout=38)
    if proc.returncode:raise RuntimeError(proc.stderr+proc.stdout)
    v=json.loads(proc.stdout);seq=q.read_bytes() if log else b""
    assert v["cycles"]==v["instructions_including_ecalls"]-v["calls"]+130*v["compressions"]+3*(v["mul_instructions"]+v["divrem_instructions"])
    if log:assert sha(seq)==v["ordered_query_sha256"]
    return v,o.read_bytes(),seq

def oracle(name,q):
    if name=="sha256":return hashlib.sha256(q).digest()
    assert name=="g39-last" or name=="g39-multiple" or name=="g39-no-message" or name in {f"g39-no-layer{i}" for i in range(4)}
    multi=(name=="g39-multiple")
    if q[0]==14 and (name=="g39-no-message" or (q[1]!=255 and not (multi and q[1]==3))):
        return bytes([255])*32
    if q[0]==5:
        l=q[1];r=q[8]&63;assert l<4
        if name=="g39-no-layer"+str(l) or (r!=63 and not (multi and r==3)):return bytes([255])*32
        w,d=(31,15) if l==3 else (37,18)
        return b"".join((d*(w**k-1)//(w-1)).to_bytes(8,"little") for k in (12,12 if l==3 else 11))+bytes(16)
    return bytes(32)

def counts(log):
    cursor=0;trials=[0]*5
    while cursor<len(log):
        n=int.from_bytes(log[cursor:cursor+4],"little");q=log[cursor+4:cursor+4+n]
        assert len(q)==n and n%64==0 and n;cursor+=4+n
        if q[0]==14:trials[0]+=1
        if q[0]==5:trials[1+q[1]]+=1
    assert cursor==len(log);return trials

def test(write=False):
    (ROOT/".cache").mkdir(exist_ok=True);vp=HERE/"vectors";vp.mkdir(exist_ok=True)
    def keep(p,b):
        if write:p.write_bytes(b)
        else:assert p.read_bytes()==b,p
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=Path(td);new=d/"new";group=d/"parent";meta=generate(new,group)
        assert all(f.read_bytes()==(HERE/"images"/f.name).read_bytes()for f in new.iterdir())
        # The common assembler still reproduces every byte of both historical Joint39 adapters.
        prev=d/"joint";legacy=d/"legacy";jbuild.generate(prev,legacy)
        assert all(f.read_bytes()==(ROOT/"joint39/images"/f.name).read_bytes()for f in prev.iterdir())
        ex,rs=make_runner(d);traces={};edges={}
        def verify(pk,msg,sig,kind="sha256"):
            v,_,native=machine(ex,d,new,"verify","g3307",pk+msg+sig,kind,True)
            parent,first=resolve(sig,msg,lambda q:oracle(kind,q))
            if parent is None:
                assert v["exit"]==1 and first==native
            else:
                b,_,rest=machine(ex,d,group,"verify","group3308",pk+msg+parent,kind,True)
                assert v["exit"]==b["exit"] and native==first+rest
            assert v["compressions"]<=2692 and v["cycles"]<=661400
            return v,counts(native)
        oldv=json.loads((ROOT/"joint39/vectors/receipt.json").read_text())["vectors"]
        for name,v in oldv.items():
            sk,msg,pk=[bytes.fromhex(v[x])for x in ("synthetic_seed_hex","message_hex","public_key_hex")]
            old=joint.expand((ROOT/"joint39/vectors"/(name+".sig")).read_bytes())
            assert sha(old)==v["parent_signature_sha256"]
            k,out,_=machine(ex,d,new,"keygen","g3307",sk);assert k["exit"]==0 and out==pk
            g,gs,_=machine(ex,d,group,"sign","group3308",sk+msg)
            s,sig,_=machine(ex,d,new,"sign","g3307",sk+msg)
            md,ct,hi=old_tail(old)
            assert g["exit"]==s["exit"]==0 and sig==pack(old) and gs==parent_group(old[:SLOTS],md,ct,hi)
            for nm in ("calls","compressions","ordered_query_sha256"):assert g[nm]==s[nm]==v["parent_sign"][nm]
            ev,tries=verify(pk,msg,sig);assert ev["exit"]==0
            b,_,_=machine(ex,d,group,"verify","group3308",pk+msg+gs)
            assert b["exit"]==0
            keep(vp/(name+".sig"),sig)
            traces[name]=dict(synthetic_seed_hex=sk.hex(),message_hex=msg.hex(),public_key_hex=pk.hex(),signature_sha256=sha(sig),parent_signature_sha256=sha(gs),
                              keygen=k,sign=s,grouped_sign=g,verify=ev,grouped_verify=b,trial_counts=tries)
            def flip(z,i):return z[:i]+bytes([z[i]^1])+z[i+1:]
            for nm,p,m,x in (("wrong_key",flip(pk,0),msg,sig),("wrong_msg",pk,flip(msg,0),sig),
                              ("forest_bit",pk,msg,flip(sig,256)),("high_bit",pk,msg,flip(sig,3306))):
                t,tr=verify(p,m,x);assert t["exit"]==1;edges[name+"_"+nm]=dict(exit=t["exit"],calls=t["calls"],trial_counts=tr)
        for kind in ["g39-last","g39-multiple","g39-no-message"]+[f"g39-no-layer{i}" for i in range(4)]:
            v,tr=verify(bytes(16),bytes(32),bytes(3307),kind)
            success=kind in ("g39-last","g39-multiple");assert (v["exit"]==0)==success
            if kind=="g39-last":assert tr==[256,64,64,64,64] and v["compressions"]==2692
            if kind=="g39-multiple":assert tr==[4,4,4,4,4]
            edges[kind]=dict(exit=v["exit"],trial_counts=tr,calls=v["calls"],compressions=v["compressions"],cycles=v["cycles"],transcript_sha256=v["ordered_query_sha256"])
        for r in (978,979,1023):
            sig=bytes(SLOTS)+(r<<69).to_bytes(27,"little")
            t,tr=verify(bytes(16),bytes(32),sig,"g39-last")
            assert t["exit"]==(r>=979) and (t["calls"]==0)==(r>=979)
            edges[f"rank_{r}"]=dict(exit=t["exit"],cycles=t["cycles"],calls=t["calls"])
        raw=full_wire(bytes(SLOTS),0,[9<<19,1<<19,0,0],0)
        t,out,_=machine(ex,d,new,"sign","g3307-pack",raw);assert pack(raw) is None and t["exit"]==1 and t["calls"]==0
        edges["unrepresentable_parent_success"]=dict(exit=t["exit"],calls=t["calls"])
        report=dict(parent=meta["grouped_parent"],official_checker=False,official_score=None,S=meta["S"],A=meta["A"],
                    test_interpreter_sha256=rs,extension_sha256=sha((HERE/"runner.patch").read_bytes()),vectors=traces,edges=edges,
                    reference="Python wire + independent message-gate oracle + pinned public #156 verifier for the selected 64-block. The concatenated ordered queries match the actual candidate verifier byte for byte.")
        keep(vp/"receipt.json",(json.dumps(report,indent=2)+"\n").encode())
        print(json.dumps(dict(S=meta["S"],A=meta["A"],vectors=len(traces),edges=len(edges),worst_fixture_blocks=2692,official_checker=False)))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--write",action="store_true");a=p.parse_args();test(a.write)
