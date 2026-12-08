"""Build all images, compare two independent verifiers and write or replay public fixtures."""
import argparse,json,os,shlex,shutil,subprocess,tempfile
from pathlib import Path
from design import HERE,ROOT,REV,PIN,PREFIX,WIDTH,LOW,RAD,COUNT,S_BYTES,sha,generate,pack,expand,fields,join
from reference import verify,sha_oracle,le,L,W,V

def compile_runner(d):
    src=ROOT/"rv/runner.c";original=src.read_bytes()
    assert sha(original)==json.loads((ROOT/"joint39/vectors/receipt.json").read_text())["interpreter_sha256"]
    out=d/"runner.c";subprocess.run(["patch","-s","-o",out,src,HERE/"runner.patch"],check=True,capture_output=True)
    cc=[os.environ.get("CC","cc"),"-O2","-Wall","-Wextra",str(out)]
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        cc+=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        cc+=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:cc+=["-lcrypto"]
    exe=d/"runner";subprocess.run([*cc,"-o",str(exe)],check=True);return exe,sha(out.read_bytes())
def machine(ex,d,im,mode,abi,inp,oracle="sha256",log=False):
    i,o,q=d/"input",d/"output",d/"queries";i.write_bytes(inp)
    cmd=[ex,mode,im/(mode+".code"),im/(mode+".data"),i,o,oracle,abi]
    if log:cmd.append(q)
    p=subprocess.run(cmd,capture_output=True,text=True,timeout=38)
    if p.returncode:raise RuntimeError(p.stdout+p.stderr)
    r=json.loads(p.stdout);seq=q.read_bytes() if log else b""
    assert r["cycles"]==r["instructions_including_ecalls"]-r["calls"]+130*r["compressions"]+3*(r["mul_instructions"]+r["divrem_instructions"])
    if log:assert sha(seq)==r["ordered_query_sha256"]
    return r,o.read_bytes(),seq
def fixture_oracle(name,q):
    if name=="sha256":return sha_oracle(q)
    assert name in ("bgs577","bgs578")
    if q[0]!=4:return bytes(32)
    l=q[1]&15;n=L[l];w=W[l];v=(578 if name=="bgs578" and l==3 else V[l])
    vals=[v//n+(j<v%n) for j in range(n)]
    return b"".join(le(sum(x*w**i for i,x in enumerate(xs)),8) for xs in (vals[:n//2],vals[n//2:]))+bytes(16)
def test(write=False):
    vp=HERE/"vectors";vp.mkdir(exist_ok=True);(ROOT/".cache").mkdir(exist_ok=True)
    def keep(path,data):
        if write:path.write_bytes(data)
        else:assert path.read_bytes()==data,path
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        d=Path(td);im=d/"compact";core=d/"v577";par=d/"v578";meta=generate(im,core,par)
        assert all((HERE/"images"/p.name).read_bytes()==p.read_bytes() for p in im.iterdir())
        ex,rs=compile_runner(d);vecs={};edges={}
        def agree(pk,msg,sig,kind="sha256"):
            native,_,stream=machine(ex,d,im,"verify","c14-2981",pk+msg+sig,kind,True)
            ref=[];valid=verify(pk,msg,sig,lambda q:fixture_oracle(kind,q),ref)
            seq=b"".join(le(len(q),4)+q for q in ref)
            if seq!=stream:
                i=next((i for i,(x,y) in enumerate(zip(seq,stream)) if x!=y),min(len(stream),len(seq)))
                raise AssertionError(f"verifier transcript differs at byte {i}, reference bytes={len(seq)}, machine bytes={len(stream)}")
            assert native["exit"]==int(not valid)
            assert native["compressions"]==sum(len(q)//64 for q in ref)<=2445
            assert native["cycles"]<=596200
            return native
        for name in ("ascending","tagged"):
            f=json.loads((ROOT/"vectors"/(name+".json")).read_text())
            sk,msg=[bytes.fromhex(f[k]) for k in ("sk","message")]
            k,pk,_=machine(ex,d,im,"keygen","c14-2981",sk);assert k["exit"]==0
            s,sig,_=machine(ex,d,im,"sign","c14-2981",sk+msg);assert s["exit"]==0
            t,full,_=machine(ex,d,core,"sign","bgs2982",sk+msg);assert t["exit"]==0
            assert pack(full)==sig and expand(sig)==full and len(sig)==S_BYTES
            assert all(t[j]==s[j] for j in ("calls","compressions","ordered_query_sha256"))
            v=agree(pk,msg,sig);assert v["exit"]==0 and v["compressions"]==2445
            corev,_,_=machine(ex,d,core,"verify","bgs2982",pk+msg+full)
            assert corev["exit"]==0 and corev["ordered_query_sha256"]==v["ordered_query_sha256"] and corev["compressions"]==2445
            keep(vp/(name+".sig"),sig)
            vecs[name]=dict(synthetic_seed_hex=sk.hex(),message_hex=msg.hex(),public_key_hex=pk.hex(),signature_sha256=sha(sig),expanded_sha256=sha(full),counters=fields(full),keygen=k,sign=s,verify=v,expanded_sign=t,expanded_verify=corev)
            for lab,pos in (("node",16),("tail",PREFIX),("pad",PREFIX-1)):
                mask=128 if lab=="pad" else 1
                b=bytearray(sig);b[pos]^=mask
                z=agree(pk,msg,bytes(b));assert z["exit"]==1
                if lab=="pad":assert z["calls"]==0
                edges[name+"_"+lab]=dict(exit=z["exit"],calls=z["calls"],cycles=z["cycles"])
            for lab,p,m in (("public_key",bytes([pk[0]^1])+pk[1:],msg),("message",pk,bytes([msg[0]^1])+msg[1:])):
                z=agree(p,m,sig);assert z["exit"]==1
                edges[name+"_"+lab]=dict(exit=z["exit"],calls=z["calls"],cycles=z["cycles"])
        pk=bytes(16);msg=bytes(32)
        for kind in ("bgs577","bgs578"):
            z=agree(pk,msg,bytes(S_BYTES),kind)
            old,_,_=machine(ex,d,par,"verify","bgs2982",pk+msg+bytes(2982),kind)
            assert (z["exit"],old["exit"])==((0,1) if kind=="bgs577" else (1,0))
            assert (z["compressions"] if kind=="bgs577" else old["compressions"])==(2445 if kind=="bgs577" else 2446)
            edges[kind]=dict(candidate=z,parent=old)
        for rank in (COUNT-1,COUNT,2**17-1):
            sig=bytes(PREFIX)+(rank<<95).to_bytes(14,"little")
            z=agree(pk,msg,sig,"bgs577");assert (z["exit"]==0)==(rank<COUNT) and (z["calls"]==0)==(rank>=COUNT)
            edges[f"rank_{rank}"]=dict(exit=z["exit"],calls=z["calls"],cycles=z["cycles"])
        hi=[rad*(1<<LOW)-1 for rad in RAD]
        for bad in [-1,*range(5)]:
            ctr=hi.copy()
            if bad>=0:ctr[bad]+=1
            full=bytes(PREFIX)+join(ctr,WIDTH).to_bytes(15,"little")
            z,out,_=machine(ex,d,im,"sign","c14-pack",full)
            assert z["calls"]==0 and z["exit"]==int(bad>=0)
            if bad<0:assert out==pack(full) and expand(out)==full
            else:assert pack(full) is None
            edges[f"signer_upper_{bad}"]=dict(exit=z["exit"],calls=z["calls"],cycles=z["cycles"])
        report=dict(source_revision=REV,source_archive_sha256=PIN,S=S_BYTES,A=meta["A"],official_checker=False,official_score=None,runner_sha256=rs,runner_patch_sha256=sha((HERE/"runner.patch").read_bytes()),command="python3 -B bgs37/compact190/replay.py",vectors=vecs,edges=edges)
        keep(vp/"receipt.json",(json.dumps(report,indent=2)+"\n").encode())
        print(json.dumps(dict(S=S_BYTES,A=meta["A"],vectors=len(vecs),edges=len(edges),exact_blocks=2445,official_score=None)))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--write",action="store_true");a=p.parse_args();test(a.write)
