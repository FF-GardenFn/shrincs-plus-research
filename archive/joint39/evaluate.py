"""Focused local RV checks. Compare full outputs/transcripts, including parent state at verifier word 1."""
import argparse, json, os, shlex, shutil, subprocess, tempfile
from pathlib import Path
from codec import HERE,ROOT,ALLOWED,SLOTS,bits,compact,expand
from build import generate,digest

def runner():
    ex=ROOT/".cache/joint39-runner"
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        flags=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        flags=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:flags=["-lcrypto"]
    subprocess.run([os.getenv("CC","cc"),"-O2","-Wall","-Wextra",str(ROOT/"rv/runner.c"),*flags,"-o",str(ex)],check=True)
    return ex
def machine(ex,d,im,mode,tag,inp):
    i,o=d/"input",d/"output";i.write_bytes(inp)
    proc=subprocess.run([str(ex),mode,str(im/(mode+".code")),str(im/(mode+".data")),str(i),str(o),"sha256",tag],
                        capture_output=True,text=True,check=True,timeout=38)
    v=json.loads(proc.stdout)
    assert v['cycles']==v['instructions_including_ecalls']-v['calls']+3*(v['mul_instructions']+v['divrem_instructions'])+130*v['compressions']
    return v,o.read_bytes()
def flip(x,i):return x[:i]+bytes([x[i]^1])+x[i+1:]
def test(write=False):
    (ROOT/".cache").mkdir(exist_ok=True)
    vp=HERE/"vectors";vp.mkdir(exist_ok=True)
    def keep(p,b):
        if write:p.write_bytes(b)
        else:assert p.read_bytes()==b,p
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        tmp=Path(tmp);base=tmp/"base";new=tmp/"new";meta=generate(new,base)
        for f in new.iterdir():assert f.read_bytes()==(HERE/"images"/f.name).read_bytes(),f.name
        ex=runner();traces={};edges={}
        for label in ("ascending","tagged"):
            fix=json.loads((ROOT/"vectors"/(label+".json")).read_text())
            sk,msg=bytes.fromhex(fix["sk"]),bytes.fromhex(fix["message"])
            k,pk=machine(ex,tmp,base,"keygen","a39",sk)
            assert k["exit"]==0 and (new/"keygen.code").read_bytes()==(base/"keygen.code").read_bytes()
            ps,old=machine(ex,tmp,base,"sign","a39",sk+msg)
            cs,sig=machine(ex,tmp,new,"sign","joint39",sk+msg)
            assert ps["exit"]==cs["exit"]==0 and len(sig)==3311 and sig==compact(old) and old==expand(sig)
            pv,_=machine(ex,tmp,base,"verify","a39",pk+msg+old)
            cv,_=machine(ex,tmp,new,"verify","joint39",pk+msg+sig)
            assert pv["exit"]==cv["exit"]==0
            for left,right in ((ps,cs),(pv,cv)):
                for key in ("compressions","calls","ordered_query_sha256"):assert left[key]==right[key],key
            for key in ("handoff_ram_sha256","handoff_regs_sha256"):
                assert pv[key] and pv[key]==cv[key],key
            keep(vp/(label+".sig"),sig)
            traces[label]=dict(synthetic_seed_hex=sk.hex(),message_hex=msg.hex(),public_key_hex=pk.hex(),
                               signature_sha256=digest(sig),parent_signature_sha256=digest(old),
                               parent_keygen=k,parent_sign=ps,sign=cs,parent_verify=pv,verify=cv)
            for name,inp in (("wrong_key",flip(pk,0)+msg+sig),("wrong_message",pk+flip(msg,0)+sig),
                             ("changed_forest",pk+msg+flip(sig,20)),("changed_chain_bit",pk+msg+flip(sig,-1+len(sig)))):
                t,_=machine(ex,tmp,new,"verify","joint39",inp);assert t["exit"]==1,name
                edges[label+"_"+name]=dict(exit=t["exit"],calls=t["calls"])
        # Non-honest raw inputs test the boundary; no full tree signing or search for a rare event.
        body=bytes((i*53+7)%256 for i in range(SLOTS))
        for rank in (0,219,220,501,977,978,979,1023):
            tail=(int.from_bytes(bytes([0xa5])*31,"little")&~(1023<<101))|(rank<<101)
            sig=body+tail.to_bytes(31,"little");old=expand(sig)
            if rank>=979:
                v,_=machine(ex,tmp,new,"verify","joint39",bytes(48)+sig)
                assert old is None and v["exit"]==1 and v["calls"]==0
                edges["rank_"+str(rank)]=dict(exit=v["exit"],calls=v["calls"]);continue
            assert compact(old)==sig
            q,out=machine(ex,tmp,new,"sign","joint39-pack",old)
            assert q["exit"]==q["calls"]==0 and out==sig
            p,_=machine(ex,tmp,base,"verify","a39",bytes(48)+old);v,_=machine(ex,tmp,new,"verify","joint39",bytes(48)+sig)
            assert p["handoff_ram_sha256"]==v["handoff_ram_sha256"] and p["handoff_regs_sha256"]==v["handoff_regs_sha256"]
            edges["rank_"+str(rank)]=dict(pack_cycles=q["cycles"],verify_overhead=v["cycles"]-p["cycles"])
        # h0=9, h1=1 violates 5*sum+3*d <=45; clear both parent zero padding bits.
        raw=body+((9<<44)|(1<<67)).to_bytes(32,"little")
        for key,tag,x in (("unrepresentable","joint39-pack",raw),("parent_failure","joint39-fail",bytes(3312))):
            t,_=machine(ex,tmp,new,"sign",tag,x);assert t["exit"]==1 and t["calls"]==0
            edges[key]=dict(exit=t["exit"],calls=t["calls"])
        receipt=dict(official_checker=False,parent=meta["parent"],S=meta["S"],A=meta["A"],oracle="SHA-256 of the padded query",
                     interpreter_sha256=digest((ROOT/"rv/runner.c").read_bytes()),vectors=traces,edges=edges)
        keep(vp/"receipt.json",(json.dumps(receipt,indent=2)+"\n").encode())
        print(json.dumps(dict(S=3311,A=meta["A"],vectors=len(traces),edge_checks=len(edges),official_checker=False)))
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--write",action="store_true");a=p.parse_args();test(a.write)
