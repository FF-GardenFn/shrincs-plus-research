"""Cross-check exact committed images against independent Python and fixed public vectors."""
import argparse, hashlib, json, os, shlex, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"ref"))
import reference as ref
from params import S, work

def build_runner():
    exe=ROOT/".cache/rv-runner";exe.parent.mkdir(exist_ok=True)
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        flags=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        flags=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:
        flags=["-lcrypto"]
    subprocess.run([os.getenv("CC","cc"),"-O2","-Wall","-Wextra",str(ROOT/"rv/runner.c"),*flags,"-o",str(exe)],check=True)
    return exe

def run(exe, dest, mode, inp, oracle="sha256"):
    im=ROOT/"rv/images";fin=dest/"input";fout=dest/"output";fin.write_bytes(inp)
    cmd=[str(exe),mode,str(im/(mode+".code")),str(im/(mode+".data")),str(fin),str(fout),oracle]
    trace=json.loads(subprocess.check_output(cmd,text=True))
    assert trace["compressions"]==work()[mode+"_compressions"]
    assert trace["cycles"]==trace["instructions_including_ecalls"]-trace["calls"]+3*trace["mul_instructions"]+130*trace["compressions"]
    assert trace["cycles"]<1<<36
    if mode=="verify": assert trace["cycles"]<=200*S and 5024*trace["compressions"]<=4121*S
    return trace,fout.read_bytes()

def check(recompute=False):
    manifest=json.loads((ROOT/"rv/images/manifest.json").read_text())
    for name,im in manifest["images"].items():
        for ext in ("code","data"):
            data=(ROOT/"rv/images"/(name+"."+ext)).read_bytes()
            assert hashlib.sha256(data).hexdigest()==im[ext+"_sha256"]
    meta=json.loads((ROOT/"vectors/ascending.json").read_text())
    key,msg,pk=(bytes.fromhex(meta[x]) for x in ("sk","message","pk"))
    sig=(ROOT/"vectors"/meta["signature_file"]).read_bytes()
    assert hashlib.sha256(sig).hexdigest()==meta["signature_sha256"] and len(sig)==S
    ex=build_runner(); traces={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        dest=Path(tmp)
        traces["keygen"],p=run(ex,dest,"keygen",key)
        assert p==pk and traces["keygen"]["exit"]==0
        traces["sign"],s=run(ex,dest,"sign",key+msg)
        assert s==sig and traces["sign"]["exit"]==0
        def flip(raw,off):
            b=bytearray(raw);b[off]^=128;return bytes(b)
        def case(name,m,k,sg,want):
            o=ref.Oracle();assert ref.verify(o,k,m,sg)==want
            t,_=run(ex,dest,"verify",k+m+sg)
            assert (t["exit"]==0)==want and (o.calls,o.blocks)==(t["calls"],t["compressions"])
            traces[name]=t
        case("valid",msg,pk,sig,True)
        case("changed_pk",msg,flip(pk,0),sig,False)
        case("changed_message",flip(msg,17),pk,sig,False)
        for off in (0,16,32,16+8*17*16,16+8*17*16+29*16,S-1):
            case("signature_bit_"+str(off),msg,pk,flip(sig,off),False)
        assert not ref.verify(ref.Oracle(),pk,msg,sig[:-1])
        assert not ref.verify(ref.Oracle(),pk,msg,sig+b"\x00")
        for oracle,byte in (("zero",0),("ones",255)):
            constant=bytes([byte])*16
            t,_=run(ex,dest,"verify",constant+msg+sig,oracle)
            assert t["exit"]==0;traces[oracle+"_oracle"]=t
        if recompute:
            o=ref.Oracle();assert ref.keygen(o,key)==pk
            assert [o.calls,o.blocks]==meta["calls_then_compressions"]["keygen"]
            o=ref.Oracle();assert ref.sign(o,key,msg)==sig
            assert [o.calls,o.blocks]==meta["calls_then_compressions"]["sign"]
        other=json.loads((ROOT/"vectors/tagged.json").read_text())
        sk2,m2,p2=(bytes.fromhex(other[x]) for x in ("sk","message","pk"))
        sig2=(ROOT/"vectors"/other["signature_file"]).read_bytes()
        assert hashlib.sha256(sig2).hexdigest()==other["signature_sha256"] and len(sig2)==S
        traces["tagged_keygen"],p=run(ex,dest,"keygen",sk2)
        assert p==p2 and traces["tagged_keygen"]["exit"]==0 and p!=pk
        traces["tagged_sign"],s=run(ex,dest,"sign",sk2+m2)
        assert s==sig2 and traces["tagged_sign"]["exit"]==0
        case("tagged_valid",m2,p2,sig2,True)
        case("cross_key",m2,pk,sig2,False)
        if recompute:
            assert ref.keygen(ref.Oracle(),sk2)==p2 and ref.sign(ref.Oracle(),sk2,m2)==sig2
    return dict(official_checker=False,oracle_unless_specified="SHA-256",traces=traces)

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--recompute",action="store_true")
    ap.add_argument("--receipt",type=Path);args=ap.parse_args();result=check(args.recompute)
    text=json.dumps(result,indent=2)+"\n"
    if args.receipt:args.receipt.write_text(text)
    print(text,end="")
