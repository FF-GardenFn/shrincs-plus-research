"""Run full public RV64IM images on the local diagnostic interpreter; no checker edits."""
import json
import os
import shlex
import shutil
import subprocess
from pathlib import Path
import sys
from model import ROOT
sys.path.insert(0,str(ROOT/'enum15/gate16'))
from gateparent import sha

def runner(d):
    original=(ROOT/"rv/runner.c").read_bytes()
    assert sha(original)==json.loads((ROOT/"joint39/vectors/receipt.json").read_bytes())["interpreter_sha256"]
    core=original.decode().split("int main(int argc,char **argv){")[0]
    def rep(body,old,new):
        assert body.count(old)==1,old
        return body.replace(old,new)
    core=rep(core,"static int watch_handoff;","static FILE *public_log,*public_root;\nstatic int watch_handoff;")
    at="if(!EVP_DigestUpdate(transcript,sz,4)"
    core=rep(core,at,'if(public_log && (fwrite(sz,1,4,public_log)!=4 || fwrite(mem+src,1,len,public_log)!=len))stop("trace write");\n                 '+at)
    # The local diagnostic previously lacked RV64M MULHU. The organizer's semantics are unchanged.
    mark='else if(!word && f==5){v=b?a/b:UINT64_MAX;divrems++;}'
    core=rep(core,mark,'else if(!word && f==3){v=(U)(((unsigned __int128)a*b)>>64);muls++;}\n                '+mark)
    at='else stop("unimplemented M instruction");'
    core=rep(core,at,'else if(word && f==5){W x=(W)a,y=(W)b;v=y?x/y:UINT32_MAX;divrems++;}\n'
                  +'else if(word && f==7){W x=(W)a,y=(W)b;v=y?x%y:x;divrems++;}\n'+at)
    m=(ROOT/"seedstream/main.cinc").read_text()
    m=rep(m,'if(dn || !code_n || (code_n&3))','if(!code_n || (code_n&3) || code_n+dn>=1u<<20)')
    m=rep(m,'sz!=2941 && sz!=2944','sz!=2888')
    m=rep(m,'if(mode<0 || n!=','if(mode<0 || mode>2 || n!=')
    m=rep(m,'if(mode<2){','U db=(memsz-dn)&~15ull;memcpy(mem+db,data,dn);regv[2]=db;\n    if(mode<2){')
    m=rep(m,'memcpy(mem+128,in+48,sz)','memcpy(mem+80,in+48,sz)')
    m=rep(m,'(mode==0?32:128)','(mode==0?32:80)')
    # With a synthetic keygen, export only the final public commitment's 64-byte input.
    # The complete ordered digest and VM prices are still calculated for every keygen call.
    tail='if(public_log && (fwrite(sz,1,4,public_log)!=4 || fwrite(mem+src,1,len,public_log)!=len))stop("trace write");'
    root='if(public_root && len==64 && get(src,8)==0x80003200ULL && get(src+8,8)==0 && (fwrite(sz,1,4,public_root)!=4 || fwrite(mem+src,1,64,public_root)!=64))stop("public root write");'
    core=rep(core,tail,root+tail)
    m=rep(m,'if(mode!=2)stop("only log verifier queries");public_log=fopen(argv[8],"wb");if(!public_log)stop("open trace");','if(mode==0){public_root=fopen(argv[8],"wb");if(!public_root)stop("open public root");}else if(mode==2){public_log=fopen(argv[8],"wb");if(!public_log)stop("open trace");}else stop("verifier or public keygen root only");')
    m=rep(m,'if(public_log && fclose(public_log))stop("close trace");','if((public_log && fclose(public_log)) || (public_root && fclose(public_root)))stop("close trace");')
    source=d/"runner.c";source.write_text(core+m)
    args=[os.environ.get("HOST_CC","cc"),"-O2","-Wno-deprecated-declarations",str(source)]
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        args+=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        args+=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:args+=["-lcrypto"]
    exe=d/"runner";subprocess.run([*args,"-o",exe],check=True,timeout=24)
    return exe

def run(exe,im,role,inp,size=2888,trace=False):
    wd=exe.parent;i,o,q=(wd/n for n in ("in.bin","out.bin","log.bin"))
    i.write_bytes(inp)
    args=[exe,role,im/(role+".code"),im/(role+".data"),i,o,"sha256",str(size)]
    if trace:args.append(q)
    p=subprocess.run(args,capture_output=True,text=True,timeout=38)
    if p.returncode:raise RuntimeError(p.stdout+p.stderr)
    costs=json.loads(p.stdout);data=q.read_bytes() if trace else b""
    assert costs["cycles"]==costs["steps"]-costs["calls"]+130*costs["blocks"]+3*(costs["mul"]+costs["divrem"])
    if trace and role=="verify":assert sha(data)==costs["ordered_sha256"]
    return costs,o.read_bytes(),data
