"""Local laboratory driver for the repository RV64IM interpreter. The official checker is untouched."""
import json, os, shlex, shutil, subprocess
from pathlib import Path
import hashlib
HERE=Path(__file__).resolve().parent; ROOT=HERE.parent
def sha(b):return hashlib.sha256(b).hexdigest()

def compile_runner(d):
    base=(ROOT/'rv/runner.c').read_bytes()
    assert sha(base)==json.loads((ROOT/'joint39/vectors/receipt.json').read_text())['interpreter_sha256']
    c=base.decode().split('int main(int argc,char **argv){')[0]
    c=c.replace('static int watch_handoff;','static FILE *public_log;\nstatic int watch_handoff;')
    anchor='if(!EVP_DigestUpdate(transcript,sz,4)'
    assert c.count(anchor)==1
    c=c.replace(anchor,'if (public_log && (fwrite(sz,1,4,public_log)!=4 || fwrite(mem+src,1,len,public_log)!=len))stop("trace write");\n                 '+anchor)
    anchor='else if(!strcmp(oracle,"zero"))'
    assert c.count(anchor)==1;c=c.replace(anchor,(HERE/'oracle.cinc').read_text()+'\n             '+anchor)
    c+=(HERE/'main.cinc').read_text()
    src=d/'runner.c';src.write_text(c)
    cc=[os.environ.get('CC','cc'),'-O2','-Wall','-Wextra',str(src)]
    if shutil.which('pkg-config') and subprocess.run(['pkg-config','--exists','libcrypto']).returncode==0:
        cc+=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','libcrypto'],text=True))
    elif Path('/opt/homebrew/opt/openssl@3').is_dir():
        cc+=['-I/opt/homebrew/opt/openssl@3/include','-L/opt/homebrew/opt/openssl@3/lib','-lcrypto']
    else:cc+=['-lcrypto']
    exe=d/'runner';subprocess.run([*cc,'-o',str(exe)],check=True);return exe,sha(c.encode())
def run(ex,d,im,mode,inp,oracle='sha256',sz=2941,trace=False):
    i,o,q=d/'input',d/'output',d/'queries';i.write_bytes(inp);role='sign' if mode=='pack' else mode
    args=[ex,mode,im/(role+'.code'),im/(role+'.data'),i,o,oracle,str(sz)]
    if trace:args.append(q)
    p=subprocess.run(args,capture_output=True,text=True,timeout=38)
    if p.returncode:raise RuntimeError(p.stderr+p.stdout)
    r=json.loads(p.stdout);s=q.read_bytes() if trace else b''
    assert r['cycles']==r['steps']-r['calls']+130*r['blocks']+3*(r['mul']+r['divrem'])
    if trace:assert sha(s)==r['ordered_sha256']
    return r,o.read_bytes(),s
