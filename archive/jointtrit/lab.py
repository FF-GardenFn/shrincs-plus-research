"""Independent local RV64IM replay; never invokes or changes the official checker."""
import hashlib, json, os, shlex, shutil, subprocess
from pathlib import Path
from core import ROOT, make
from wire import pack, expand
D = ROOT/'.cache/jointtrit-core'
V = ROOT/'jointtrit/vectors'
def sha(b):
    return hashlib.sha256(b).hexdigest()
def runner(d):
    base = (ROOT/'rv/runner.c').read_text()
    assert sha(base.encode()) == json.loads((ROOT/'joint39/vectors/receipt.json').read_text())['interpreter_sha256']
    base = base.split('int main(int argc,char **argv){')[0]
    base = base.replace('static int watch_handoff;', 'static FILE *public_log;\nstatic int watch_handoff;')
    anchor = 'if(!EVP_DigestUpdate(transcript,sz,4)'
    assert base.count(anchor) == 1
    base = base.replace(anchor, 'if(public_log && (fwrite(sz,1,4,public_log)!=4 || fwrite(mem+src,1,len,public_log)!=len))stop("trace write");\n                 '+anchor)
    anchor='else if(!strcmp(oracle,"zero"))'
    assert base.count(anchor)==1
    base=base.replace(anchor, (ROOT/'jointtrit/last.cinc').read_text()+'\n             '+anchor)
    main = (ROOT/'seedstream/main.cinc').read_text()
    def edit(a,b):
        nonlocal main
        assert main.count(a)==1
        main=main.replace(a,b)
    edit('if(dn || !code_n || (code_n&3))','if(!code_n || (code_n&3) || code_n+dn>=1u<<20)')
    edit('sz!=2941 && sz!=2944','sz!=2934 && sz!=2935')
    edit('if(mode<0 || n!=','if(mode<0 || mode>2 || n!=')
    edit('if(mode<2){','U db=(memsz-dn)&~15ull;memcpy(mem+db,data,dn);regv[2]=db;\n    if(mode<2){')
    src=d/'runner.c'; src.write_text(base+main)
    cc=[os.environ.get('CC','cc'),'-O2','-Wall','-Wextra',str(src)]
    if shutil.which('pkg-config') and subprocess.run(['pkg-config','--exists','libcrypto']).returncode==0:
        cc+=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','libcrypto'],text=True))
    elif Path('/opt/homebrew/opt/openssl@3').is_dir():
        cc+=['-I/opt/homebrew/opt/openssl@3/include','-L/opt/homebrew/opt/openssl@3/lib','-lcrypto']
    else:cc+=['-lcrypto']
    ex=d/'runner';subprocess.run([*cc,'-o',str(ex)],check=True,timeout=30);return ex

def run(ex,im,role,inp,size,trace=False,oracle='sha256'):
    d=ex.parent
    src,out,q=(d/name for name in ('input','output','queries'));src.write_bytes(inp)
    args=[ex,role,im/(role+'.code'),im/(role+'.data'),src,out,oracle,str(size)]
    if trace:args.append(q)
    p=subprocess.run(args,text=True,capture_output=True,timeout=38)
    if p.returncode:raise RuntimeError(p.stderr+p.stdout)
    r=json.loads(p.stdout)
    assert r['cycles']==r['steps']-r['calls']+130*r['blocks']+3*(r['mul']+r['divrem'])
    data=q.read_bytes() if trace else b''
    if trace: assert sha(data)==r['ordered_sha256']
    return r,out.read_bytes(),data

def core_vector(ex,im,sk,msg):
    k,pk,_=run(ex,im,'keygen',sk,2935)
    s,full,_=run(ex,im,'sign',sk+msg,2935)
    assert k['exit']==0 and s['exit']==0 and len(pk)==16 and len(full)==2935
    short=pack(full);assert short is not None and len(short)==2934 and expand(short)==full
    v,_,queries=run(ex,im,'verify',pk+msg+expand(short),2935,True)
    assert v['exit']==0
    return short,pk,queries,dict(keygen=k,sign=s,verify=v)
if __name__=='__main__':
    D.mkdir(parents=True,exist_ok=True)
    im=make(D/'images'); ex=runner(D)
    msg=bytes(range(31,-1,-1));sig,pk,q,rs=core_vector(ex,im,bytes(range(32)),msg)
    (D/'demo.sig').write_bytes(sig)
    print(json.dumps(dict(bytes=len(sig),pk=pk.hex(),signature_sha256=sha(sig),roles=rs),indent=2))
