"""Run the synthetic public ABI against the independent local RV interpreter."""
import json,os,shlex,shutil,subprocess
from pathlib import Path
from parent import HERE,ROOT,sha

def runner(d):
    base=(ROOT/'rv/runner.c').read_text();assert sha(base.encode())==json.loads((ROOT/'joint39/vectors/receipt.json').read_bytes())['interpreter_sha256']
    c=base.split('int main(int argc,char **argv){')[0]
    def rep(s,a,b):assert s.count(a)==1,a;return s.replace(a,b)
    c=rep(c,'static int watch_handoff;','static FILE *public_log;\nstatic int watch_handoff;')
    at='if(!EVP_DigestUpdate(transcript,sz,4)'
    c=rep(c,at,'if(public_log && (fwrite(sz,1,4,public_log)!=4 || fwrite(mem+src,1,len,public_log)!=len))stop("trace write");\n                 '+at)
    at='else stop("unimplemented M instruction");'
    c=rep(c,at,'else if(word && f==5){W x=(W)a,y=(W)b;v=y?x/y:UINT32_MAX;divrems++;}\n                else if(word && f==7){W x=(W)a,y=(W)b;v=y?x%y:x;divrems++;}\n                '+at)
    m=(ROOT/'seedstream/main.cinc').read_text()
    m=rep(m,'if(dn || !code_n || (code_n&3))','if(!code_n || (code_n&3) || code_n+dn>=1u<<20)')
    m=rep(m,'sz!=2941 && sz!=2944','sz!=2927 && sz!=2928')
    m=rep(m,'mode==3?2944:','mode==3?2928:')
    m=rep(m,'memcpy(mem+128,in,2944);pc=4096+1215*4','memcpy(mem+80,in,2928);pc=4096+7*4')
    m=rep(m,'if(mode<2){','U db=(memsz-dn)&~15ull;memcpy(mem+db,data,dn);regv[2]=db;\n    if(mode<2){')
    m=rep(m,'memcpy(mem+128,in+48,sz)','memcpy(mem+80,in+48,sz)')
    m=rep(m,'(mode==0?32:128)','(mode==0?32:80)')
    src=d/'runner.c';src.write_text(c+m)
    args=[os.environ.get('CC','cc'),'-O2','-Wall','-Wextra',str(src)]
    if shutil.which('pkg-config') and subprocess.run(['pkg-config','--exists','libcrypto']).returncode==0:
        args+=shlex.split(subprocess.check_output(['pkg-config','--cflags','--libs','libcrypto'],text=True))
    elif Path('/opt/homebrew/opt/openssl@3').is_dir():args+=['-I/opt/homebrew/opt/openssl@3/include','-L/opt/homebrew/opt/openssl@3/lib','-lcrypto']
    else:args+=['-lcrypto']
    ex=d/'runner';subprocess.run([*args,'-o',ex],check=True,timeout=30);return ex
def run(ex,im,role,src,sz,trace=False):
    d=ex.parent;i,o,q=(d/n for n in ('input','output','queries'));i.write_bytes(src)
    image='sign' if role=='pack' else role
    args=[ex,role,im/(image+'.code'),im/(image+'.data'),i,o,'sha256',str(sz)]
    if trace:args.append(q)
    p=subprocess.run(args,capture_output=True,text=True,timeout=38)
    if p.returncode:raise RuntimeError(p.stderr+p.stdout)
    r=json.loads(p.stdout);data=q.read_bytes() if trace else b''
    assert r['cycles']==r['steps']-r['calls']+130*r['blocks']+3*(r['mul']+r['divrem'])
    if trace:assert sha(data)==r['ordered_sha256']
    return r,o.read_bytes(),data
