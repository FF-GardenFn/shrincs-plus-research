"""Local VM and parent-assisted *public* reference for Match15. No checker changes."""
import json,os,shlex,shutil,struct,subprocess,sys
from pathlib import Path
from hashlib import sha256
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/"upperpad"))
from parent import sh
from tree import MASK128,node,physical,parent_frame
sys.path.insert(0,str(ROOT/"root20"))
import rootlab
def runner(d):
    ex=rootlab.runner(d);src=d/"runner.c";s=src.read_text()
    assert s.count("if(sz!=2888)")==1;s=s.replace("if(sz!=2888)","if(sz!=2886 && sz!=2888)")
    src.write_text(s);args=[os.environ.get("HOST_CC","cc"),"-O2","-Wno-deprecated-declarations",str(src)]
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        args+=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():args+=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:args+=["-lcrypto"]
    subprocess.run([*args,"-o",ex],check=True,timeout=24);return ex
run=rootlab.run
def frames(blob):
    a=[];i=0
    while i<len(blob):
        n=struct.unpack_from("<I",blob,i)[0];assert n and n%64==0 and i+4+n<=len(blob)
        a.append(blob[i+4:i+4+n]);i+=4+n
    return a
def pack(frame):return struct.pack("<I",len(frame))+frame
def expand(short):
    if len(short)!=2886:return None
    x=int.from_bytes(short,"little");mask=2**23013-1
    return ((x&mask)|((x&~mask)<<15)).to_bytes(2888,"little")
def completion(short,known):
    if len(short)!=2886 or not 0<=known<32768:return None
    return (int.from_bytes(expand(short),"little")|(known<<23013)).to_bytes(2888,"little")
def shorten(long,known):
    if len(long)!=2888:return None
    x=int.from_bytes(long,"little");lo=2**23013-1
    if x>>23103 or ((x>>23013)&32767)!=known:return None
    return ((x&lo)|((x>>15)&~lo)).to_bytes(2886,"little")
def logical_from_hmsg(first):
    assert len(first)==64 and first[:8]==(3).to_bytes(8,"little")
    w0,w1,_,_=struct.unpack("<4Q",sha256(first).digest());field=(w0>>28)|((w1>>51)<<36)
    return field//16500000%416
def public_verify(ex,baseline,pk,msg,sig):
    if len(pk)!=16 or len(msg)!=32 or len(sig)!=2886:return False,[],None
    old=expand(sig);assert shorten(old,0)==sig
    rr,_,blob=run(ex,baseline,"verify",pk+msg+old,2888,trace=True);oldframes=frames(blob)
    if len(oldframes)<10:return False,oldframes,None
    # A complete terminal suffix consists of exactly the nine layer-3 wireH calls,
    # preceded by the full top WOTS-leaf call. All other early rejections agree.
    tail=oldframes[-9:];leaf=oldframes[-10]
    if len(leaf)!=384 or int.from_bytes(leaf[:8],"little")%65536!=0x3100 or not all(
        len(f)==64 and int.from_bytes(f[:8],"little")%65536==0x3200 and
        ((int.from_bytes(f[:8],"little")>>28)&31)==h for h,f in enumerate(tail)):
        assert rr["exit"]!=0;return False,oldframes,None
    i=logical_from_hmsg(oldframes[0]);j=physical(i)
    val=int.from_bytes(sha256(leaf).digest(),"little");trace=oldframes[:-9]
    for h,f in enumerate(tail):
        a,b=int.from_bytes(f[16:32],"little"),int.from_bytes(f[32:48],"little")
        # Select the transmitted sibling from the unchanged *logical* parent frame.
        sib=(a if ((i>>h)&1) else b)
        cur=node(val,120,132)
        if h==8:
            mask=32767<<16
            assert sib&mask==0
            sib|=cur&mask
        xy=(sib,cur) if j&1 else (cur,sib)
        frame=parent_frame(2,j//2,h,0,xy);trace.append(frame)
        val=int.from_bytes(sha256(frame).digest(),"little");j//=2
    return (val&MASK128).to_bytes(16,"little")==pk,trace,dict(logical=i,physical=physical(i),parent_accepted=rr["exit"]==0,matching_label=(cur>>16)&32767)
