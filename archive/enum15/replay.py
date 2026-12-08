"""Replay the RV decoder against the public reference on both alphabets; no private input."""
import argparse
import hashlib
import itertools
import json
import os
import shlex
import shutil
import struct
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path
from build15 import HERE, ROOT, build, sha
from codec import K, CARRIES, PROFILES, NUM, tables, answer, decode, rank, unrank

PUBLIC = CARRIES
def full_depth(profile):
    """Find an actual legal path taking six binary-search comparisons for every nonfinal digit."""
    L,w,s=profile
    @lru_cache(None)
    def walk(m,s):
        if m==0:
            return (s,) if 0<=s<w else None
        if s<0 or s>(m+1)*(w-1):
            return None
        low=max(0,s-w+3)
        ds=sorted(range(min(w-3,s)+1),key=lambda d:abs(d*(m+1)-s))
        for d in ds:
            l,h,k=low,s,s-d
            steps=0
            while l<h:
                mid=(l+h)//2
                if mid<k:l=mid+1
                else:h=mid
                steps+=1
            if steps==6:
                tail=walk(m-1,s-d)
                if tail is not None:return (d,)+tail
        return None
    result=walk(L-1,s)
    assert result is not None and unrank(profile,rank(profile,result))==result
    return result

def runner(d):
    src=(ROOT/"rv/runner.c").read_bytes()
    assert sha(src)==json.loads((ROOT/"joint39/vectors/receipt.json").read_text())["interpreter_sha256"]
    core,separator,_=src.decode().partition("int main(int argc,char **argv){")
    assert separator
    raw=core+(HERE/"fixture-main.cinc").read_text()
    source=d/"driver.c"
    source.write_text(raw)
    exe=d/"runner"
    args=[os.getenv("HOST_CC","cc"),"-O2","-Wno-deprecated-declarations",str(source)]
    if shutil.which("pkg-config") and subprocess.run(["pkg-config","--exists","libcrypto"]).returncode==0:
        args+=shlex.split(subprocess.check_output(["pkg-config","--cflags","--libs","libcrypto"],text=True))
    elif Path("/opt/homebrew/opt/openssl@3").is_dir():
        args+=["-I/opt/homebrew/opt/openssl@3/include","-L/opt/homebrew/opt/openssl@3/lib","-lcrypto"]
    else:args+=["-lcrypto"]
    subprocess.run([*args,"-o",exe],check=True,timeout=25)
    return exe,sha(src),sha(raw.encode())

def cases():
    tests={}
    def put(name, fn):
        tests[name]=[fn(l,PROFILES[l//2],NUM[l//2]) for l in range(4)]
    def at(r,c,j,hi,target):
        return answer(1+K*r+j,c,hi),target
    put("first",lambda l,p,n: at(0,l,0,0,l))
    put("last",lambda l,p,n: at(n-1,32767,488,2**120-1,PUBLIC))
    put("middle",lambda l,p,n: at(n//2,567,239,2**119,567))
    put("zero-and-zero-slice",lambda l,p,n: (answer(0,l,0 if l==0 else 2**119),PUBLIC))
    put("out-of-range",lambda l,p,n: (answer(K*n+1 if l%2==0 else 2**121-1,0),PUBLIC))
    put("wrong-target",lambda l,p,n: at(n//2,7,0,0,8 if l%2==0 else PUBLIC+1))
    put("480-search-probes",lambda l,p,n: at(rank(p,full_depth(p)),l,488,0,l))
    for name in ("first","middle","last"):
        def special(l,p,n):
            L,w,s=p
            i={"first":0,"middle":L//2,"last":L-1}[name]
            q,r=divmod(s-(w-2),L-1)
            v=[q+(j<r) for j in range(L-1)]
            v.insert(i,w-2)
            return at(rank(p,v),l,0,0,l)
        put("special-"+name,special)
    for j in range(16):
        def sample(l,p,n):
            tag=b"Enum15/public/sample/"+bytes([j,l])
            if j<8:
                return hashlib.sha256(tag).digest(),PUBLIC
            rng=int.from_bytes(hashlib.sha256(tag).digest(),"little")
            c=rng%32768
            return at((rng>>15)%n,c,(rng>>130)%489,(rng>>136),c)
        put("sample-%02d"%j,sample)
    trials=[]
    def first_sha(l,p,n):
        frame=bytearray(hashlib.sha512(b"Enum15/public/first-hit/"+bytes([l])).digest())
        c=(3217*l+1543)%32768
        for i in range((1114882,1114882,1101883,1101883)[l]):
            frame[3:6]=i.to_bytes(3,"little")
            a=hashlib.sha256(frame).digest()
            if decode(l,a,c) is not None:
                trials.append(i+1)
                return a,c
        raise AssertionError("no synthetic hit within the parent's counter range")
    put("sha-fixed-target-first",first_sha)
    return tests,trials

def check_toy():
    seen=0
    for L,w,s in [(3,3,2),(4,4,6),(4,5,9),(5,3,4)]:
        vecs=[v for v in itertools.product(range(w),repeat=L) if sum(v)==s and v.count(w-2)<=1]
        assert len(vecs)==tables(L,w,s)[1]
        for i,v in enumerate(vecs):
            assert unrank((L,w,s),i)==v and rank((L,w,s),v)==i
        seen+=len(vecs)
    return seen

def replay(save=False):
    toy=check_toy()
    tests,trials=cases()
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as tmp:
        d=Path(tmp)
        im=d/"images"
        manifest=build(im)
        for f in ("manifest.json","unrank.code","unrank.data"):
            assert (HERE/"images"/f).read_bytes()==(im/f).read_bytes()
        exe,interpreter,driver=runner(d)
        data=b"".join(a+struct.pack("<Q",t) for records in tests.values() for a,t in records)
        inp,out=d/"in.bin",d/"out.bin"
        inp.write_bytes(data)
        subprocess.run([exe,im/"unrank.code",im/"unrank.data",inp,out],check=True,timeout=18)
        output=out.read_bytes()
        assert len(output)==176*len(tests)
        rows={}
        for i,(label,records) in enumerate(tests.items()):
            mask,cycles,steps,muls,divs,calls=struct.unpack_from("<6Q",output,176*i)
            got=output[176*i+48:176*(i+1)]
            accepted=0
            for l,(a,t) in enumerate(records):
                expect=decode(l,a,None if t==PUBLIC else t)
                segment=got[32*l:32*(l+1)]
                if expect is None:
                    assert segment==bytes(32)
                else:
                    c,v=expect
                    u=int.from_bytes(a[:17],"little")>>15
                    assert rank(PROFILES[l//2],v)==(u-1)//K
                    raw=b"\x01"+struct.pack("<H",c)+bytes(v)
                    assert segment==raw+bytes(32-len(raw))
                    accepted|=1<<l
            assert accepted==mask and calls==0 and divs==4*mask.bit_count()
            rows[label]=dict(accepted_mask=mask,cycles=cycles,instructions=steps,mul=muls,div=divs)
        vectors=HERE/"vectors"
        if save:vectors.mkdir(exist_ok=True)
        for f,b in (("inputs.bin",data),("outputs.bin",output)):
            if save:(vectors/f).write_bytes(b)
            assert (vectors/f).read_bytes()==b
    return dict(command="python3 -B enum15/replay.py",manifest_sha256=sha((HERE/"images/manifest.json").read_bytes()),
                fixture_source_sha256=sha((HERE/"fixture-main.cinc").read_bytes()), replay_sha256=sha(Path(__file__).read_bytes()),
                interpreter_sha256=interpreter,host_driver_sha256=driver,inputs_sha256=sha(data),outputs_sha256=sha(output),
                exhaustive_toy_vectors=toy,synthetic_fixed_target_sha256_trials=trials,cases=rows,
                scope="Four public digest decoders per case. Real and diagnostic digest values; no full signature, universal machine cost bound, or official score.")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--record",action="store_true")
    a=ap.parse_args()
    r=replay(a.record)
    dest=HERE/"vectors/receipt.json"
    if a.record:dest.write_text(json.dumps(r,indent=2)+"\n")
    else:assert r==json.loads(dest.read_text())
    print(len(r["cases"]),"four-layer fixtures; sampled max",max(v["cycles"] for v in r["cases"].values()),
          "cycles; saturated search case",r["cases"]["480-search-probes"]["cycles"])
