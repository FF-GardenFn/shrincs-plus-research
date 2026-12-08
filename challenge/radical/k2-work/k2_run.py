"""Wrapper for the suffix transfer. Bounds compare exact integers/rationals;
binary64 positive dot products get a conservative multiplicative/additive pad."""
from fractions import Fraction as Q
from pathlib import Path
from math import prod
from collections import namedtuple
from functools import lru_cache as memo
import os,subprocess,tempfile
from occupancy import L,T,U,C,mass,GATE,ALLOW,count,ceil,binrow
from k2_local import loc
from line_model import moment
from neighbours import cost
W=Path(__file__).resolve().parent
# Put caches in a private temp directory, not alongside the delivered sources.
import hashlib
# Changed by the lead after a security review (2026-12-06): the cache of compiled helpers and pickled results was a
# predictable directory under the shared system temp directory; it is now a private per-user directory.
TMP=Path(os.environ.get('XDG_CACHE_HOME',Path.home()/'.cache'))/'k2-link'/hashlib.sha256(str(W).encode()).hexdigest()[:12]
TMP.mkdir(mode=0o700,parents=True,exist_ok=True)
_st=TMP.stat()
assert _st.st_uid==os.getuid() and (_st.st_mode&0o077)==0,'cache directory is not private to this user'
EXE=TMP/'dp'
def compile_dp():
    src=W/'k2_dp.cpp'
    if not EXE.exists() or EXE.stat().st_mtime<src.stat().st_mtime:
        tmp=TMP/('dp-'+str(os.getpid()))
        subprocess.run(['c++','-std=c++17','-O3','-ffp-contract=off',str(src),'-o',str(tmp)],check=True)
        os.replace(tmp,EXE)
Case=namedtuple('Case','d m k shapes ins', defaults=[()])
@memo(None)
def fmt(sh,mode,K,H):
    caps,s,g=sh; d=len(caps)-g; D=1<<d
    if mode in ('ignore','free') or (mode=='guard' and not g): # waiver only for upper enclosures
        mode='free';H=0;K=0
        return f'{D} 0 0 0 0\n1 1'
    foreign=not g and mode in ('phys','foreign1')
    if not foreign:H=0
    if mode=='guard': mode='direct'
    key=repr((sh,mode,K,H))+(W/'k2_local.py').read_text()+(W/'k2_run.py').read_text().split('def evaluate')[0]
    path=TMP/(hashlib.sha256(key.encode()).hexdigest()+'.table')
    if path.is_file():return path.read_text()
    table=loc(sh,mode,K,H)
    out=[f'{D} {int(g)} {K} {H} {2 if mode in ("row","eq","dom") else int(foreign)}']
    for m in range(K+1):
        for v in range(m+1):
            for h in range(H+1):
                a,b=table[v,m-v,h]
                out.append(f'{a/U:.17g} {b/U:.17g}')
    ans='\n'.join(out)
    tmp=path.with_suffix(f'.{os.getpid()}.tmp');tmp.write_text(ans);os.replace(tmp,path)
    return ans
def evaluate(requests):
    # each request: case, mode or tuple of modes, K,H, 0/1 for direction, inclusive q range
    compile_dp(); tables={}; queries=[]
    for case,modes,K,H,up,q0,q1 in requests:
        d,m,k,shapes,ins=case
        if isinstance(modes,str):modes=(modes,)*len(shapes)
        ids=[]
        for i,(sh,mode) in enumerate(zip(shapes,modes,strict=True)):
            h=H if not sh[2] and mode in ('phys','foreign1') else 0
            key=sh,mode,(K[i] if isinstance(K,tuple) else K),h
            if key not in tables:tables[key]=len(tables)
            ids.append(tables[key])
        queries.append(' '.join(map(str,(1<<d,m,k,len(shapes),up,q0,q1,*ids,*(ins or (m-1,)*(len(shapes)-1))))))
    data='\n'.join([str(len(tables)),*(fmt(*key) for key in tables),*queries])+'\n'
    p=subprocess.run([str(EXE)],input=data,capture_output=True,text=True,check=True)
    lines=p.stdout.splitlines();assert len(lines)==len(requests)
    return [list(map(float,l.split())) for l in lines]
def padded(v,up):
    # Normal IEEE-754 operations, no fast-math. With q<=94,n<=64, longest
    # chain of roundings in one scalar is < 200,000 (including the <148000
    # initial additions), so gamma < 2^-34. 2^-22 also covers decimal I/O.
    # Per-row transition is substochastic. Even 2^40 discarded subnormals
    # per row over 64 rows contribute less than 2^-700, including FP slack.
    eps=Q(1,1<<22);tiny=Q(1,1<<700)
    v=Q(v)
    return min(1,v*(1+eps)+tiny) if up else max(0,v*(1-eps)-tiny)
@memo(None)
def masses(up=True,load=L,cut=C,den=T):
    div=ceil if up else int.__floordiv__
    b=div(U*(den-1),den);x=U;e=load
    while e:
        if e&1:x=div(x*b,U)
        b=div(b*b,U);e//=2
    out=[x]
    for k in range(1,cut+2):out.append(div(out[-1]*(load-k+1),k*(den-1)))
    return out
def integral(values,up,q0=0,load=L,den=T):
    cut=q0+len(values)-1;mv=masses(bool(up),load,cut,den)
    x=sum(Q(mv[q0+i],U)*padded(v,up) for i,v in enumerate(values))
    if up:
        assert q0==0 and (load-cut-1)*2<=(cut+2)*(den-1)
        x+=Q(2*mv[cut+1],U)
    return x
def costs(c,full=False):
    d,m,ks,ss,ins=c; k=abs(ks); h=1<<k;S=1<<(d*m)
    assert 1<=k<=d*m
    V=k+sum(cost(s)[0] for s in ss)
    # For a general route full=True charges all later owners. For the
    # d-bit shift starting at 0..2^k-1 the reach is exactly min(S,h*u^i).
    # Longest-lived bank is first. Root entropy fills its low indices first.
    alph=[1<<max(0,min(d,k-i*d)) for i in range(m)]
    if ks<0:alph.reverse()
    B=h-1
    for i,s in enumerate(ss):
        B+=cost(s)[1]*(S if full and i else prod(alph))
        if i+1<len(ss):
            where=(ins or (m-1,)*(len(ss)-1))[i]
            alph.pop();alph.insert(m-1-where,1<<(len(s[0])-s[2]))
    nc=86+1+sum(len(s[0]) for s in ss);nm=37+k-1
    box=35**(nc+nm)<<(123*nc+122*nm+112)
    size=ceil((box-1).bit_length(),8)
    D=h*prod((1<<(len(a)-g))*count(tuple(x+1 for x in a),s) for a,s,g in ss)
    copies=ceil(GATE.numerator*(1<<219),GATE.denominator*D)
    rate=Q(copies*D,1<<219)
    return (nc+nm-123,V,B,size,rate,copies,D)
@memo(None)
def mom(build):return moment(2750055+build,GATE)
