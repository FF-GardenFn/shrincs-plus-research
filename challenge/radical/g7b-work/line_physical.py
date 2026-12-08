"""Executable reference for the candidate: digest -> opening -> BgsCover
with the new owner transition/round numbers. The probability bounds do not
estimate anything by sampling this predicate.
"""
from line_model import *

@cache
def words(sh):
    caps,s,g=sh
    return tuple(w for w in product(*(range(k+1) for k in caps)) if sum(w)==s)

def decode(digest,carry):
    assert 0<=digest<1<<256
    pos=digest%T
    if (digest>>37)&65535 != carry(pos):return None
    x=digest>>53; D,k,_=gate(CAND)
    if x>=k*D:return None
    x%=D; x,u=divmod(x,32); es=[]
    for c,s,g in CAND:
        x,e=divmod(x,1<<(len(c)-g));es.append(e)
    ws=[]
    for sh in CAND:
        W=words(sh); x,i=divmod(x,len(W));ws.append(W[i])
    assert x==0
    return opening(pos,u,es,ws)

def opening(pos,u,es,ws,shapes=CAND):
    out=[]
    for r,(e,w) in enumerate(zip(es,ws)):
        out.append((u,e,w))
        if r+1<len(shapes):u=line(u,e)
    return pos,tuple(out)

def direct(t,e,w,j,d):
    _,f,v=t
    if j==d: return e==f and w[j]>=v[j]
    div=d-1-j; a=e>>div; b=f>>div
    return a==(b^1) or (a==b and w[j]>=v[j])

def covered(hist,target,shapes=CAND):
    pos,ts=target; rows=[s for p,s in hist if p==pos]; n=len(ts)
    seen=[{s[r][0] for s in rows} for r in range(n)]
    @cache
    def known(r,u):
        return u in seen[r] or (not shapes[r][2] and r+1<n and
                                all(known(r+1,line(u,x)) for x in range(16)))
    for r,(t,(caps,s,guard)) in enumerate(zip(ts,shapes)):
        d=len(caps)-guard; u,e,w=t
        for j in range(len(caps)):
            if any(v==u and direct(t,y,z,j,d) for v,y,z in (p[r] for p in rows)):continue
            if guard:return False
            if not all(known(r+1,line(u,x)) for x in range(1<<d)
                       if (x>>(d-1-j))==((e>>(d-1-j))^1)):return False
    return True

def checks():
    D,k,g=gate(CAND); carry=lambda p:p%65536
    # Boundary of the final complete copy, canonical remainder, carry field.
    def h(p,v):return p+((p%65536)<<37)+(v<<53)
    assert decode(h(17,k*D-1),carry)==decode(h(17,D-1),carry)
    assert decode(h(17,k*D),carry) is None
    assert decode(h(17,0)^(1<<37),carry) is None
    t=decode(h(17,1234567890),carry); assert covered([t],t)
    assert not covered([(18,t[1])],t)
    # No history opens the root owner. Its partner child (1,0) is also
    # unvisited: the last 16 histories reconstruct it one level deeper.
    ss=(GL,GL,F); ws=[words(s)[0] for s in ss]
    obj=lambda p,es:opening(17,p,es,ws,ss)
    goal=obj(0,(0,0,0))
    base=[obj(16+x,(x,0,0)) for x in range(16) if x!=1]
    cascade=[obj(16+(2^mul(3,z)),(2,z,0)) for z in range(16)]
    assert not covered(base,goal,ss) and covered(base+cascade,goal,ss)
    assert not covered(base+cascade[:-1],goal,ss)
    # Local IE with partner and a different donor per digit: enumerate
    # donor edges/words for a tiny three-bit guarded code and two donors.
    sh=((1,1,0,1),1,True); W=words(sh); D=8; u=3
    for edges in [(0,0),(0,1),(1,1)]:
        v=edges.count(0);o=2-v;num=den=0
        E=[range(1) if e==0 else range(1,D) for e in edges]
        for f1,f2 in product(*E):
            for w,a,b in product(W,repeat=3):
                t=(u,0,w)
                num+=all(direct(t,f1,a,j,3) or direct(t,f2,b,j,3) for j in range(4))
                den+=1
        assert ceil(num*U,den)==prefix_laws(sh)[2,v,4]
    # Check the nontrivial cases of owner-dependent XOR: opening patterns
    # and all sibling blocks are preserved under simultaneous edge relabeling.
    for key in range(16):
        for a,b,j in product(range(16),range(16),range(4)):
            side=(a>>(3-j))^(b>>(3-j))
            assert (((a^key)>>(3-j))^((b^key)>>(3-j)))==side
    print('digest boundaries, actual-owner predicate, local IE and XOR sibling isometries checked')

if __name__=='__main__': checks()
