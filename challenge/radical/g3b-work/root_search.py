"""Neighbourhood: replace the first round by a shorter owner tree (optionally
guarded), retaining every round. Concatenate u and its short edge to form
the next owner, then use the original shift throughout. Only reachable second
round owners need construction. All child blocks are still priced."""
from neighbours import *
from functools import partial
@cache
def loc_short(shape):
    caps,s,g=shape;k=len(caps);d=k-int(g);lens=tuple(c+1 for c in caps);N=count(lens,s)
    if g:return standard(shape)
    # There are no cross-owner children: use the guarded IE enumeration with
    # the guard removed, including v=0 and cutoffs at 8 owner visits.
    cells=[(m,v) for m in range(9) for v in range(m+1)]; tot=dict.fromkeys(cells,0)
    for S in range(1<<k):
        hist=Counter()
        for t in product(*(range(a) for a in lens)):
            if sum(t)!=s:continue
            l=list(lens);z=0
            for i in range(d):
                if S>>i&1:l[i]=t[i]
                else:z+=(1<<(d-1-i))*count(tuple(l),s)
            hist[count(tuple(l),s),z]+=1
        for m,v in cells:
            tot[m,v]+=(-1)**S.bit_count()*sum(a**v*b**(m-v)*h for (a,b),h in hist.items())
    table={(m,v):ceil(U*x,N**(m+1)*((1<<d)-1)**(m-v)) for (m,v),x in tot.items()}
    return lambda v,o,u:table.get((v+o,v),U)
@cache
def entry(q,u,shape):
    cap,s,g=shape;d=len(cap)-int(g);D=1<<d;A=16//D; M=min(16,u//A)
    # Full owner at the target child: same low A-way part of u, same edge
    # and same M-way high part of u. u*D<=256 required.
    assert 0<A<=u and u*D<=256
    law=loc_short(shape)
    w=[[0]*(z+1) for z in range(q+1)]
    for z,P in enumerate(binrow(A,q)):
        for m,X in enumerate(binrow(M,z)):
            for v,V in enumerate(binrow(D,m)):
                o=m-v;b=P*X*V*law(v,o,0)
                for h,H in enumerate(binrow(D,z-m)):w[v+h][v]+=b*H
    return [[rnd(x,4) for x in a] for a in w]
def enter(q,ww,s):
    return rnd(sum(sum(map(int.__mul__,a,b)) for a,b in zip(ww,s)))
@cache
def states(q,upper,lower):
    d=terminal(q,row(lower[-1]))
    for r in lower[-2::-1]:d=row(r).step(q,d)
    lo=rnd(sum(b*max(a) for b,a in zip(binrow(16,q),d)))
    both=row(upper[-1]).step(q,d);up=terminal(q,row(upper[-1]))
    for r in upper[-2:0:-1]:
        both=row(r).step(q,both);up=row(r).step(q,up)
    return both,lo,up
def run(q,u,upper,lower):
    both,lo,up=states(q,upper,lower)
    w=entry(q,u,upper[0]);return enter(q,w,both),lo,enter(q,w,up)
def costs(u,upper,lower):
    shapes=upper+lower; d=len(upper[0][0])-int(upper[0][2]);D=1<<d;lg=u.bit_length()-1
    chains=136+sum(len(x[0]) for x in shapes)-49
    merkle=41+lg-5
    n=35**(chains+merkle)<<(123*chains+122*merkle+112)
    size=((n-1).bit_length()+7)//8;limit=size*4121//5024
    V=2332+lg-5+sum(cost(s)[0] for s in shapes)-523
    Dfix=3387238+(u-32)+sum(cost(s)[1]*(u if i==0 else u*D if i==1 else 256) for i,s in enumerate(shapes))-(637183-31)
    best=cheapest(limit-V)
    if best:best=(Dfix+best[0],V+best[1],best[2],best[3],best[4])
    return size,limit,best
@cache
def cheapest(vlim):
    best=None
    for a in product(*[opts(i) for i in range(4)]):
        v=sum(x[1] for x in a);f=sum(x[0] for x in a)
        if v<=vlim and (best is None or f<best[0]):best=f,v,[RG[i]+x[2] for i,x in enumerate(a)],[x[3] for x in a],355071+a[-1][2]*20*256
    return best
def shapes():
    for u in (16,32,64,128):
        for d in (1,2,3,4):
            if u*(1<<d)>256:continue
            for g in (False,True):
                for c in [(7,8,8,5),(10,10,10,8),(12,12,12,10),(4,6,8,10),(6,9,10,9)]:
                    caps=c[:d]+((c[-1],) if g else ())
                    for s in sorted(set([sum(caps)*2//5,sum(caps)//2])):
                        root=(caps,s,g)
                        for last in [F,((8,12,20),18,True)]:
                            upper=(root,)+(GL,)*4+(G,);lower=(GL,)*5+(last,)
                            yield u,upper,lower
def full(u,upper,lower):
    p=[run(q,u,upper,lower) for q in range(C+1)];parts=sums(p)
    cond=Fraction(sum(parts),U)
    caps,s,g=upper[0];d=len(caps)-int(g);last=lower[-1];de=len(last[0])-int(last[2])
    space=u*(1<<d)*16**(len(upper+lower)-2)*(1<<de)
    for c,s,_ in upper+lower:space*=count(tuple(x+1 for x in c),s)
    gate,k=propose_gate(space)
    return parts,k,gate,cond
def shortlist():
    best={}; seen=set()
    for u,upper,lower in shapes():
        if (u,upper,lower) in seen:continue
        seen.add((u,upper,lower))
        size,limit,b=costs(u,upper,lower)
        if size>2844 or not b or b[0]>3396540:continue
        l=bits(Fraction(run(15,u,upper,lower)[0],U))
        if l<best.get(size,(0,))[0]:
            best[size]=l,u,upper[0],lower[-1],b
            if l<-109:print('candidate',size,best[size],flush=True)
    for k in sorted(best):print('top',k,best[k],flush=True)
if __name__=='__main__':shortlist()
