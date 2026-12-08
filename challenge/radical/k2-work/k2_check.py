"""Independent finite physical predicate. Enumerate tiny histories to verify the
suffix transfer, including a schedule change and unequal fan-outs. No sampling."""
from k2_bounds import *
from k2_local import words
from line_physical import direct
def paths(c):
    ss=c.shapes;ds=[len(a)-g for a,s,g in ss]
    sizes=[1<<max(0,min(c.d,abs(c.k)-i*c.d)) for i in range(c.m)]
    if c.k<0:sizes.reverse()
    out=[]
    for start in product(*(range(z) for z in sizes)):
        for es in product(*(range(1<<d) for d in ds)):
            state=list(start);rows=[]
            for r,e in enumerate(es):
                rows.append((tuple(state),e))
                if r+1<len(ss):
                    state.pop();state.insert(c.m-1-(c.ins or (c.m-1,)*(len(ss)-1))[r],e)
            out.append(rows)
    return out
def child(c,r,o,e):
    if r+1==len(c.shapes):return None
    state=list(o);state.pop();state.insert(c.m-1-(c.ins or (c.m-1,)*(len(c.shapes)-1))[r],e)
    return tuple(state)
@memo(None)
def rowprob(sh,es,block):
    caps,s,g=sh;d=len(caps)-g;ws=words(caps,s);z=0
    for t in ws:
        for donors in product(ws,repeat=len(es)):
            if all(j in block or any(direct((0,0,t),e,w,j,d) for e,w in zip(es,donors)) for j in range(len(caps))):z+=1
    return Q(z,len(ws)**(1+len(es)))
def brute(c,q):
    route=paths(c);t=route[0];n=len(t);tot=[0,0]
    # Fix target route to zero: independent column XORs are tree isometries.
    for hs in product(route,repeat=q):
        seen=[set(p[r][0] for p in hs) for r in range(n)]
        @memo(None)
        def known(r,o):
            sh=c.shapes[r]
            return o in seen[r] or (not sh[2] and all(known(r+1,child(c,r,o,e)) for e in range(1<<len(sh[0]))))
        for phys in (0,1):
            p=Q(1)
            for r,(o,f) in enumerate(t):
                sh=c.shapes[r];d=len(sh[0])-sh[2]
                es=tuple(h[r][1] for h in hs if h[r][0]==o)
                block=[]
                if not sh[2]:
                    for j in range(d):
                        sibs=[child(c,r,o,e) for e in range(1<<d) if (e>>(d-1-j))==1]
                        if all(known(r+1,y) if phys else y in seen[r+1] for y in sibs):block.append(j)
                p*=rowprob(sh,es,tuple(block))
            tot[phys]+=p
    return tuple(Q(z,len(route)**q) for z in tot)
def main():
    gl=((1,),1,False);gg=((1,1),1,True);g2=((1,1,1),1,True)
    anydeep=False
    for c in [Case(1,1,1,(gl,gl,gg)),Case(1,2,1,(gl,gl,gg),(0,1)),Case(1,2,-1,(gl,gl,gg),(1,1)),
              Case(1,3,1,(gl,gl,gl,gg),(2,1,0)),Case(1,3,1,(gl,g2,gg),(1,2)),
              Case(1,2,1,(g2,gl,gg),(1,0))]:
        q=2
        a,b=brute(c,q);v=evaluate([(c,'phys',4,6,up,q,q) for up in (0,1)])
        assert padded(v[0][0],0)<=a<=padded(v[1][0],1) and a<=b
        anydeep |= a<b
        print('banks/schedule',c.m,c.ins,'shallow/recursive',a,b)
    assert anydeep
    from line_model import CAND
    assert costs(Case(4,2,5,OLD))[:4]==(54,528,637183,2844)
    assert costs(Case(4,2,5,CAND))[:4]==(51,475,586047,2796)
    assert mom(646493)<65536<mom(646494)
    print('baseline and g7b cost controls and signing cutoff passed')
if __name__=='__main__':main()
