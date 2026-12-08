"""Independent bounds for incidence, affine Cayley and changing maps."""
from k2_bounds import *
from line_model import prefix_laws
from math import factorial
from collections import Counter
def mul(a,b,d):
    mod={3:0xb,4:0x13}[d];v=0
    while b:
        if b&1:v^=a
        b>>=1;a<<=1
        if a>>d:a^=mod
    return v
@memo(None)
def graph(d,m,k,n,kind):
    u=1<<d;H=u**m;mask=H-1
    assert kind in ('line','cayley','twist')
    def f(r,p,e):
        if k+d*r<d*m:return (p*u+e)&mask  # fill uniform support first
        a=p>>(d*(m-1));b=(p>>d)&(u-1) if m==3 else p&(u-1)
        c=p&(u-1)
        ee=mul(e,e,d);cube=mul(ee,e,d);fifth=mul(ee,cube,d)
        if kind=='line':return (e*u+(b^mul(a,e,d)))* (u if m==3 else 1)+(c^mul(a,ee,d) if m==3 else 0)
        z=e*u+cube
        if m==3:z=z*u+fifth
        if kind=='twist':
            # invertible linear maps on dm bits, alternating rotations and shear
            t=1+r%3
            p=((p<<t)&mask)|(p>>(d*m-t))
            p^=(p<<2)&mask
        return p^z
    maps=[[[f(i,p,e) for e in range(u)] for p in range(H)] for i in range(n-1)]
    rho=[];size=[1<<k];supp=set(range(1<<k))
    for a in maps:
        assert all(len(set(row))==u for row in a)
        counts=Counter(y for p in supp for y in a[p])
        assert len(set(counts.values()))==1
        sets=[set(a[p]) for p in supp]
        rho.append(max((len(s&t) for i,s in enumerate(sets) for t in sets[:i]),default=0))
        supp=set(counts);size.append(len(supp))
    assert d*(n-1)<64
    src=W/'k2_paths.cpp';exe=TMP/'paths'
    if not exe.exists() or src.stat().st_mtime>exe.stat().st_mtime:
        subprocess.run(['c++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    data=' '.join(map(str,[H,u,n-1]+[x for a in maps for row in a for x in row]))
    out=subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
    M={(i,i+j):Q(int(s),u**j) for i,l in enumerate(out) for j,s in enumerate(l.split(),1)}
    return size,rho,M
@memo(None)
def pois(mu,j):
    a=Q(1);t=Q(1)
    for h in range(1,32):
        t*=-mu/h;a+=t
    return int(max(Q(0),a)*mu**j/factorial(j)*U)
def low(c,size,M):
    n=len(c.shapes);u=1<<c.d;ps=[Q(1,w) for w in size]
    fmax=[ps[0]]+[ps[i]-ps[i-1]/u for i in range(1,n)]
    hit=[max(0,ps[i]-sum(fmax[j]*M[j,i] for j in range(i))) for i in range(n)]
    nxt=[U]*22
    for i in reversed(range(n)):
        sh=c.shapes[i];g=sh[2];D=1<<(len(sh[0])-g);K=16 if size[i]<=8 else 8;H=15 if not g else 0
        mu=Q(0)
        if not g:
            j=i+1
            # Minimum for EACH non-target child, after removing histories
            # that contact a target, and thinning each cell to that minimum.
            base=max(0,hit[j]-ps[j]*sum(M[j,k] for k in range(j+1,n)))
            mu=8*(D-1)*base
        law=loc(sh,'phys',K,H);local=[]
        for m in range(K+1):
            a=0
            for v in range(m+1):
                o=m-v
                l=sum(pois(mu,h)*law[v,o,h][0] for h in range(H+1))//U
                a+=comb(m,v)*(D-1)**o*l*nxt[v]
            local.append(a//(D**m*U))
        nxt=[sum(pois(8*hit[i],h)*local[v+h] for h in range(K-v+1))//U for v in range(22)]
    assert (L-2**40)**2>2000*L
    return max(shadow(c),Q(nxt[0],U)-Q(1,2**1000))
@memo(None)
def bweights(u,num,n):
    return [ceil(U*comb(n,k)*num**k*(u-num)**(n-k),u**n) for k in range(n+1)]
def envelope(c,size,rho,q,waive):
    ss=c.shapes;u=1<<c.d;old=[U]*(q+1)
    for i in reversed(range(len(ss))):
        sh=ss[i];g=sh[2];d=len(sh[0])-g;D=1<<d
        law=prefix_laws(sh);new=[]
        for m in range(q+1):
            h=rho[i] if i<len(rho) else 0
            bh=bweights(u,h,q-m)
            a=0
            for v,pv in enumerate(bweights(D,1,m)):
                if g and v==0:continue
                for b,pb in enumerate(bh):
                    if not pb:continue
                    k=d+1 if g else max(0,d-b.bit_length())
                    l=U if waive and not g and not ss[i+1][2] else law.get((m,v,k),U)
                    a+=pv*pb*l*old[v+b]
            new.append(min(U,ceil(a,U**3)))
        old=[];mx=0
        for x in new:mx=max(mx,x);old.append(mx)
    return min(U,ceil(sum(p*t for p,t in zip(bweights(size[0],1,q),old)),U))
def env_fast(c,rho):
    n=len(c.shapes);u=1<<c.d;K=8
    data=[n,u,1<<c.k,C,K]
    for i,sh in enumerate(c.shapes):
        d=len(sh[0])-sh[2];g=int(sh[2]);data.extend([d,g,rho[i] if i<n-1 else 0])
        law=prefix_laws(sh,K)
        for m in range(K+1):
            for v in range(m+1):
                data.extend(law.get((m,v,k),U)/U for k in range(d+2))
    exe=TMP/'envelope';src=W/'k2_env.cpp'
    if not exe.exists() or src.stat().st_mtime>exe.stat().st_mtime:
        subprocess.run(['c++','-std=c++17','-O3','-ffp-contract=off',str(src),'-o',str(exe)],check=True)
    out=subprocess.run([str(exe)],input=' '.join(map(str,data)),text=True,capture_output=True,check=True)
    return [[padded(float(x),True) for x in l.split()] for l in out.stdout.splitlines()]
def calc(c,kind):
    ss=c.shapes;D=1<<c.d
    sz,rho,M=graph(c.d,c.m,c.k,len(ss),kind)
    lo=low(c,sz,M)
    # Union bound at the deepest unvisited reconstructed owner. Each of the
    # D distinct children is uniform in the reachable layer; union over
    # all reachable parents (or all nominal parents if not reached).
    # Unreachable from the initial support => never needed in a target subtree.
    massv=mass();tot=Q(2*massv[C+1],U);a,b=env_fast(c,rho)
    for q in range(C+1):
        d0,d1=a[q],b[q]
        bad=sum(Q(sz[i]*prod(range(q-D+1,q+1)),sz[i+1]**D) for i in range(1,len(ss)-1)
                if q>=D and not ss[i-1][2] and not ss[i][2])
        tot+=Q(massv[q],U)*min(d1,d0+bad,1)
    assert 0<lo<=tot
    return lo,min(1,tot),rho,M

if __name__=='__main__':
    from line_model import OLD,CAND
    import csv
    r=pickle.loads((TMP/'opt.pkl').read_bytes())
    controls=[('short16',Case(4,2,5,CAND)),('short8',r[3,3][0][0]._replace(ins=())),('accepted codes',Case(4,2,5,OLD))]
    rows=[]
    for name,c in controls:
        for kind in ('line','cayley','twist'):
            lo,hi,rho,M=calc(c,kind);v,V,B,S,g,k,D=costs(c)
            assert (name=='accepted codes') or lo*g>ALLOW
            print(c.d,c.m,c.k,len(c.shapes),kind,'I',-bits(hi),-bits(lo),
                  'values,V,build,bytes',costs(c)[:4],'rho',rho,'moment',float(mom(B)),flush=True)
            rows.append((name,kind,repr(c.shapes),c.k,v,V,B,2750055+B,float(mom(B)),S,max(S,ceil((1804+V)*5024,4121)),k,lo.numerator*U//lo.denominator,ceil(hi.numerator*U,hi.denominator)))
    with (W/'k2-other-maps.csv').open('w') as f:
        w=csv.writer(f);w.writerow(('shape','map','row_codes','root_bits','values','verify','build','fixed','moment_upper','wire','score_bytes','gate_copies','P_lo_over_2^224','P_hi_over_2^224'));w.writerows(rows)
    S=[16*e+mul(e,mul(e,e,4),4) for e in range(16)]
    walsh=max(abs(sum((-1)**((a&v).bit_count()%2) for v in S)) for a in range(1,256))
    print('GF(16) Cayley nontrivial singular value',walsh,'/ 16')
    assert walsh==8
