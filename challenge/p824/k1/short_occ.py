"""One-target occupancy DP, last full bank correction, and load weights."""
from fractions import Fraction as F
from math import comb
from short_local import UNIT as U, MCAP, cache, regular, terminal, ceildiv
from coverage_upper import POSITIONS, LOAD, pow_up

# First four GF(4) columns are the identity; the last five residues are free.
ROWS = 'F' + 'Q'*4 + 'M'*5
CUT, SPLIT, SURV = 64,17,209076912225

@cache
def bw(n): return tuple(comb(n,j)*15**(n-j) for j in range(n+1))

@cache
def tri(n,a,b): return comb(n,a)*comb(n-a,b)*14**(n-a-b)

@cache
def kernel(kind,two,z,m):
    # z recent visitors, m full-owner visitors, j next-label hits among z.
    # Saturation at m=7 grants the local event, without capping z or j.
    if m==MCAP: return tuple(w*U//16**z for w in bw(z))
    table=regular(kind,two); out=[0]*(z+1)
    for v,x in enumerate(bw(m)):
        for w,y in enumerate(bw(z-m)):
            out[v+w]+=x*y*table[v,m-v,z-m-w]
    return tuple(min(ceildiv(t,16**z),ceildiv(w*U,16**z)) for t,w in zip(out,bw(z)))


def dot(a,b): return sum(x*y for x,y in zip(a,b))

def start(q,mat,head):
    if head: rows=[a[min(MCAP,z)] for z,a in enumerate(mat)]
    else:
        rows=[ceildiv(sum(w*a[min(j,MCAP)] for j,w in enumerate(bw(z))),16**z) for z,a in enumerate(mat)]
    return min(U,ceildiv(dot(rows,bw(q)),16**q))


def step(q,mat,kind):
    out=[]
    for z in range(q+1):
        w=bw(q-z); den=16**(q-z)
        cont=[ceildiv(sum(v*mat[j+i][min(j,MCAP)] for i,v in enumerate(w)),den) for j in range(z+1)]
        out.append([min(U,ceildiv(dot(kernel(kind,0,z,m),cont),U)) for m in range(min(z,MCAP)+1)])
    return out


def prefixes(q):
    # Forward the same kernels; sum only paths already passing the prefix.
    a=[[0]*(min(z,MCAP)+1) for z in range(q+1)]
    for z,w in enumerate(bw(q)): a[z][-1]=ceildiv(U*w,16**q)
    out=[]
    for kind in ROWS[:8]:
        b=[[0]*len(row) for row in a]
        for z,row in enumerate(a):
            v=[0]*(z+1)
            for m,p in enumerate(row):
                if p:
                    for j,k in enumerate(kernel(kind,0,z,m)): v[j]+=p*k
            w=bw(q-z); den=U*16**(q-z)
            for j,x in enumerate(v):
                if x:
                    mc=min(j,MCAP)
                    for i,y in enumerate(w): b[i+j][mc]+=ceildiv(x*y,den)
        a=b; out.append(min(U,sum(map(sum,b))))
    return out


def occ(q):
    one,_=terminal(); mat=[one[:min(z,MCAP)+1] for z in range(q+1)]
    suf={10:start(q,mat,False)}
    for t in reversed(range(10)):
        mat=step(q,mat,ROWS[t]); suf[t]=start(q,mat,t==0)
    if q<16: return suf[0],0
    pre=prefixes(q)
    # Saturation of a bank in adjacent interior columns s,s+1. Union over its
    # 16 choices; fixed-bank surjection by exact inclusion-exclusion.
    p=min(F(1),F(16*sum((-1)**j*comb(16,j)*(256-j)**q for j in range(17)),256**q))
    pc=F(0)
    for k in range(1,q//16+1):
        rem=q-16*k; need=16-k
        pc=max(pc,min(F(1),F(16*sum(bw(rem)[need:]),16**rem)))
    bu=F(0)
    for s in range(9):
        # Last such pair. Suffix starting s+4 has disjoint coordinates.
        # Without a secondary saturation/cascade, rounds through s-1 are
        # direct. Earlier separated pairs cost (s-1)*p conditionally.
        prefix=F(1) if s<3 else min(F(1), F(pre[s-1],U)+(s-1)*p+pc)
        suffix=F(suf[s+4],U) if s+4<=10 else F(1)
        bu+=p*prefix*suffix
    return suf[0],min(U,ceildiv(bu.numerator*U,bu.denominator))


def cap_direct(q):
    # At a covered unvisited owner, all 15 off-path child labels are visited.
    # At most floor(q/15) such recent banks support 16 extra owner pairs each.
    a=F(min(256,q+16*(q//15)),256)
    return min(a**5*F(min(64,q),64),F(min(16,q),16)*a**4*F(min(1024,q),1024))

def load_pmf(q,m):
    return F(comb(LOAD,q),m**q)*pow_up(F(m-1,m),LOAD-q,bits=320)

def pmfs(mlo,mhi):
    # Binomial PMF in p has its maximum at q/n. No integral q lies between
    # n/mhi and n/mlo for this interval; choose the correct exact endpoint.
    out=[F(0)]
    for q in range(1,CUT+1):
        assert q*mhi<=LOAD or q*mlo>=LOAD
        out.append(load_pmf(q,mhi if q*mhi<=LOAD else mlo))
    return out,F(comb(LOAD,CUT+1),mlo**(CUT+1))
