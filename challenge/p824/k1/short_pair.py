"""Translated factored 3-state two-target DP (PairDPKernel.lean:239-277,399-554).

The one/two-word tables are computed in short_local, including the short
terminal. In Q-rows the state uses a quotient symbol; the local predicate is
weaker than the original, and is still invariant under XOR of leaf labels.
"""
from math import comb
from pathlib import Path
import re
from short_local import UNIT as U, MCAP, regular, terminal, cache, ceildiv, ceilsqrt
from short_occ import ROWS, bw, tri, kernel


def rnd(x): return min(U,(x+U-1)>>256)
def mc(m): return min(m,MCAP)
@cache
def multi(z,a,b): return tri(z,a,b) << (256-4*z)
@cache
def pig(z,a,b,k):
    # After a own-label hits there can be at most (z-a)//b other labels
    # with b hits. Averaging over the 15 choices bounds the marked mass.
    h=multi(z,a,b)
    return min(h,k if not b else ceildiv(k*min(15,(z-a)//b),15))
@cache
def sqs(kind,z,m,a,b): return ceilsqrt(U*pig(z,a,b,kernel(kind,1,z,m)[a]))
@cache
def same_weights(kind,z,m,n,equal):
    if equal: return kernel(kind,1,z,m)
    # Distinct owners sharing the recent bank: Cauchy on local target
    # densities over the same histories, conditional on the named match sets.
    rest=z-m-n; out=[0]*(z+1); tab=regular(kind,1)
    for a,x in enumerate(bw(m)):
        for b,y in enumerate(bw(n)):
            for d,w in enumerate(bw(rest)):
                s=U if m==MCAP else ceilsqrt(U*tab[a,m-a,n-b+rest-d])
                t=U if n==MCAP else ceilsqrt(U*tab[b,n-b,m-a+rest-d])
                out[a+b+d]+=x*y*w*rnd(s*t)
    return tuple(out)  # common denominator 16^z, divided after the continuation

@cache
def diff_weights(kind,z,m,n):
    return tuple((a,b,rnd(sqs(kind,z,m,a,b)*sqs(kind,z,n,b,a)))
                 for a in range(z+1) for b in range(z-a+1))


def keys(q):
    vs=[(z,m) for z in range(q+1) for m in range(mc(z)+1)]
    v1=[(z,m,n) for z,m in vs for n in range(m,mc(z-m)+1)]
    v2=[(z,m,v,n) for z,m in vs for v,n in vs if z+v<=q and (z,m)<=(v,n)]
    return vs,v1,v2

def order(z,m,v,n): return (z,m,v,n) if (z,m)<=(v,n) else (v,n,z,m)

def transition(q,kind,st,domains,root):
    vs,v1,v2=st
    @cache
    def es(rem,z,m):
        if not rem: return vs[z,m]
        return ceildiv(es(rem-1,z+1,m)+15*es(rem-1,z,m),16)
    @cache
    def e1(rem,z,m,n):
        if not rem: return v1[z,min(m,n),max(m,n)]
        return ceildiv(e1(rem-1,z+1,m,n)+15*e1(rem-1,z,m,n),16)
    @cache
    def e2(rem,z,m,v,n):
        if not rem: return v2[order(z,m,v,n)]
        return ceildiv(e2(rem-1,z+1,m,v,n)+e2(rem-1,z,m,v+1,n)+14*e2(rem-1,z,m,v,n),16)
    def common(z,m,n,equal):
        rem=q-z
        a=sum(w*es(rem,j,mc(j)) for j,w in enumerate(same_weights(kind,z,m,n,equal)) if w)
        if not equal: a=ceildiv(a,16**z)
        b=sum(w*e2(rem,i,mc(i),j,mc(j)) for i,j,w in diff_weights(kind,z,m,n) if w)
        return min(U,ceildiv(a+15*b,16*U))
    @cache
    def factors(z,v,n,j,k):
        rem=q-z-v; kv=kernel(kind,0,v,n)
        # S2: same next label; distinct next labels with zero cross hits
        # from the second bank; distinct next labels with positive cross hits.
        a=0 if k else rnd(sum(w*e1(rem,j+i,mc(j),mc(i)) for i,w in enumerate(kv) if w))
        b=rnd(sum(min(w,multi(v,i,0))*e2(rem,j,mc(j),i+k,mc(i)) for i,w in enumerate(kv) if w))
        c=rnd(sum(pig(v,i,l,w)*e2(rem,j+l,mc(j),i+k,mc(i))
                  for i,w in enumerate(kv) if w for l in range(1,v-i+1)))
        return a,b,c
    def separate(z,m,v,n):
        s=t=0
        for j,w in enumerate(kernel(kind,0,z,m)):
            if w:
                for k in range(z-j+1):
                    a,b,c=factors(z,v,n,j,k)
                    if not k: s+=w*a
                    t+=pig(z,j,k,w)*b+min(multi(z,j,k),w)*c
        return min(U,ceildiv(rnd(s)+15*rnd(t),16))
    a,b,c=domains
    if root:
        aa=sum(w*common(z,mc(z),mc(z),True) for z,w in enumerate(bw(q)))
        # The live root expression rounds only after the combined expectation.
        bb=sum(tri(q,z,v)*separate(*order(z,mc(z),v,mc(v))) for z in range(q+1) for v in range(q-z+1))
        result=min(U,ceildiv(aa+15*bb,16**(q+1)))
    else:
        result=({(z,m):common(z,m,m,True) for z,m in a},
                {(z,m,n):common(z,m,n,False) for z,m,n in b},
                {k:separate(*k) for k in c})
    for fn in es,e1,e2,factors: fn.cache_clear()
    return result


def pair(q,reference=False):
    assert 1<=q<=17
    domains=keys(q); a,b,c=domains
    if reference:
        # Read just the existing reference terminal for a translation control.
        s=(Path(__file__).resolve().parents[1]/'leader-2825/submission/ShrincsGolfCandidate/M167_2832/PairDPLocalData.lean').read_text()
        def arr(i):
            match=re.search(r'def tvL'+str(i)+r'Arr256 : Array Nat := #\[([^\]]+)\]',s)
            return list(map(int,re.findall(r'\d+',match[1])))+[U]
        one,twin=arr(1),arr(2); rows='F'+'M'*10
    else: one,twin=terminal(); rows=ROWS
    st=({(z,m):twin[m] for z,m in a},
        {(z,m,n):rnd(one[m]*one[n]) for z,m,n in b},
        {(z,m,v,n):rnd(one[m]*one[n]) for z,m,v,n in c})
    for kind in rows[::-1]: st=transition(q,kind,st,domains,kind=='F')
    return st
