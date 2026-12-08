"""python3 -B work/coverage.py: lower, not upper, coverage of the UNCHANGED 12 rounds.
Reweight the actual direct-opening kernel under a shorter hypertree. Read certified
integer counts as data; discard (never saturate to 1) omitted states. No Lean run.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from pathlib import Path
import re
from anatomy import ROOT,A,D,dec,ref
from exact import power_interval
SRC=ROOT/'leader-2825/submission/ShrincsGolfCandidate/M167_2832'
U=1<<240

def arr(mod,name):
    s=(SRC/(mod+'.lean')).read_text(); s=s.split('def '+name+' : Array Nat := #[',1)[1].split(']',1)[0];return list(map(int,re.findall(r'\d+',s)))

def tables():
    cross=arr('OccLocalDataL','pcL4Arr25');local=[]
    for tag,N in [('0',402),('M',212)]:
        ints=arr('OccLocalTables'+tag,'sVoArr'+tag); up=arr('OccLocalData'+tag,'loc'+tag+'Arr160');out={}
        for v in range(7):
            for o in range(7-v):
                j=v*(15-v)//2+o
                for u in range(26):
                    den=N**(v+o+1)*15**(o+u)
                    num=sum((-1)**(mask.bit_count())*cross[mask*26+u]*ints[mask*28+j] for mask in range(16))
                    assert 0<=num<=den and -(-(num<<160)//den)==up[26*j+u]
                    out[v,o,u]=num*U//den
        local.append(out)
    return local

@lru_cache(None)
def terminal():
    # Direct sibling, same branch reaching the requisite depth, or terminal guard.
    words=ref.bgswords(11); n=len(words);hist=[]
    for target in words:
        bad=[0]*8
        for x in range(4):
            for d in words:
                good=(x//2==1 or d[0]>=target[0]) | ((x==1 or x==0 and d[1]>=target[1])<<1) | ((x==0 and d[2]>=target[2] or x==1 and target[2]==0 and d[1]==16)<<2)
                for m in range(8):bad[m]+=int(good&m==0)
        hist.append(bad)
    tv=[]; upper=arr('OccLocalDataL','tvL160Arr')
    for v in range(7):
        num=sum((-1)**m.bit_count()*bad[m]**v for bad in hist for m in range(8)); den=n*(4*n)**v
        assert 0<=num<=den and -(-(num<<160)//den)==upper[v]
        tv.append(num*U//den)
    return tv

@lru_cache(None)
def binrow(n):return [comb(n,j)*15**(n-j) for j in range(n+1)]

def direct(q,local,tv):
    # z: donors matching most recent owner nibble, m: those also matching older.
    # j: with recent and next nibble; v: with both owner nibbles AND next nibble.
    # Given these match flags, residual nibbles are uniform on the 15 nonmatches.
    # They affect only this round; later owner comparisons need just the flags.
    # Word ranks are independent across rounds. Thus multiply the exact local
    # intersection probabilities, not independent unconditional round means.
    # Remaining q-z donors hit the next nibble independently. Zero scores outside
    # the exact local cells. Ranks and not-target nibble values are integrated locally.
    zmax=min(q,25); old=[tv[:min(z,6)+1] for z in range(zmax+1)]
    def get(z,m):return old[z][m] if z<=zmax and m<=min(6,z) else 0
    for ri in reversed(range(11)):
        new=[]; loc=local[ri!=0]
        for z in range(zmax+1):
            tmp=[sum(x*get(j+b,j) for b,x in enumerate(binrow(q-z)) if j+b<=zmax)//16**(q-z) for j in range(z+1)]
            rr=[]
            for m in range(min(6,z)+1):
                acc=0
                for v,x in enumerate(binrow(m)):
                    for y,p in enumerate(binrow(z-m)):
                        acc+=x*p*loc[v,m-v,z-m-y]*tmp[v+y]
                rr.append(acc//(16**z*U))
            new.append(rr)
        old=new
    return sum(p*get(z,z) for z,p in enumerate(binrow(q)) if z<=zmax)//16**q

def bound(d,rows,load):
    x=F(d-1,d); pm=power_interval(x,load,400)[0];tot=F()
    for q,r in enumerate(rows):
        tot+=pm*r/U;pm*=F(load-q,(q+1)*(d-1))
    return tot

def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--last',type=int,default=26);p.add_argument('--exact',action='store_true');a=p.parse_args(); loc=tables();tv=terminal()
    rows=[direct(q,loc,tv) for q in range(a.last+1)]
    assert rows[0]==0 and abs(F(rows[1],U)-F(172,(1<<50)*402*212**10*171**2))<=F(1,1<<220)
    for d in (D,1<<37,128983236608,108179488768,104798879744):
        # Use just the actual lifetime, even before the R97 excess load.
        v=bound(d,rows,1<<40); normalized=(1<<127)*A*v;print('positions',d,'loads 0..',a.last,'normalized direct mean >=',dec(normalized),'required mean salt draws >=',int(v*(1<<127)))
        if d==1<<37:assert normalized>F(40296,10000)
        if d==128983236608:
            topfixed=3404124-151488
            lower=(1-F(1,2**128))*(topfixed+v*(1<<127));print('  shortened top: relaxed necessary signing mean >',int(lower));assert lower>3744996
        if d in (108179488768,104798879744):assert (1-F(1,2**128))*v*(1<<127)>3744996
        if a.exact:print('  E[V] lower =',v)
if __name__=='__main__':main()
