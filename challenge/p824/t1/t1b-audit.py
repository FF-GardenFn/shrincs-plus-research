"""Exact paper audit. Inputs are the organizer's tree; no imports from earlier studies."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil, factorial, prod
from functools import lru_cache
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'live-2825/submission/ShrincsGolfCandidate/M167_2832'
BW = (SRC/'BudgetWitnesses.lean').read_text()
PARAM = (SRC/'Params.lean').read_text()
BS = (SRC/'BudgetsSign.lean').read_text()
def nat(s, k):
    return int(re.search(r'^abbrev '+k+r'\s*: Nat := (\d+)',s,re.M)[1])
def bw(k): return nat(BW,k)
def up(q,d): return F(ceil(q*d),d)
def show(q,digits=6,upper=True):
    n = ceil(q*10**digits) if upper else int(q*10**digits)
    a,b = divmod(n,10**digits)
    return f'{a}.{b:0{digits}d}'
def price(k): return F(bw(k+'_SN') << bw(k+'_IP'),bw(k+'_SD'))
def g(p,w): # geometric cost of >=1 charged draw, also bounds exhausted finite loop
    assert (1-p)*w<1 and w>=1
    return p*w/(1-(1-p)*w)
Z=F(bw('ZR_NUM'),bw('ZR_DEN'))
TOP=price('zL3Pre')*Z
BGS=price('zFr')
SIB=[F(5017,5000)]*3+[F(1)]
BITS=[23,23,30,92]
# Regen the H_msg pass mass by counting equal-size fibres (BudgetsInfra:389).
POS=992**2*512*416
Q1=2**54//(31*31*13*402*171)
Q2=2**64//212**5
KM=Q1*Q2//128500
PASS=F(POS*2**50*402*212**10*171*KM*Q2,2**256)
assert PASS*2**174==nat((SRC/'BudgetsInfra.lean').read_text(),'HMSG_PASS_174')
def affine(st,rr,tr):
    pairs=[]
    for cutoff in [0,2]:
        a,b=1,0
        for i in reversed(range(4)):
            fresh=(i>=cutoff)
            mult=(st[i] if fresh else rr[i])*tr[i]
            extra=SIB[i]*rr[i]*(F(1,2**BITS[i]) if fresh else 1)
            a,b=mult*a,mult*b+extra
        pairs.append((a,b))
    return pairs
def rounded(ab): # BudgetsSign:172, the grids used in levelCheckNat
    (a,b),(c,d)=ab
    return ((up(a,10**6),up(b,4*10**9)),(ceil(c),ceil(d)))
def rows(ab):
    (a,b),(c,d)=ab
    u=[1]
    for j in reversed(range(20)):
        x=u[0]
        # Move same-row continuations left before taking the integer ceiling.
        weight=1-Z*(1-PASS+PASS*F(j,416))
        assert weight>0
        u.insert(0,ceil(Z*PASS*BGS*(a+b*x+F(j,416*512*992)*(c+d*x))/weight))
    return u
ST=[F(bw(f'SR{i}_NUM'),bw(f'SR{i}_DEN')) for i in range(4)]
RR=[price(f'zRr{i}') for i in range(4)]
TR=[price(f'zTr{i}') for i in range(4)]
def live():
    liveab=rounded(affine(ST,RR,TR))
    assert liveab==((F(2282912911,10**6),F(78236,4*10**9)),(93832,866))
    u=rows(liveab)
    block=BS.split('def Ujt : Nat → Nat')[1].split('theorem one_le_Ujt')[0]
    assert u==[int(x) for x in re.findall(r'=> (\d+)',block)]
    print('Live U0 and moment:',u[0],show(TOP*u[0],18))
    assert TOP*u[0]==F('64401.121841777433160404')
    return u

def row(k):
    tab=dict(re.findall(r'^  \| (\d+|_) => (\d+)', PARAM.split('def '+k+' : Nat → Nat\n')[1].split('\n\n')[0],re.M))
    return [int(tab.get(str(i),tab.get('_',-1))) for i in range(4)]
W,L,V=map(row,('htW','htL','htV'))
K=nat(PARAM,'K_HIT_144')
M=nat(PARAM,'HI_A')<<nat(PARAM,'LO_A')
assert row('htPrBits')==BITS
@lru_cache(None)
def ranks(w,l,v):
    # Count digit strings separately for zero/one occurrence of digit w-2.
    a,b=[1]+[0]*v,[0]*(v+1)
    for _ in range(l):
        aa,bb=[0]*(v+1),[0]*(v+1)
        for d in range(w):
            for j in range(d,v+1):
                if d==w-2: bb[j]+=a[j-d]
                else:
                    aa[j]+=a[j-d]
                    bb[j]+=b[j-d]
        a,b=aa,bb
    return a[v]+b[v]
@lru_cache(None)
def poww(n):
    k=ceil(F(16*1024*n,bw('BUDGET_SIGN_CERT')))
    ip,fa=divmod(k,1024)
    lo,hi=10**9-1,2*10**9
    goal=(10**9)**1024<<fa
    while lo+1<hi:
        mid=(lo+hi)//2
        if mid**1024<goal: lo=mid
        else: hi=mid
    return (F(hi<<ip,10**9),ip,fa,hi)
@lru_cache(None)
def meta(i,cut):
    n=ranks(W[i],L[i],V[i]-cut)
    t=M//n
    h=ceil(F(M,t<<104))
    p=F(K*n,2**144)
    r=ceil(F(2*BITS[i]*6931471808,10**10)/(p*(2+p)))
    s=up(g(p,Z),10**7)
    assert K*t*n<2**144-1
    assert (1<<111)+(1<<33)*((n>>64)+1)<n and (1<<175)//n < 2**64 and 2*n<2**128
    if not cut:
        assert (n,t,h,r)==(nat(PARAM,'N_HTX_2' if i==2 else 'N_HTX_0'),row('htCarryT')[i],row('htAuth0HiRadix')[i],row('htMaxCtr')[i])
        assert s==ST[i] and poww(r)[0]==RR[i]
    return dict(n=n,t=t,h=h,p=p,r=r,s=s,rr=poww(r)[0],bar=(1<<175)//n)
TRIALS=32768
ATOM=F(1,M)+F(1,2**184) # 64-bit biased high digit, independent of low 120 bits
def fresh_p(m,joins):
    return F((1<<120)//m,1<<120)*(1-(joins-1)*(TRIALS+1)*ATOM)
PLO=fresh_p(256,4)
PTOP=fresh_p(161,2)
GM=g(PTOP,Z**2)
GL=g(PLO,Z**4)
HITOP=ceil(F(M,128500*161*2**96))
assert HITOP==111
def variants(cuts,lows,repeat='bound'):
    data=[meta(i,k) for i,k in enumerate(cuts)]
    rr=[e['rr'] for e in data]
    st=[e['s'] for e in data]
    tr=TR[:]
    if cuts[3]: tr[3]=poww(bw('zTr3_N')+cuts[3])[0]
    for i in lows: tr[i]*=GL
    a=affine(st,rr,tr)
    if repeat=='bound' and 0 in lows:
        # Only a danger triple (hb4 2) can revisit a built L0 tree. This
        # branch must cover a deterministic replay even with very late winner.
        tb=tr[:]
        tb[0]=TR[0]*poww(4*(TRIALS-1))[0]
        a[1]=affine(st,rr,tb)[1]
    ab=rounded(a); u=rows(ab)
    P=prod(v['r']*v['h'] for v in data)*HITOP*64*146**5*136**166
    return TOP*GM*u[0], u, ab, P
def cuts_all(total):
    for i in range(total+1):
        for j in range(total-i+1):
            for k in range(total-i-j+1):
                yield (i,j,k,total-i-j-k)
def studies():
    print('p top/low',show(PTOP,18,False),show(PLO,18,False),'G top/low',show(GM,12),show(GL,12))
    for low in ((0,),(1,),(0,1)):
        cases=[]
        for cuts in cuts_all(1+len(low)):
            x,u,ab,P=variants(cuts,low); y=variants(cuts,low,'memo')[0]
            cases.append((P>2**1336,x,cuts,y,show((1-F(P,2**1336))*100,7,False)))
        for bad,x,cuts,y,room in sorted(cases):
            print(low,cuts,'unmemoized',show(x),'memoized',show(y),'pack unused %',room,'fit',not bad)
    for i in range(4):
        for c in range(3):
            a=meta(i,c)
            print(i,c,'N',a['n'],'p',show(a['p'],14),'inv step',show(1/a['p']-1/meta(i,0)['p'],4),'T/R/hi',a['t'],a['r'],a['h'],'bar',hex(a['bar']),'sr',a['s']*10**7,'pow (ip,fa,sn)',poww(a['r'])[1:])


def pow_interval(q,n,upper,scale=10**140):
    # Outward rounding every product, exact comparison even at 2^-294.
    def div(a,b): return (a+b-1)//b if upper else a//b
    a=div(q.numerator*scale,q.denominator); b=scale
    while n:
        if n&1: b=div(b*a,scale)
        n>>=1
        if n: a=div(a*a,scale)
    return F(b,scale)
def fk(n=TRIALS):
    a=(1-3*(n+1)*ATOM)/256
    return pow_interval(1-a,n-1,True)
NL0=992*512*416
NL1=512*416
FT=pow_interval(1-PTOP,TRIALS-1,True)
OLD=F(4,2**299)+F(1,2**150)+F(1,2**146)
def fail_report(nlow):
    e=FT+nlow*fk()
    print('n trees',nlow,'power2 exponent upper via mantissa:',show(e*2**157,9), '*2^-157','total in 2^-145:',show((OLD+e)*2**145,9))
    lo,hi=20000,TRIALS
    while hi-lo>1:
        mid=(lo+hi)//2
        if OLD+FT+nlow*fk(mid)<=F(1,2**128): hi=mid
        else: lo=mid
    print('minimum candidates counting only nonzero trials for this bound:',hi)
    def f(n): return (1-3*(n+1)*ATOM)/256
    assert OLD+nlow*pow_interval(1-f(lo),lo-1,False)>F(1,2**128)
    return e
def check_security(e):
    oc=(SRC/'OccSummary160.lean').read_text()
    mc=(SRC/'MaxFormClosure.lean').read_text()
    c=1/F(M)+F(1,2**179)
    # Guessing any hidden scanned input of a fixed site vs matching its ONE output.
    assert ATOM+TRIALS*ATOM**2 < c and F(K,2**144)+256*ATOM**2 < c
    m2=F(nat(oc,'M2_B6_256'),2**256)
    B=c+PASS**2*F(nat(mc,'M2_LO_CAP_256'),2**256)/(4*c)+PASS*F(nat(oc,'MU_HI_160'),2**160)
    slack=F(2,2**367)+F(3,2**160)+F(1,2**145)+F(1,2**136)+e
    c1=2**127*(B+F(2,2**141)+(2**46*m2+slack)/65440)
    c2=2**127*(B+F(1,2**78)*(F(1,2**95)+F(2**127,2**190))+(2**78*m2+slack)/2**95)
    print('Security coefficients upper, margins lower',show(c1,14),show(c2,14),show(1-c1,14,False),show(1-c2,14,False))
    return c1,c2
def keygen():
    # Certify zK upper by powering downwards; then fixed cost and geometric up.
    zk=F(1000028058559687914,10**18)
    assert pow_interval(zk,395263,False)>=2**16
    fixed=up(pow_interval(zk,392639,True),10**9)
    v=fixed*g(PTOP,zk*zk)
    print('keygen',show(v),show(65536-v,6,False))
    return v
def wire_check(cuts,lows,P):
    # Original slots are ordered FTS, then layer-auth lists without their first item.
    bases=[4,13,22]; heights=[10,10,9]
    mk=[base+h-2 for base,h in zip(bases,heights)]
    offs=[15*(134+j) for j in mk]
    assert mk==[12,21,29] and offs==[2190,2325,2445]
    assert [144+j for j in mk]==[156,165,173]
    # Check which authentication sibling changes at every eligible position.
    hist={}
    for leaf in range(992):
        path=[k for k in range(5,10) if ((leaf>>k)^1)==(1023>>k)]
        assert len(path)==1 and leaf^1<992
        hist[path[0]]=hist.get(path[0],0)+1
    assert hist=={5:32,6:64,7:128,8:256,9:512}
    assert 128500*22%161==1 and (1<<64)%161==121
    for y in [0,159,160,161,128499,128500,(1<<120)-1,M-1,M]:
        q,r=divmod(y,128500); short,missing=divmod(q,161)
        x=y%161
        assert short*161+(22*(x-r)%161)==q
        assert (short*161+missing)*128500+r==y
    assert (HITOP*2**96*161)*128500-1 < 2**128
    new=[meta(i,k) for i,k in enumerate(cuts)]
    oldhead=row('htMaxCtr')+[70]+row('htAuth0HiRadix')+[64]
    head=[d['r'] for d in new]+[HITOP]+[d['h'] for d in new]+[64]
    assert all(prod(head[:i])>=prod(oldhead[:i]) for i in range(11)) # decoder limb bounds
    assert P==prod(head)*146**5*136**166<2**1336
    return dict(regions=[2565-len(lows),64,28,167],wide_holes=[offs[i] for i in lows]+[2565],
                small_head=head,small_suffix=[[146,5],[136,166]],product=P,
                capacity_unused=1-F(P,2**1336),changed_auth_by_height=hist)
def tails(cuts):
    n=[POS,NL0,NL1,416]; B=row('htPrT')
    loss=sum((POS//ni)*(t-1) for ni,t in zip(n,B))
    assert POS-loss>=nat(PARAM,'M_PR')
    assert 3*n[0]*16<=15*B[0]*2**BITS[0] and 2*15**11<=16**11 and B[0]//11>=164
    assert 6*n[1]<=B[1]*2**BITS[1] and B[1]>=164
    for i,expo in [(2,164),(3,161)]:
        assert n[i]**B[i]*2**expo<=factorial(B[i])*2**(B[i]*BITS[i])
    for i,k in enumerate(cuts):
        d=meta(i,k)
        assert pow_interval(1-d['p'],d['r'],True)<F(1,2**BITS[i])
    weights=[ceil(F(POS,2**b)) for b in BITS]
    assert weights==[24986,24986,196,1]
    @lru_cache(None)
    def cap(j,past):
        if j==0: return 1
        return (19+weights[0]+weights[2]+weights[3]+992*past)*cap(j-1,past)+weights[1]*cap(j-1,past+1)
    assert cap(20,0)*2**402 <= (POS-POS//8)**20
    assert PASS*F(7,8)>=F(7,2**20)
    return dict(bits=BITS,wots_fail_count_threshold=B,M_PR=POS-loss,cap_weights=weights)
def machines(S,lows,cuts):
    n=len(lows)
    # 1+49000+1+22+130+495700+HALT=544855; allow 2 more. Descending byte
    # copy: lbu, sb, decrement two pointers, bne. <=64 for all boundaries.
    # The top compact quotient is decoded as 256*q' (zero at old byte 2565).
    # Allow 256 for mod 161 on two limbs, y reconstruction, range check and
    # hook; 32 per lower OR and hooks, 64 for rank-table selection/dispatch.
    v=544857+5*(2825-2190-(n+1))+64+256+32*n+64
    assert v<=S*200
    live_cycles=(1+1+512*(3120+(462+22*130)*42+17*130)+510*(62+130)+120+130
                +130160+2**26*250+20*1680000000+55005+1)
    delta_caps=sum(meta(i,k)['r']-meta(i,0)['r'] for i,k in enumerate(cuts))
    # Engineering envelopes: 4*(130+19+16) = 660 before glue. Allow 1000 per
    # trial (including trial 0), both lower builds in every full row + top once;
    # 198 cycles per additional WOTS counter, and 4M for all capture/commit,
    # dispatch and compaction (about 97 cycles per internal-node visit even
    # at 40*1022 visits, well beyond a height/base check).
    s=live_cycles+TRIALS*1000*(20*n+1)+20*delta_caps*198+4000000
    assert s<2**36
    return dict(verify=v,verify_limit=200*S,verify_room=200*S-v,extra_lower_hashes_max=4*(TRIALS-1)*n*20,
       sign_cycles_live=live_cycles,sign_cycle_envelope=s,sign_cycle_room=2**36-s,top_extra_calls_max=2*(TRIALS-1))
def fullmeta(i,k):
    d=meta(i,k); n=d['n']; r=d['r']; t=d['t']
    return dict(layer=i,L=L[i],w=W[i],V=V[i]-k,N=n,N_low64=n%(1<<64),N_high64=n>>64,
                p_hit=d['p'],N_ACC=K*n,K_times_T=K*t,raw144_gate=K*t*n,htCarryT=t,
                htMaxCtr=r,htAuth0RemLim=ceil(F(M,t)),htAuth0HiRadix=d['h'],
                barrett=hex(d['bar']),SR_num=int(d['s']*10**7),SR_den=10**7,
                zRr_IP_FA_SN_SD=[*poww(r)[1:],10**9],
                zTr_blocks=bw(f'zTr{i}_N')+(k if i==3 else 0),
                zTr_IP_FA_SN_SD=[*poww(bw(f'zTr{i}_N')+(k if i==3 else 0))[1:],10**9])
def approx_min_shared():
    # The ordinary (zero) candidate really is fresh on the initial build:
    # its final byte misses with probability 255/256 independent of L.
    for n,passes in [(27566,False),(27567,True)]:
        f=(1-3*(n+1)*ATOM)/256
        b=OLD+FT+(NL0+NL1)*F(255,256)*pow_interval(1-f,n-1,passes)
        assert (b<F(1,2**128))==passes
def main():
    lu=live()
    for name in ['zL3Pre','zFr']+[f'z{k}{i}' for i in range(4) for k in ('Rr','Tr')]:
        w=bw(name+'_N'); pr,ip,fa,sn=poww(w)
        assert (pr,ip,fa,sn)==(price(name),bw(name+'_IP'),bw(name+'_FA'),bw(name+'_SN'))
    assert pow_interval(Z,3744996,False)>=65536
    if '--sweep' in sys.argv: studies()
    global_e=FT+(NL0+NL1)*fk()
    out=dict(live_U=lu,live_moment=TOP*lu[0],K_HIT_144=K,sign_z=Z,top_prefix=TOP,
             top_hit_lower=PTOP,low_hit_lower=PLO,top_factor=GM,low_factor=GL,
             layer0_dirty_factor=poww(4*(TRIALS-1))[0],top_fail_upper=FT,one_lower_fail_upper=fk(),
             fts_pass=PASS,keygen_moment=keygen(),coeff_upper=check_security(global_e),rows={})
    for low,cuts in [((0,),(1,1,0,0)),((0,1),(1,1,0,1))]:
        S=2824-len(low); x,u,ab,P=variants(cuts,low)
        cases={str(c):variants(c,low)[0] for c in cuts_all(1+len(low))}
        assert x==min(cases.values()) and x<2**16
        assert variants(cuts,low,'memo')[0]==x
        wire=wire_check(cuts,low,P)
        eff=fail_report(sum([NL0,NL1][i] for i in low))
        v=64+525+sum(V)-sum(cuts)
        assert v==4121*S//5024 and (v+1)*5024>4121*S
        out['rows'][S]=dict(lows=low,cuts=cuts,meta=[fullmeta(i,k) for i,k in enumerate(cuts)],
                wire=wire,affine=ab,U=u,sign_moment=x,sign_room=65536-x,exhaustion_union=eff,
                completeness_upper=OLD+eff,verify_hash_blocks=v,cross_slack=S*4121-v*5024,
                tail_witnesses=tails(cuts),machine_estimates=machines(S,low,cuts),cut_sweep=cases)
        print('Size',S,'U0',u[0],'sign upper',show(x),'room (down)',show(65536-x,6,False))
    approx_min_shared()
    assert FT<F(1,2**294) and global_e<F(1,2**157) and OLD+global_e<F(1,2**145)
    assert max(out['coeff_upper'])<1
    z589=132<<120
    assert ceil(F(z589,128634*161*2**96))==107 and ceil(F(z589,128634*257*2**96))==67 and 128634*117%257==1
    out['pr589']=dict(nominal_sizes=[2823,2822,2821],top_radix_mod161=107,top_radix_mod257=67,
                       cap2821=2821*4121//5024,cycle_deficit_before_restore=564799-2821*200)
    output=Path(__file__).with_name('witnesses.json')
    output.write_text(json.dumps(out,default=str,indent=2)+'\n')
    print('Wrote',output.name)
if __name__=='__main__': main()
