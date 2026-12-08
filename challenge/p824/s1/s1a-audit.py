"""Paper audit, using only the standard library. Run: python3 work/audit.py."""
from fractions import Fraction as F
from functools import cache
from math import ceil, gcd, prod
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TREE = ROOT / 'live-2825/submission/ShrincsGolfCandidate/M167_2832'
def source(name):
    return (TREE / (name + '.lean')).read_text()
BW, BS, BI, PA = map(source, ('BudgetWitnesses', 'BudgetsSign', 'BudgetsInfra', 'Params'))

def match(s, pat):
    return re.search(pat, s, re.M)[1]

def lit(s, name):
    return int(match(s, rf'^abbrev {name}\s+: Nat := (\d+)\s*(?:--[^\n]*)?$'))

def row(s, name, n=4):
    decl = match(s, rf'^def {name} : Nat → Nat\n((?:  \| [^\n]*\n)+)')
    tab = dict(re.findall(r'\| (\d+|_) => (\d+)', decl))
    return [int(tab.get(str(i), tab.get('_', -1))) for i in range(n)]

def dec(x, digits=12, up=False):
    x = F(x)
    unit = 10**digits
    v = ceil(x * unit) if up else (x * unit).__floor__()
    sign = '-' if v < 0 else ''
    a, b = divmod(abs(v), unit)
    return f'{sign}{a}.{b:0{digits}}'

z = F(lit(BW, 'ZR_NUM'), lit(BW, 'ZR_DEN'))
def price(prefix):
    return F(lit(BW, prefix+'_SN'), lit(BW, prefix+'_SD')) * 2**lit(BW, prefix+'_IP')

ZL3 = price('zL3Pre') * z
FR = price('zFr')
PM = F(lit(BI, 'HMSG_PASS_174'), 2**int(match(BI, r'^abbrev HMSG_DEN_174 : Nat := 2 \^ (\d+)')))
R = row(PA, 'htMaxCtr')
bits = row(PA, 'htPrBits')
def retry(j, v, ab, fr=FR):
    (a,b), (c,e) = ab
    den = 1 - z*(1-PM+PM*F(j,416))
    assert den > 0
    return z*PM*fr*(a+b*v+F(j,416*512*992)*(c+e*v))/den

def ceildiv(a, b):
    return -(-a // b)

def up(x, den):
    return F(ceil(x*den), den)

@cache
def ranks(w,L,v):
    # [x^v](A^L + L x^(w-2) A^(L-1)), with A=sum_{0<=i<w,i!=w-2} x^i.
    def mult(a):
        pref = [0]
        for t in a:
            pref.append(pref[-1]+t)
        return [pref[j+1] - pref[max(0,j-w+1)] - (a[j-(w-2)] if j>=w-2 else 0)
                for j in range(v+1)]
    a = [1]+[0]*v
    for _ in range(L-1):
        a = mult(a)
    return mult(a)[v] + L*a[v-(w-2)]

W, L, V = (row(PA,k) for k in ('htW','htL','htV'))
K = lit(PA,'K_HIT_144')
T = lit(PA,'HMSG_T_MSG')
M = lit(PA,'HI_A') << lit(PA,'LO_A')
topHi = lit(PA,'AUTH_TOP_HI_RADIX')
wireProduct = lit(BW,'SMALL_PROD_CERT')
carry, authHi = (row(PA,k) for k in ('htCarryT','htAuth0HiRadix'))
oldN = [ranks(*x) for x in zip(W,L,V)]
assert oldN == [lit(PA,'N_HTX_0'), lit(PA,'N_HTX_0'), lit(PA,'N_HTX_2'), lit(PA,'N_HTX_0')]
assert wireProduct == prod(R)*topHi*prod(authHi)*64*lit(PA,'HI_1')**5*lit(PA,'HI_A')**166

@cache
def powprice(n):
    # Exact reproduction of BudgetWitnesses' 1/1024-bit grid.
    ip,fa = divmod(ceildiv(16*n*1024,lit(BW,'BUDGET_SIGN_CERT')),1024)
    scale = 10**9
    target = (scale**1024)<<fa
    lo, hi = scale-1, 2*scale
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**1024>=target: hi=mid
        else: lo=mid
    return F(hi<<ip,scale)

def geo(p,t):
    assert 0 < p <= 1 and 0 < 1-(1-p)*t
    return p*t/(1-(1-p)*t)

def affine(sr,rr,tr):
    ab = []
    for dirty in (0,2):
        a,b = 1,0
        for i in reversed(range(4)):
            fresh = i>=dirty
            succ = (sr[i] if fresh else rr[i])*tr[i]
            fail = (F(5017,5000) if i<3 else 1)*rr[i]/(2**bits[i] if fresh else 1)
            a,b=succ*a,succ*b+fail
        ab.append((a,b))
    return ab

def pots(ab):
    us = [1]
    for j in reversed(range(20)):
        us.append(ceil(retry(j,us[-1],ab)))
    return us[::-1]

def affine_upper(ab):
    return [(up(ab[0][0],10**6),up(ab[0][1],4*10**9)),(ceil(ab[1][0]),ceil(ab[1][1]))]

def wots(cut):
    # Preserve live power-of-two rejection witnesses/PRTail with the smallest
    # counter satisfying BudgetsInfra's rational sufficient condition.
    N, caps, ct, hi = oldN[:], R[:], carry[:], authHi[:]
    sr = [F(lit(BW, f'SR{i}_NUM'), lit(BW, f'SR{i}_DEN')) for i in range(4)]
    rr, tr = [[price(f'{k}{i}') for i in range(4)] for k in ('zRr','zTr')]
    if cut is not None:
        i = cut
        N[i] = ranks(W[i],L[i],V[i]-1)
        p = F(K*N[i],2**144)
        ct[i] = M//N[i]
        assert K*ct[i]*N[i]<2**144-1 and ct[i]*N[i]<=M
        caps[i] = ceil(F(2*bits[i]*6931471808,10**10)/(2*p+p*p))
        hi[i] = ceildiv(M,ct[i]<<104)
        sr[i] = up(geo(p,z),10**7)
        rr[i] = powprice(caps[i])
        if i==3: tr[i]=powprice(lit(BW,'zTr3_N')+1)
    for i in range(4):
        p=F(K*N[i],2**144)
        assert caps[i]*(2*p+p*p) >= F(2*bits[i]*6931471808,10**10)
        assert geo(p,z)<=sr[i]
    return N,caps,ct,hi,affine(sr,rr,tr)

def topwidth(m,raw):
    return ceildiv(M,T*m*256**raw)

def packing(caps,hi,raw=12):
    other = prod(caps)*prod(hi)*64*146**5*136**166
    small = 167+12-raw
    room = 256**small//other
    m=next(i for i in range(1,1000) if gcd(T,i)==1 and topwidth(i,raw)<=room)
    assert (2565+4*13+raw+28+small)==2824
    return m,topwidth(m,raw),room,F(256**small,other*topwidth(m,raw))

def power_bound(x,n,upper,unit=10**140):
    # Outward interval endpoint by integer binary powering, even for very large n.
    def rnd(a,b):
        return ceildiv(a,b) if upper else a//b
    a = rnd(x.numerator*unit,x.denominator); y=unit
    while n:
        if n&1: y=rnd(y*a,unit)
        n//=2
        if n: a=rnd(a*a,unit)
    return F(y,unit)

def search_hit(m,merkle=M):
    # Conditional on the biased high digit, the independent low limb is uniform.
    atom = F(1,merkle) + F(1,2**184)
    return (1-32769*atom)*F((2**120)//m,2**120)

def revised():
    zk=F(1000028058559687914,10**18)
    nb=lit(BW,'KEYGEN_COMPS_CERT')
    assert power_bound(zk,lit(BW,'BUDGET_KEYGEN_CERT'),False)>=65536
    # The following is an exact upper bound, not an assertion that a random moment is rational.
    zkfix = up(power_bound(zk,nb,True),10**9)
    print('Fixed keygen bound:',zkfix)
    for cut in (None,0,1,2,3):
        N,caps,ct,hi,ab=wots(cut)
        m,h,room,fill=packing(caps,hi)
        us=pots(affine_upper(ab))
        p=search_hit(m)
        gs,gk=geo(p,z*z),geo(p,zk*zk)
        sg,kg=ZL3*us[0]*gs,zkfix*gk
        print('cut',cut,'N/cap/Tcarry/h',N,caps,ct,hi)
        print('  pack: raw12 m,h,allowed,capacity/product',m,h,room,dec(fill,9),
              'raw11 alternative',packing(caps,hi,11)[:3])
        print('  U0',us[0],'sign/key (ceil)',dec(sg,12,True),dec(kg,12,True),
              'margins (floor)',dec(65536-sg),dec(65536-kg))
        print('  search p,sign/key factors',dec(p,14),dec(gs,12,True),dec(gk,12,True))
        if cut is not None:
            print('  additional mean draws',dec(1/F(K*N[cut],2**144)-1/F(K*oldN[cut],2**144),6))
            assert sg<65536 and kg<65536

def selected():
    """Emit all the numbers needed for a replacement witness; no decimal decisions."""
    N,cap,ct,hi,ab=wots(2)
    m,h,room,fill=packing(cap,hi)
    assert (m,h,room)==(161,111,111)
    other=wireProduct//topHi
    # Even a continuous split cannot accommodate 159 on the untouched row.
    assert M*other > 159*T*2**(96+1336)
    assert topwidth(159,12)==112 and topwidth(251,12)==71
    alt_m,alt_h,_,alt_fill=packing(cap,hi,11)
    assert (alt_m,alt_h)==(159,28589)
    other2=prod(cap)*prod(hi)*64*146**5*136**166
    assert M*other2 > 158*T*2**(96+1336)
    wide=prod(cap)*h*prod(hi)*64
    assert wide>=prod(R)*topHi*prod(authHi)*64
    P=wide*146**5*136**166
    assert P<2**1336<(P<<1)
    # Prefix/shrink bounds at all decode stages stay valid, including for invalid wires.
    oldhead=R+[topHi]+authHi+[64]; newhead=cap+[h]+hi+[64]
    assert all(prod(newhead[:j])>=prod(oldhead[:j]) for j in range(11))
    assert all(0<d<2**32 for d in newhead)

    pm=search_hit(m)
    zk=F(1000028058559687914,10**18)
    kfix=up(power_bound(zk,392639,True),10**9)
    A=affine_upper(ab)
    U=pots(A)
    gs,gk=geo(pm,z*z),geo(pm,zk*zk)
    sg,kg=ZL3*U[0]*gs,kfix*gk
    for j in range(20):
        assert retry(j,U[j+1],A)<=U[j]
    assert len(U)==21 and U[0]==20165 and sg < 65536 and kg < 65536
    pw=F(K*N[2],2**144)
    assert powprice(cap[2])==8*F(1135709415,10**9) and up(geo(pw,z),10**7)==F(11186809,10**7)
    assert (M-1)//ct[2] < hi[2]*2**104
    assert 2**111+2**33*(N[2]//2**64+1)<N[2] and 2*N[2]<2**128 and 2**175//N[2]<2**64

    # Completeness/PRTail use the *same* range bits at all four layers.
    for i in range(4):
        assert power_bound(1-F(K*N[i],2**144),cap[i],True)<=F(1,2**bits[i])
    ht_inst=prod(row(PA,'htN'))
    w=[ceildiv(ht_inst,2**b) for b in bits]
    assert w==[24986,24986,196,1]
    @cache
    def nc(n,j):
        return 1 if not n else (19+w[0]+w[2]+w[3]+992*j)*nc(n-1,j)+w[1]*nc(n-1,j+1)
    assert nc(20,0)<<402 <= (ht_inst-ht_inst//8)**20
    assert F(7,8)*PM>=F(7,2**20)  # live msg_tail32
    pad=power_bound(1-pm,32767,True)
    assert pad < F(1,2**294)
    fail=4*F(1,2**299)+F(1,2**146)+F(1,2**150)+F(1,2**294)
    assert fail<F(1,2**145)

    # SecFinish:123,165, even if we explicitly union in the new pad-loss event.
    occ=source('OccSummary160')
    c=F(1,M)+F(1,2**179)
    muHi=F(lit(occ,'MU_HI_160'),2**160)
    m2lo=F(lit(source('MaxFormClosure'),'M2_LO_CAP_256'),2**256)
    m2=F(lit(occ,'M2_B6_256'),2**256)
    B=c+PM**2*m2lo/(4*c)+PM*muHi
    slack=2*F(1,2**367)+3*F(1,2**160)+F(1,2**145)+F(1,2**136)+F(1,2**294)
    C1=(B+F(2,2**141)+(2**46*m2+slack)/65440)*2**127
    C2=(B+F(1,2**78)*(F(1,2**95)+F(2**127,2**190))+(2**78*m2+slack)/2**95)*2**127
    assert max(C1,C2)<1

    # m=257 needs no unreported packing slack on PR589.
    pp=search_hit(257,132<<120)
    hp=ceildiv(132<<120,128634*257*2**96)
    assert hp==67 and gcd(128634,257)==1
    assert power_bound(1-pp,32767,True)<F(1,2**184)

    metadata={
        'row':'c5cfe450 + top search, m=161, V[2]=470',
        'signature_layout':[2565,64,28,167], 'S_BYTES':2824, 'VERIFY_COMPS':2316,
        'verify_integer_slack':4121*2824-5024*2316,
        'REGION1_top_raw_bytes':12, 'AUTH_TOP_HI_RADIX':h, 'smallRadList_head':newhead,
        'SMALL_PROD_CERT':P, 'packing_capacity_minus_product':2**1336-P,
        'packing_unused_fraction':str(1-1/fill),
        'N_HTX_2':N[2], 'htCarryT_2':ct[2], 'htMaxCtr_2':cap[2], 'htAuth0HiRadix_2':hi[2],
        'N_ACC_2':K*N[2], 'hit_2':str(pw),'HT_META_2_offset_64':K*ct[2],
        'HT_META_2_offset_72':hex(N[2]%2**64),'HT_META_2_offset_80':hex(N[2]//2**64),
        'BARRETT_M2':hex(2**175//N[2]), 'SR2_NUM':11186809,
        'zRr2_N_IP_FA_SN_SD':[cap[2],3,188,1135709415,10**9],
        'affines_rounded':[[str(x) for x in pair] for pair in A], 'Ujt_0_through_20':U,
        'live_signing_bound':str(ZL3*20130),'zL3':str(ZL3),'key_fixed':str(kfix),
        'p_min_nonzero_trial':str(pm),'z_sign_upper':str(z),'z_key_upper':str(zk),
        'search_factor_sign':str(gs),'search_factor_key':str(gk),
        'signing_bound':str(sg), 'signing_margin':str(65536-sg),
        'keygen_bound':str(kg),'keygen_margin':str(65536-kg),
        'all_message_failure_upper':str(fail), 'failure_margin':str(F(1,2**128)-fail),
        'O5_per_query_piece1_over_target':str(C1),'O5_per_query_piece2_over_target':str(C2),
        'cycle_ledger':cycles(h), 'raw11_alternative':{'m':alt_m,'top_hi':alt_h,'small':168,
          'unused_fraction':str(1-1/alt_fill),'signing_bound':str(ZL3*U[0]*geo(search_hit(159),z*z)),
          'keygen_bound':str(kfix*geo(search_hit(159),zk*zk))},
        'pr589':{'m_without_packing_slack':257,'top_hi':hp,'inverse':pow(128634,-1,257),
          'keygen_bound':str(kfix*geo(pp,zk*zk)), 'pre_search_signing_ceiling':str(65536/geo(pp,z*z))}
    }
    (Path(__file__).parent/'witnesses.json').write_text(json.dumps(metadata,indent=2)+'\n')
    print('Selected: upper sign/key and lower margins at 1e-6:',
          dec(sg,6,True),dec(kg,6,True),dec(65536-sg,6),dec(65536-kg,6))
    print('Selected security coefficients (up):',dec(C1,12,True),dec(C2,12,True))
    print('Pending m=257: key upper',dec(kfix*geo(pp,zk*zk),9,True))

def cycles(h):
    # Verifier design ledger (not a measurement or a certificate for an image).
    # Insert a zero at byte 2565: a wide decode using the NEW radix returns Q=256*q'.
    # Shift Q back using 4 RV64 shifts/ORs. At the existing isolated height-8 hook:
    #   d = (((xh % m)*121 + (xl % m) + m - r%m)*22) % m
    #   yl = MUL(ql,mT); yh = MULHU(ql,mT) + MUL(qh,mT)
    #   a = MUL(d,T)+r; finalLo = yl+a; finalHi = yh + SLTU(finalLo,yl)
    #   branch if finalHi >= 136<<56; else store 2 limbs and zero high bit.
    # Four REMU, six MUL-family (2 digit, 4 product): 40 cycles. Above uses
    # <20 additional single-cycle register ops/stores, <20 more for constant
    # materialization/addressing/loads/branches. Even save+restore of 31 registers,
    # two SP adjustments and the dispatch jumps fit the 256-cycle allowance.
    mask=2**64-1; m=161
    assert (2**64 % m,pow(T,-1,m))==(121,22)
    assert (2*m + (m-1)*121)*22<2**64
    assert h*2**96*m*T<=2**128 and M==(136<<56)<<64
    for rd in range(m):
        for xd in range(m):
            d=((xd+m-rd)*22)%m
            assert (T*d+rd)%m==xd
    for qprime in [0,1,mask,mask+1,(M-1)//(T*m),h*2**96-1]:
        qw=qprime<<8
        ql=((qw&mask)>>8)|(((qw>>64)<<56)&mask); qh=(qw>>64)>>8
        assert qprime==qh*2**64+ql
        for r in [0,1,T-1,(M-1)%T,M%T]:
            for x in [0,2**64,M-1,(M-1)%m,M%m]:
                d=((((x>>64)%m)*121+(x&mask)%m+m-r%m)*22)%m
                bottom=ql*(m*T); yl=bottom&mask
                yh=(bottom>>64)+qh*(m*T)
                lo=(yl+T*d+r)&mask; reduced=(yh+(lo<yl))*2**64+lo
                q=m*qprime+d
                assert reduced==T*q+r and reduced%m==x%m and reduced<2**128
                assert (reduced<M)==((reduced>>64)<136<<56)
    base=1+49000+1+22+130+495700+1
    extra=3+4*(2824-2565)+2
    envelope=544857+extra+256
    assert base==544855 and extra==1041 and envelope==546154
    assert 26500+2+744937*52+50022+14000000 < 61000000
    assert 186000+2+744937*198+50022+94000000 < 272000000
    # Very conservative termination allowances: 512 cycles per additional top trial;
    # 10000 extra setup/pack cycles. The live expensive-attempt envelope stays valid.
    bl3=512*(3120+(462+22*130)*42+17*130)+510*(62+130)+120+130
    term=bl3+250*(2**26)+20*1680000000+130160+55005+10000+512*32768
    assert term<2**36
    return {'live_export':565000,'live_component_bound':base,'published_conservative_bound':544857,
            'paper_expand':extra,'paper_late_restore_allowance':256,'new_upper':envelope,
            'margin':200*2824-envelope,'sign_termination_upper':term}

def live():
    us = row(BS, 'Ujt', 21)
    for label in ['zL3Pre','zFr',*(f'z{k}{i}' for k in ('Rr','Tr') for i in range(4))]:
        n,ip,fa,sn,sd=(lit(BW,label+'_'+key) for key in ('N','IP','FA','SN','SD'))
        assert 16*n*1024 <= (1024*ip+fa)*lit(BW,'BUDGET_SIGN_CERT')
        assert (sd**1024<<fa) <= sn**1024
    def real_const(name):
        rhs = match(BS, rf'^noncomputable def {name} : ℝ := (.+)$')
        nums = list(map(int, re.findall(r'\d+',rhs)))
        return F(*nums)
    ab = [(real_const(f'a{i}R'),real_const(f'b{i}R')) for i in (0,2)]
    assert all(a<=c and b<=d for (a,b),(c,d) in zip(wots(None)[4],ab))
    assert affine_upper(wots(None)[4])==ab
    assert pots(ab)==us
    assert all(retry(j, us[j+1], ab) <= us[j] for j in range(20))
    val = ZL3 * us[0]
    assert F(64401115,1000) <= val < F(64401125,1000)
    print('Live: 20 retry rows; zL3 * U0 =', val, '=', dec(val,18))

if __name__ == '__main__':
    live()
    revised()
    selected()
