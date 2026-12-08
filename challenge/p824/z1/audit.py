"""Generate constants.json. Stdlib only. Recompute first; read the studies only for assertions.
Fractions are serialized as integers or 'numerator/denominator'. No floating point witnesses."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import ceil, factorial, prod
from pathlib import Path
import json, re
from row import MAIN, FALLBACK, M, HIT, TMSG, TRIALS as R, N, H, L, W, OFF, cumulative

OUT=Path(__file__).resolve().parent
SRC=OUT.parent/'live-2825/submission/ShrincsGolfCandidate/M167_2832'
def src(k): return (SRC/(k+'.lean')).read_text()
def lit(f,k):
    return int(re.search(r'^abbrev '+k+r'\s*: Nat := (\d+)',src(f),re.M)[1])
def band(f,k):
    m=re.search(r'^def '+k+r' : Nat → Nat\n((?:  \| .*\n)+)',src(f),re.M)
    d=dict(re.findall(r'\| (\d+|_) => (\d+)',m[1])); return tuple(int(d.get(str(i),d.get('_'))) for i in range(4))

bits=band('Params','htPrBits'); oldv=band('Params','htV')
assert (N,H,L,W,OFF)==tuple(band('Params',s) for s in ('htN','htHeight','htL','htW','htBitOffset'))
assert bits==(23,23,30,92) and M==lit('Params','HI_A')<<lit('Params','LO_A')
assert TMSG==lit('Params','HMSG_T_MSG') and HIT==lit('Params','K_HIT_144')
def up(x,d): return F(ceil(x*d),d)
def pw(x,n,upper=True):
    # Directed fixed-point repeated squaring, including roundoff at the initial conversion.
    d=10**144; f=ceil if upper else int
    def mul(a,b): return (a*b+(d-1 if upper else 0))//d
    p=f(x*d); a=d
    while n:
        if n&1: a=mul(a,p)
        n//=2
        if n: p=mul(p,p)
    return F(a,d)

bw=lambda s:lit('BudgetWitnesses',s)
B=bw('BUDGET_SIGN_CERT'); Z=F(bw('ZR_NUM'),bw('ZR_DEN'))
ZK=F(1000028058559687914,10**18)
assert pw(Z,B,False)>=65536 and pw(ZK,bw('BUDGET_KEYGEN_CERT'),False)>=65536
@lru_cache(None)
def exponent(n):
    ip,fa=divmod(ceil(F(16*n*1024,B)),1024); d=10**9
    lo,hi=d-1,d*2
    while hi-lo>1:
        v=(lo+hi)//2
        if v**1024>=d**1024<<fa: hi=v
        else: lo=v
    return [n,ip,fa,hi,d]
def price(n):
    _,i,_,u,d=exponent(n); return F(u<<i,d)
def geo(p,x):
    assert 0<(1-p)*x<1
    return p*x/(1-(1-p)*x)
a=1/F(M)+F(1,2**184)
def ph(c,m): return (1-(c-1)*(R+1)*a)*F((1<<120)//m,1<<120)
pt,pl=ph(2,161),ph(4,256); gt,gl=geo(pt,Z**2),geo(pl,Z**4)
KGfix=up(pw(ZK,392639),10**9); KG=KGfix*geo(pt,ZK**2)
ft,fl=pw(1-pt,R-1),pw(1-pl,R-1)
assert ft<F(1,2**294)
POS=prod(N); q1=2**54//(12493*402*171); q2=2**64//212**5
Pmsg=F(POS*2**50*402*212**10*171*(q1*q2//TMSG)*q2,2**256)
assert Pmsg*2**174==lit('BudgetsInfra','HMSG_PASS_174')
SIB=[F(5017,5000)]*3+[F(1)]
leaf=[(l+1)//2+l*(w-1)+6 for l,w in zip(L,W)]
sib=leaf[:3]+[0]; pre=416*leaf[3]+96*7+510
bg=[256*(2+4*20+4*16+2*10+3),10*256*(16+16*4+8*8+4*8+2*7+15),
    16*(16+16*10+8*10+4*9+2*7+15),14]
fts=sum(bg); assert fts==573214 and pre==392638

# Independent whole-string transfer (exactly zero or one distinguished digit).
@lru_cache(None)
def rank(w,l,v):
    c=[[1]+[0]*v,[0]*(v+1)]; b=w-2
    for _ in range(l):
        nxt=[[0]*(v+1) for _ in c]
        for s in range(v+1):
            for k in (0,1):
                for d in range(min(s,w-1)+1):
                    if d!=b or k: nxt[k][s]+=c[k-(d==b)][s-d]
        c=nxt
    return sum(x[-1] for x in c)
def metadata(i,v):
    w,l=W[i],L[i]; n=rank(w,l,v); t=M//n; wh=F(HIT*n,2**144)
    cap=ceil(F(2*bits[i]*6931471808,10**10)/(wh*(2+wh)))
    hi=(M-1)//(t<<104)+1; bar=(1<<175)//n
    assert 2**111+2**33*((n>>64)+1)<n and 2*n<2**128 and bar<2**64
    assert HIT*t*n<2**144-1 and cap<2**24 and pw(1-wh,cap)<F(1,2**bits[i])
    bc=((N[i]-1)*leaf[i]+((1<<H[i])-N[i])*7+(1<<H[i])-2 if i<3 else (l+1)//2+l*(w-1)-v)
    meta=[H[i],N[i],OFF[i],l,w,v,t,cap,HIT*t,n%(1<<64),n>>64,bar,
          0x28000 if i==2 else 0x10000,l//2,(51,72,93,113)[i],(138,147,156,164)[i]]
    return dict(htV=v,N_HTX=n,htCarryT=t,htMaxCtr=cap,htAuth0RemLim=(M-1)//t+1,
                htAuth0HiRadix=hi,htBarrettM=hex(bar),HT_META=meta,N_ACC=HIT*n,
                gate=HIT*t*n,wotsHit=wh,SR_num=ceil(geo(wh,Z)*10**7),htSibCost=sib[i],
                htTreeCost=bc,zTr=exponent(bc+sib[i]),zRr=exponent(cap))

rowsold=[metadata(i,oldv[i]) for i in range(4)]
oldcaps=[e['htMaxCtr'] for e in rowsold]
def rows(vs,search):
    mm=[metadata(i,v) for i,v in enumerate(vs)]
    short=3 in search
    head=[e['htMaxCtr'] for e in mm]+[(M-1)//(TMSG*(161 if short else 1)<<(96 if short else 104))+1]+[e['htAuth0HiRadix'] for e in mm]+[64]
    rad=head+[146]*5+[136]*166; sm=prod(rad)
    assert sm<2**1336
    holes=[(15*(134+band('Scheme','htMerkleOff')[i]+H[i]-2) if i!=3 else 2565) for i in search]
    size=2825-len(holes); vp=[1+6+d+h-(i<3) for i,(d,h) in enumerate(zip(vs,H))]
    vc=1+525+sum(vp)
    pairs=[]; unclipped=[]
    for stale in (False,True):
        # Forward probability-cost mass: accumulate each potential failure at its own layer.
        reach=F(1); fail=F(0)
        for i,e in enumerate(mm):
            dirty=stale and i<2; capprice=price(e['htMaxCtr'])
            fail+=reach*SIB[i]*capprice*(1 if dirty else F(1,2**bits[i]))
            reach*=capprice if dirty else F(e['SR_num'],10**7)
            reach*=price(e['htTreeCost']+e['htSibCost'])
            if i in search and i<3:
                reach*=price(4*(R-1)) if i==0 and stale else gl
        unclipped.append([reach,fail])
        pairs.append([ceil(reach),ceil(fail)] if stale else [up(reach,10**6),up(fail,4*10**9)])
    (aa,bb),(cc,dd)=pairs
    U=[0]*20+[1]; checks=[]
    for j in reversed(range(20)):
        branch=F(j,prod(N[1:])); selfw=Z*(1-Pmsg+Pmsg*F(j,N[3]))
        rhs=Z*Pmsg*price(fts)*(aa+bb*U[j+1]+branch*(cc+dd*U[j+1]))
        assert selfw<1
        U[j]=ceil(rhs/(1-selfw)); checks.append(U[j]-(selfw*U[j]+rhs))
    assert min(checks)>=0
    moment=price(pre)*Z*U[0]*(gt if short else 1)
    ntrees=[prod(N[i+1:]) for i in search]; eps=sum(n*(ft if i==3 else fl) for n,i in zip(ntrees,search))
    total=eps+F(4,2**299)+F(1,2**150)+F(1,2**146)
    assert eps<F(1,2**157) and total<F(1,2**145) and moment<65536
    c=1/F(M)+F(1,2**179); m2=F(lit('OccSummary160','M2_B6_256'),2**256)
    base=c+Pmsg*F(lit('OccSummary160','MU_HI_160'),2**160)+Pmsg**2*F(lit('MaxFormClosure','M2_LO_CAP_256'),2**256)/(4*c)
    slack=F(2,2**367)+F(3,2**160)+F(1,2**145)+F(1,2**136)+eps
    coeff=[2**127*(base+F(2,2**141)+(2**46*m2+slack)/65440),
           2**127*(base+F(1,2**78)*(F(1,2**95)+F(2**127,2**190))+(2**78*m2+slack)/2**95)]
    assert max(coeff)<1 and a+R*a*a<c and F(HIT,2**144)+R*a*a<c
    m=len(search)-short
    kgbase=512*(3120+(462+22*130)*42+17*130)+510*(62+130)+120+130
    sgbase=3+kgbase+130160+250*2**26+20*1680000000+55005
    vbudget=544857+(5*(size-min(holes))+64+256+32*m+64 if holes else 0)
    sbudget=sgbase+1000*R*(20*m+short)+(4_000_000 if short else 0)+198*20*sum(e['htMaxCtr']-u for e,u in zip(mm,oldcaps))
    kbudget=kgbase+(R*1000+2048 if short else 11)
    assert vc*5024<=size*4121 and vbudget<=200*size and max(sbudget,kbudget)<2**36
    return dict(S_BYTES=size,WIDE_BYTES=2825,searched=list(search),layers=mm,VERIFY_COMPS=vc,VERIFY_BY_LAYER=vp,
        VERIFY_BGS=[49,10*42,53,3],KEYGEN_COMPS_base=pre+1,KEYGEN_CALLS_base=pre+1-512*5,
        AUTH_TOP_HI_RADIX=head[4],smallHead=head,verify_cycle_ceiling=200*size,
        verify_cross_slack=4121*size-5024*vc,regions=[2565-m,65-short,28,167],
        holes=holes,smallRadList=rad,SMALL_PROD_CERT=sm,SMALL_unused=1-F(sm,2**1336),
        authTopRemLim=(M-1)//TMSG+1,wireQuotientLim=(M-1)//(TMSG*(161 if short else 1))+1,
        affine=pairs,affine_exact=unclipped,
        A0_UB_1E12=ceil(unclipped[0][0]*10**12),B0_UB_1E12=ceil(unclipped[0][1]*10**12),
        Ujt=U,level_slack=list(reversed(checks)),sign_moment=moment,sign_ceil_millionths=ceil(moment*10**6),
        reachable_trees=ntrees,pad_union_upper=eps,completeness_upper=total,
        cMax=c,O5_base=base,O5_normalized_upper=coeff,Kg_live_heap_cycle_bound=kgbase,
        verify_allowance=vbudget,sign_allowance=sbudget,keygen_allowance=kbudget,
        max_extra_calls=(2*short+80*m)*(R-1))

def machine():
    files=['ImagesData','ImagesSign','ImagesData']
    keys=['keygen','sign','verify']; labels=['KG','SG','VF']
    names=['LayoutKeygen','LayoutSign','LayoutVerify']
    mainNames=[('kg_start','build_l3_heap','hout_nodem','hash_merge_m'),
               ('sg_start','sg_trial_loop','sg_fail','sg_success','build_l3_heap','ht_subtree','ht_sign','pack_sig',
                'hout_nodem','hash_merge_m','divmod_128_64','build_dp0_only','build_cum_a','unrank_wots_mitm'),
               ('vf_start','vf_fail','unpack_sig','ht_verify','hv_mk_loop','hv_sib_ready','hv_top_odd','hv_ok','hv_fail',
                'hout_nodem','hash_merge_m','build_dp0_only','build_cum_a','unrank_wots_mitm')]
    vecNames=[['KG_PAD_TOP'],['SG_PAD_TOP','SG_CAPTURE','SG_PAD_LOWER','SG_PACK_PREP','SG_COMPACT'],
              ['VF_EXPAND','VF_NORMALIZE','VF_LOWER','VF_TOP']]
    led={}
    for key,f,layout,lbl,routines,vectors in zip(keys,files,names,labels,mainNames,vecNames):
        tmp=src('Machine/'+f)
        body=re.findall(r'private def '+key+r'Code_\d+ : [^\n]+ := \[(.*?)^\]$',tmp,re.S|re.M)
        words=[int(x,16) for chunk in body for x in re.findall(r'0x([0-9a-f]{8})#32',chunk)]
        assert len(words)==dict(keygen=442,sign=2350,verify=1580)[key]
        layoutTxt=src('Machine/'+layout)
        pcs={n:int(re.search(r'abbrev '+lbl+r'_PC_'+n+r' : BitVec 64 := (0x\w+)#64',layoutTxt)[1],16) for n in routines}
        # Cross-check selected slices against the full images, not only label declarations.
        for n,pc in pcs.items():
            m=re.search(r'def CODE_'+n+r' : [^\n]+ := \[(.*?)^\]$',layoutTxt,re.S|re.M)
            if m:
                part=[int(x,16) for x in re.findall(r'0x([0-9a-f]{8})#32',m[1])]
                start=(pc-0x1000)//4
                assert words[start:start+len(part)]==part
        base=0x1000+4*len(words)
        hooks={'keygen':[0x1008,0x1684],
               'sign':[0x1008,0x1234,0x12c8,0x1930,0x2b58,0x2f50],
               'verify':[0x1000,0x1078,0x2760,0x2824]}
        rankPatch=[]
        if key!='keygen':
            v0,v=oldv[0],MAIN.v[0]; cum=pcs['build_cum_a']
            # The two descending pointers in the cumulative builder embed V too.
            A=0x10000; ptr=lambda k,s:A+8192*k+512+8*s
            for pc,old,new in [(0x1064 if key=='sign' else 0x10f8,v0,v),
                (cum+40,ptr(11,v0),ptr(11,v)),(cum+48,ptr(10,v0-41),ptr(10,v-41)),
                (cum+52,v0+1,v+1),(pcs['unrank_wots_mitm']+112,2*(v0+1),2*(v+1))]:
                wi=(pc-0x1000)//4; ow=words[wi]
                assert ow&0x707f==0x13 and ow>>20==old%4096
                nw=(ow&0xfffff)|((new%4096)<<20)
                rankPatch.append(dict(pc=hex(pc),word_index=wi,from_arg=hex(old),to_arg=hex(new),
                                      old_word=hex(ow),new_word=hex(nw)))
        led[key]=dict(words=len(words),live_PCs=pcs,vector_PCs={n:base+4*j for j,n in enumerate(vectors)},
                      rankPatch=rankPatch,displaced_words={hex(p):hex(words[(p-0x1000)//4]) for p in hooks[key]})
    addrs={n:int(x,16) for n,x in re.findall(r'abbrev ADDR_(\w+)\s*: BitVec 64 := (0x\w+)#64',src('Machine/LayoutKeygen'))}
    # BadL2InMem quantifies over physical 9+9 bits; (64,0) is also a reachable real key.
    bad=addrs['BAD_L2']; bm=lambda f3,f2:bad+8*((512*f3+f2)//64)
    badEnd=bm(511,511)+8; liveEnd=bm(N[3]-1,N[2]-1)+8
    assert (bm(64,0),badEnd,liveEnd)==(0x62000,0x69000,0x67800)
    assert badEnd<=0x70000<0x70100<=0x100000 and 80+2825<addrs['HBUF']
    assert 4*sum(row['words'] for row in led.values())+2*1040==19568
    return dict(images=led,addresses=addrs,memo2_physical=[bad,badEnd],memo2_reachable=[bad,liveEnd],
                memo2_example=[64,0,bm(64,0)],PAD_BUF=[0x70000,0x70100],
                top_slots={'fixed':[14,6],'patch':[15,7,3],'left':2},stage_verify_live=1+49000+1+22+130+495700+1)

def main():
    live=rows(oldv,[]); main=rows(MAIN.v,MAIN.searched); fb=rows(FALLBACK.v,FALLBACK.searched)
    s1=rows((419,419,470,419),(3,)); t1fb=rows((418,418,471,419),(0,3))
    # Read the actual wide byte image; check every old metadata word and header radix.
    ro=bytes(int(x,16) for x in re.findall(r'0x([0-9a-f]{2})#8',src('Machine/ImagesData')))
    assert len(ro)==1040
    def data(region): return b''.join(w.to_bytes(8,'little') for w in region)
    def image(row):
        return b''.join(data(e['HT_META']) for e in row['layers'])+ro[512:960]+data(row['smallRadList'][:10])
    assert image(live)==ro and live['SMALL_PROD_CERT']==bw('SMALL_PROD_CERT')
    for k in ('htV','htCarryT','htMaxCtr','htAuth0HiRadix'):
        assert tuple(e[k] for e in live['layers'])==band('Params',k)
    for i,e in enumerate(live['layers']):
        assert e['N_HTX']==lit('Params','N_HTX_2' if i==2 else 'N_HTX_0')
        assert e['SR_num']==bw('SR%d_NUM'%i)
        for name in ('zTr','zRr'): assert e[name]==[bw(name+str(i)+'_'+a) for a in ('N','IP','FA','SN','SD')]
    assert live['Ujt']==[int(i) for i in re.findall(r'=> (\d+)',src('BudgetsSign').split('def Ujt :')[1].split('theorem')[0])]
    assert main['smallRadList']==list(MAIN.rad) and main['holes']==list(MAIN.holes)
    assert fb['smallRadList']==list(FALLBACK.rad) and fb['holes']==list(FALLBACK.holes)
    assert all(prod(main['smallRadList'][:k])>=prod(live['smallRadList'][:k]) for k in range(182))
    assert all(e['htAuth0HiRadix']*2**104*e['htCarryT']<2**128 for e in main['layers'])
    assert main['S_BYTES']==2822 and main['VERIFY_COMPS']==2314 and main['verify_cross_slack']==3926
    assert [ceil(F(j['sign_moment'])*10**6) for j in (main,fb)]==[65189516609,64990973109]
    assert (1<<64)%161==121 and pow(TMSG,-1,161)==22 and (111<<96)*161*TMSG<2**128
    hist={}
    for i,k in [(0,5),(1,5),(3,6)]:
        hist[i]={}
        for lf in range(N[i]):
            changed=[j for j in range(k,H[i]) if ((lf>>j)^1)==((1<<(H[i]-j))-1)]
            assert len(changed)==1 and (lf^1)<N[i]
            hist[i][changed[0]]=hist[i].get(changed[0],0)+1
    C={}
    for v in (419,418):
        t=cumulative(43,22,v); assert t[-1]==rank(43,22,v)
        C[v]=dict(entries=t,length=len(t),sha256_u128le=sha256(b''.join(x.to_bytes(16,'little') for x in t)).hexdigest())
    weights=[ceil(F(POS,1<<b)) for b in bits]; assert weights==[24986,24986,196,1]
    @lru_cache(None)
    def cap(n,j): return (25202+992*j)*cap(n-1,j)+24986*cap(n-1,j+1) if n else 1
    ns=[prod(N[i:]) for i in range(4)]; thresholds=band('Params','htPrT')
    assert POS-sum((t-1)*(POS//n) for n,t in zip(ns,thresholds))==lit('Params','M_PR')
    assert cap(20,0)*2**402<=(POS-POS//8)**20 and Pmsg*F(7,8)>=F(7,2**20)
    assert 3*ns[0]*16<=15*thresholds[0]*2**bits[0] and 2*15**11<=16**11 and thresholds[0]//11>=164
    assert 6*ns[1]<=thresholds[1]*2**bits[1] and thresholds[1]>=164
    for i,k in ((2,164),(3,161)):
        t=thresholds[i]; assert ns[i]**t*2**k<=factorial(t)*2**(bits[i]*t)
    def study(k): return json.loads((OUT.parent/'studies'/(k+'-witnesses.json')).read_text())
    A,B1,S=map(study,('t1a','t1b','s1a'))
    assert KG==F(A['keygen_moment_upper'])==F(B1['keygen_moment'])
    assert gt==F(B1['top_factor'])==F(A['top_factor']) and gl==F(B1['low_factor'])==F(A['lower_factor'])
    for e in (main,t1fb):
        name=str(e['S_BYTES']); ar,br=A['rows'][name],B1['rows'][name]
        assert e['Ujt']==ar['U']==br['U'] and e['sign_moment']==F(ar['moment'])==F(br['sign_moment'])
        assert e['affine']==[[F(x) for x in p] for p in br['affine']] and e['SMALL_PROD_CERT']==ar['small_product']==br['wire']['product']
        assert e['verify_allowance']==br['machine_estimates']['verify'] and e['sign_allowance']==br['machine_estimates']['sign_cycle_envelope']
    assert s1['Ujt']==S['Ujt_0_through_20'] and F(S['search_factor_sign'])==gt
    assert s1['sign_ceil_millionths']==64574672222 and '64,574.672222' in (OUT.parent/'studies/s1b-report.md').read_text()
    assert main['pad_union_upper']*2**157<F(776553,10**6) and main['completeness_upper']*2**145<F(531440,10**6)
    assert ceil(KG*10**6)==61439350445
    out=dict(version='c5cfe450/z1',live=live,primary=main,fallback=fb,cumulative_A=C,
             hist_changed_auth_height=hist,rodata_sha256={k:sha256(image(e)).hexdigest() for k,e in [('live',live),('primary',main)]},
             R=R,M=M,K_HIT_144=HIT,HMSG_T_MSG=TMSG,mod_inverse=pow(TMSG,-1,161),
             two64_mod161=(1<<64)%161,top_T_times_mod=TMSG*161,htPrBits=bits,htPrT=thresholds,M_PR=lit('Params','M_PR'),
             Ncap_20_0=cap(20,0),cap_weights=weights,atom=a,p_top=pt,p_lower=pl,G_top=gt,G_lower=gl,
             dirty_exp_witness=exponent(4*(R-1)),dirty_price=price(4*(R-1)),z_sign_upper=Z,z_key_upper=ZK,
             search_fail_per_tree=[ft,fl],Pmsg=Pmsg,sign_prefix=price(pre)*Z,prefix_witness=exponent(pre),
             bgs_witness=exponent(fts),key_fixed_upper=KGfix,G_key=geo(pt,ZK**2),key_moment=KG,
             bgs_sign_by_stage=bg,machine=machine(),
             study_2823_comparison={k:t1fb[k] for k in ('Ujt','affine','sign_moment','VERIFY_COMPS')})
    (OUT/'constants.json').write_text(json.dumps(out,default=str,indent=2)+'\n')
    for e in (live,main,fb,s1,t1fb):
        print(e['S_BYTES'],e['Ujt'],e['affine'],e['sign_ceil_millionths'],e['verify_allowance'],e['sign_allowance'])
    print('Keygen',ceil(KG*10**6),'millionths; live metadata, ranks, both study witnesses and every level inequality pass.')
if __name__=='__main__': main()
