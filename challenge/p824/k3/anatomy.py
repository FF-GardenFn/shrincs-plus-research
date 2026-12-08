"""Run from the workspace: python3 -B work/anatomy.py [--exact] [--trace].
Exact source ledger; --trace independently meters complete reference executions.
Decimal text is for display only. No imported audit writes or builds anything.
"""
import argparse
import json
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from docs import reference as ref, row
J = json.loads((ROOT/'docs/constants.json').read_text()); R = J['primary']
M, K, D = row.M, row.HIT, prod(row.N)
A = F(J['Pmsg']); c = F(R['cMax']); S, V = R['S_BYTES'], R['VERIFY_COMPS']
INV = lambda n: F(1, 1 << n)
B, BK, LIMIT = 3744996, 395263, 65536

def dec(x, sig=11):
    x = F(x)
    with localcontext() as ctx:
        ctx.prec = sig
        return str(Decimal(x.numerator) / Decimal(x.denominator))

def blocks(s): return 4121*s//5024
def minsize(blockcount): return ceil(F(blockcount*5024,4121))

def priced_blocks(moment, budget, mult=1):
    """Largest n with z^n <= mult*LIMIT/moment; rational via powers of 2.
    Use rational directed powers for large exponents; see exact.py for proof.
    """
    from exact import max_extra
    return max_extra(F(mult*LIMIT,moment),budget)

def shares():
    mu = 7465746508118 * INV(160); lo=12800000000*INV(256)
    m2=96617731098696604785280187*INV(256)
    for i,(q,t) in enumerate([(65440,46),(1<<95,78)]):
        d = {'non-message site':c, 'clean pair':A*A*lo/(4*c), 'high mean':A*mu,
             'early linear':INV(t+95),'early quadratic':INV(t+95) if i==0 else INV(t+63),
             'full pair':(1<<t)*m2/q,'early tail':INV(367)/q, 'cascade exp':INV(367)/q,
             'bad survivors':3*INV(160)/q, 'capped/plain':INV(145)/q,
             'half cascade':INV(136)/q,'pad union':INV(157)/q}
        norm={key:x*(1<<127) for key,x in d.items()}
        with_e=(sum(d.values())+(F(R['pad_union_upper'])-INV(157))/q)*(1<<127)
        assert with_e==F(R['O5_normalized_upper'][i]) and sum(norm.values())<1
        yield norm

def trace():
    from hashlib import sha256
    class Meter:
        def __init__(self): self.trace=Counter()
        def __call__(self,b):
            header=int.from_bytes(b[:8], 'little'); t=header&255
            self.trace[t,(header>>8)&15 if t==0 else 0,(header>>12)&15 if t==0 else 0]+=len(b)//64
            return sha256(b).digest()
    m=Meter(); sk=msg=bytes(32);pk=ref.keygen(m,sk);kg=m.trace.total() if hasattr(m.trace,'total') else sum(m.trace.values()); m.trace.clear()
    o={}; sig=ref.sign(m,sk,msg,opening=o);sg=sum(m.trace.values());m.trace.clear()
    assert ref.verify(m,pk,msg,sig); vf=sum(m.trace.values()); print('SHA256 vector:',kg,sg,vf,sha256(sig).hexdigest()); print('verify bins (tag,kind,layer):',sorted(m.trace.items()))
    assert (kg,sg,vf)==(392659,3859301,2314) and sha256(sig).hexdigest()=='67a6d1beb7ea18712f974b60957f1e55eb3a86839123c5ece54ecba0c76e8f6b'

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--exact',action='store_true');p.add_argument('--trace',action='store_true');args=p.parse_args()
    show=lambda x:str(x) if args.exact else dec(x)
    rad=list(row.MAIN.rad);prodsmall=prod(rad); assert len(rad)==181 and rad==R['smallRadList'] and prodsmall==R['SMALL_PROD_CERT']
    print('wire: 47 forest + 87 WOTS; 4 forest + 38 HT; regions',R['regions'],'SMALL occupancy',show(F(prodsmall,2**1336)))
    ranks=row.MAIN.ranks; assert ranks==tuple(e['N_HTX'] for e in R['layers']); print('rank counts',ranks,'carries',row.MAIN.carry,'caps',row.MAIN.caps)
    forest=[(1,36,12,4),(1,27,10,4),(0,26,21,2)] # embed, on-path full chains, sibling suffixes incl terminal guard, joins
    f=[sum(t) for t in forest]; assert f==[53,42,49]; ht=[1+v+6+h-1+int(i==3) for i,(v,h) in enumerate(zip(row.MAIN.v,row.H))];assert ht==R['VERIFY_BY_LAYER']
    assert 1+f[0]+10*f[1]+f[2]+3+sum(ht)==V and sum(row.MAIN.v)==1725
    print('verify: 1 + 53 + 10*42 + 49 + 3 +',ht,'=',V,'; calls',V-4*5,'; size/cap',[(s,blocks(s)) for s in (2822,2806,2800,2799,2790)])
    print('cycles: audit/design',R['verify_allowance'],547491,'contract',S*200)
    leaf=[(l+1)//2+l*(w-1)+6 for l,w in zip(row.L,row.W)];pre=row.N[3]*leaf[3]+(512-row.N[3])*7+510
    bg=[256*(2+4*20+4*16+2*10+3),10*256*(16+16*4+8*8+4*8+2*7+15),16*(16+16*10+8*10+4*9+2*7+15),14]; assert bg==J['bgs_sign_by_stage']; print('leaf blocks',leaf,'top build',pre,'forest',bg)
    for i,e in enumerate(R['layers']):
        bc=e['htTreeCost'];assert bc==((row.N[i]-1)*leaf[i]+((1<<row.H[i])-row.N[i])*7+(1<<row.H[i])-2 if i<3 else (row.L[i]+1)//2+row.L[i]*(row.W[i]-1)-row.MAIN.v[i]);print('layer',i,'sibling/build',e['htSibCost'],bc,'hit',show(F(e['wotsHit'])),'mean fresh draws',show(1/F(e['wotsHit'])))
    assert F(J['key_fixed_upper'])*F(J['G_key'])==F(J['key_moment']);assert F(J['sign_prefix'])*F(J['G_top'])*R['Ujt'][0]==F(R['sign_moment']); assert all(F(x)>=0 for x in R['level_slack'])
    for name,m,b in [('key',F(J['key_moment']),BK),('sign',F(R['sign_moment']),B)]: print(name,'moment',show(m),'slack',show(LIMIT-m),'deterministic block credit',priced_blocks(m,b))
    print('sign U',R['Ujt'],'affines',R['affine'],'pad/completeness upper (scaled by 2^157,2^145)',show(F(R['pad_union_upper'])*2**157),show(F(R['completeness_upper'])*2**145))
    d1,d2=shares();print('security normalized by 2^-127: small Q / large Q')
    for k in d1:
        print(k,show(d1[k]),show(d2[k]))
        if args.exact: print('   unused if this term alone:',1-d1[k],1-d2[k])
    print('security margins',*(show(1-sum(d.values())) for d in (d1,d2)))
    if args.exact:
        atom=F(J['atom']);mc=1/F(136<<121)+INV(185);m1=1/F(146<<121)+INV(185);ms=INV(128);mw=K*INV(144)
        sites={'spine':atom+32768*atom**2,'selected full root':atom+256*atom**2,'ordinary pair':atom+atom**2,'ordinary chain':2*mc,'seed/first':ms+m1,'first/next':mc+m1,'tag4 selected':mw+256*atom**2,'tag4 ordinary':mw+atom**2,'PK or seed PRF':ms}
        # A first-step output is the WIDER radix, so m1 < mc.
        for key,rate in sites.items():
            assert rate<c;print('site',key,'charge',rate,'slack to c',c-rate)
    if args.trace: trace()
if __name__=='__main__': main()
