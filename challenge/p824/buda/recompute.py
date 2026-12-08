"""Independent exact arithmetic for the primary 2822 row. Python standard library only.

No writes; constants.json is an oracle for comparisons only. --dump prints the
independently computed data. --check-lean also checks the delivered Nat literals,
the input rounding used by Lean and the integer form of every level inequality.
"""
import ast
import json
import re
import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "leader-2825/submission/ShrincsGolfCandidate/M167_2832"
B, BK, LAMBDA = 3744996, 395263, 16
SCALE = 10**144
N, H = [992, 992, 512, 416], [10, 10, 9, 9]
L, W, V = [22, 22, 21, 22], [43, 43, 53, 43], [418, 418, 471, 418]
BITS, PR = [23, 23, 30, 92], [80000, 200, 18, 2]


def fixed_power(x, n, upper):
    """Interval power on the serialized 144-place grid, consuming set bits low first."""
    rnd = ceil if upper else int
    ans, bit = 1, Q(rnd(x*SCALE), SCALE)
    while n:
        if n & 1:
            ans = Q(rnd(ans*bit*SCALE), SCALE)
        n >>= 1
        if n:
            bit = Q(rnd(bit*bit*SCALE), SCALE)
    return ans


def kernel_power(x, n, upper):
    """Independent, high-bit-first check used by Lean; 168 places, floor or floor+1."""
    unit = 10**168
    a = ceil(x*unit) if upper else int(x*unit)
    acc = unit
    for digit in bin(n)[2:]:
        acc = acc*acc*(a if digit == '1' else unit)//(unit*unit) + int(upper)
    return Q(acc, unit)


def first(lo, hi, predicate):
    """First passing integer, given a failing lo and passing hi."""
    assert not predicate(lo) and predicate(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def base(budget, den):
    # Once the lower bound passes, exclude its predecessor with an upper bound.
    n = first(den, den + den//10000,
              lambda i: kernel_power(Q(i, den), budget, False) >= 2**LAMBDA)
    assert kernel_power(Q(n-1, den), budget, True) < 2**LAMBDA
    return Q(n, den)


@cache
def grid(n, d=10**9):
    ip, fa = divmod(ceil(Q(LAMBDA*n*1024, B)), 1024)
    target = (d**1024) << fa
    sn = first(d-1, 2*d, lambda s: s**1024 >= target)
    return [n, ip, fa, sn, d]


def price(n):
    _, ip, _, sn, sd = grid(n)
    return Q(sn << ip, sd)


def rank(w, length, total):
    # A(x) = (1-x^w)/(1-x) - x^(w-2). Coefficients by inclusion/exclusion,
    # independent of both the Lean half-rank DP and audit.py's transfer DP.
    def ordinary(k, s):
        if s < 0:
            return 0
        if not k:
            return int(s == 0)
        return sum((-1)**i * comb(k, i) * comb(s-i*w+k-1, k-1)
                   for i in range(min(k, s//w)+1))

    def no_special(k, s):
        return sum((-1)**i * comb(k, i) * ordinary(k-i, s-i*(w-2))
                   for i in range(k+1))
    return no_special(length, total) + length*no_special(length-1, total-(w-2))


def geom(p, v):
    assert 0 < p < 1 and 0 < (1-p)*v < 1
    return p*v/(1-(1-p)*v)


def up(x, scale):
    return Q(ceil(x*scale), scale)


def compute():
    low, r, hit, tmsg = 2**120, 2**15, 123361, 128500
    m = 136*low
    z, zk = base(B, 10**10), base(BK, 10**18)
    atom = Q(1, m) + Q(1, 2**184)
    def pad(c, mod):
        return (1-(c-1)*(r+1)*atom)*Q(low//mod, low)
    pt, pl = pad(2, 161), pad(4, 256)
    gt, gl, gk = geom(pt,z**2), geom(pl,z**4), geom(pt,zk**2)
    ft, fl = (fixed_power(1-p, r-1, True) for p in (pt, pl))
    for p, f in ((pt,ft), (pl,fl)):
        assert kernel_power(1-p, r-1, True) <= f
    leaves = [(l+1)//2 + l*(w-1) + 6 for l,w in zip(L,W)]
    sib = leaves[:3]+[0]
    sib_grid = grid(max(sib), 5000)
    _, ip, _, sn, sd = sib_grid
    sib_price = Q(sn << ip, sd)
    layers = []
    for i in range(4):
        q = rank(W[i], L[i], V[i])
        h = Q(hit*q, 2**144)
        t = m//q
        cap = ceil(2*BITS[i]*Q(6931471808,10**10)/(2*h+h*h))
        tree = ((N[i]-1)*leaves[i] + (2**H[i]-N[i])*7 + 2**H[i]-2 if i < 3
                else leaves[i]-6-V[i])
        assert fixed_power(1-h, cap, True) < Q(1, 2**BITS[i])
        layers.append(dict(htV=V[i], N_HTX=q, N_ACC=hit*q, htCarryT=t,
                           htAuth0RemLim=ceil(Q(m,t)), htAuth0HiRadix=ceil(Q(m,t*2**104)),
                           htMaxCtr=cap, wotsHit=h, SR_num=ceil(geom(h,z)*10**7),
                           htSibCost=sib[i], htTreeCost=tree, zTr=grid(tree+sib[i]),
                           zRr=grid(cap)))
    pre = N[3]*leaves[3] + (2**H[3]-N[3])*7 + 2**H[3]-2
    stages = [256*(2+4*20+4*16+2*10+3),
              10*256*(16+16*4+8*8+4*8+2*7+15),
              16*(16+16*10+8*10+4*9+2*7+15),14]
    fts = sum(stages)
    q1, q2 = 2**54//(12493*402*171), 2**64//(212**5)
    pmsg = Q(prod(N)*2**50*402*212**10*171*(q1*q2//tmsg)*q2, 2**256)
    dirty = 4*(r-1)
    aff, exact = [], []
    for first_fresh in [0,2]:
        a, b = 1, 0
        for l in reversed(range(4)):
            e = layers[l]
            cap_z = price(e['htMaxCtr'])
            fresh = l >= first_fresh
            gain = (Q(e['SR_num'],10**7) if fresh else cap_z) * price(e['zTr'][0])
            if l < 2:
                gain *= price(dirty) if (first_fresh,l) == (2,0) else gl
            miss = (sib_price if l < 3 else 1)*cap_z*(Q(1,2**BITS[l]) if fresh else 1)
            a, b = gain*a, gain*b+miss
        exact.append([a,b])
        aff.append([ceil(a),ceil(b)] if first_fresh else [up(a,10**6),up(b,4*10**9)])
    (a,b),(c,d) = aff
    u, slack = [1], []
    for j in reversed(range(20)):
        def retry(this, nxt):
            return z*((1-pmsg)*this+pmsg*(Q(j,N[3])*this+price(fts)*(a+b*nxt)
                       + Q(j,prod(N[1:]))*price(fts)*(c+d*nxt)))
        constant = retry(0,u[0])
        slope = retry(1,u[0])-constant
        assert 0 < 1-slope
        here = ceil(constant/(1-slope))
        assert retry(here-1,u[0]) > here-1
        slack.insert(0, here-retry(here,u[0]))
        u.insert(0, here)
    assert min(slack) >= 0
    sign = price(pre)*z*gt*u[0]
    fixed = up(fixed_power(zk, pre+1, True), 10**9)
    assert kernel_power(zk, pre+1, True) <= fixed
    key = fixed*gk
    trees = [prod(N[i+1:]) for i in [0,1,3]]
    eps = ft + sum(trees[:2])*fl
    comp = eps + Q(4,2**299) + Q(1,2**150) + Q(1,2**146)
    assert ft < Q(1,2**294) and eps*2**157 < Q(776553,10**6)
    assert comp*2**145 < Q(531440,10**6) and max(sign,key) < 2**16
    top_hi = ceil(Q(m,tmsg*161*2**96))
    head = [e['htMaxCtr'] for e in layers]+[top_hi]+[e['htAuth0HiRadix'] for e in layers]+[64]
    rad = head+[146]*5+[136]*166
    vlayer = [1+V[i]+6+H[i]-int(i<3) for i in range(4)]
    verify = 1+525+sum(vlayer)
    sz = (2565-2)+(65-1)+28+167
    assert prod(rad) < 2**(8*167) and verify*5024 <= 4121*sz
    weights = [ceil(Q(prod(N),2**b)) for b in BITS]
    mpr = prod(N)-sum((t-1)*prod(N[:i]) for i,t in enumerate(PR))
    # Triangular DP; no exponential-size retry tree.
    caps = [1]*21
    for _ in range(20):
        caps = [(sum(weights)-weights[1]+19+992*j)*caps[j]+weights[1]*caps[j+1]
                for j in range(len(caps)-1)]
    assert caps[0]*2**402 <= (prod(N)-prod(N)//8)**20 and pmsg*Q(7,8) >= Q(7,2**20)
    assert 3*prod(N)*16 <= 15*PR[0]*2**BITS[0] and 15**11*2 <= 16**11 and PR[0]//11 >= 164
    assert 3*prod(N[1:])*2 <= PR[1]*2**BITS[1] and PR[1] >= 164
    for i,k in [(2,164),(3,161)]:
        assert prod(N[i:])**PR[i]*2**k <= factorial(PR[i])*2**(BITS[i]*PR[i])
    legacy = sum(Q(1,2**b) for b in BITS)
    assert legacy**20*2**175 <= 1
    cmax = Q(m+1,m*m)
    for t in (Q(1,m), Q(137,73*2**128), Q(1,2**128), cmax, Q(hit,2**144)+Q(1,2**256)):
        assert t <= cmax
    t = Q(16*693147181, B*10**9)
    assert 1+t+t*t <= z
    shared = dict(M=m,R=r,htPrBits=BITS,htPrT=PR,M_PR=mpr,cap_weights=weights,Ncap_20_0=caps[0],
                  HMSG_T_MSG=tmsg,K_HIT_144=hit,z_sign_upper=z,z_key_upper=zk,atom=atom,p_top=pt,
                  p_lower=pl,G_top=gt,G_lower=gl,G_key=gk,key_fixed_upper=fixed,key_moment=key,
                  search_fail_per_tree=[ft,fl],dirty_exp_witness=grid(dirty),dirty_price=price(dirty),
                  sign_prefix=price(pre)*z,prefix_witness=grid(pre),bgs_witness=grid(fts),Pmsg=pmsg,
                  bgs_sign_by_stage=stages)
    row = dict(S_BYTES=sz,VERIFY_COMPS=verify,VERIFY_BY_LAYER=vlayer,VERIFY_BGS=[49,420,53,3],
               verify_cross_slack=4121*sz-5024*verify,KEYGEN_COMPS_base=pre+1,
               KEYGEN_CALLS_base=pre+1-512*5,smallHead=head,smallRadList=rad,AUTH_TOP_HI_RADIX=top_hi,
               SMALL_PROD_CERT=prod(rad),SMALL_unused=1-Q(prod(rad),2**1336),layers=layers,
               affine_exact=exact,affine=aff,Ujt=u,level_slack=slack,A0_UB_1E12=ceil(exact[0][0]*10**12),
               B0_UB_1E12=ceil(exact[0][1]*10**12),sign_moment=sign,sign_ceil_millionths=ceil(sign*10**6),
               reachable_trees=trees,pad_union_upper=eps,completeness_upper=comp)
    extra = dict(SF_FTS_NUM=ceil(geom(pmsg,z)*10**7),legacy_cap=legacy,sib_grid=sib_grid,
                 top_factor_n=ceil(gt*10**12),lower_factor_n=ceil(gl*10**12),key_millionths=ceil(key*10**6))
    return shared,row,extra


def compare(got, ref, loc):
    if isinstance(got,dict):
        for k,v in got.items(): compare(v,ref[k],f'{loc}.{k}')
    elif isinstance(got,list):
        assert len(got)==len(ref), loc
        for i,v in enumerate(got): compare(v,ref[i],f'{loc}[{i}]')
    elif got != Q(ref):
        raise ValueError(f'{loc}: computed {got}, expected {ref}')


def nat_expr(rhs, values):
    """Evaluate only the arithmetic subset appearing in the Nat certificates."""
    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.Name):
            return values[node.id]
        if isinstance(node, ast.BinOp):
            a,b = read(node.left),read(node.right)
            if isinstance(node.op, ast.Add): return a+b
            if isinstance(node.op, ast.Sub): return max(0,a-b)
            if isinstance(node.op, ast.Mult): return a*b
            if isinstance(node.op, ast.FloorDiv): return a//b if b else 0
            if isinstance(node.op, ast.Pow): return a**b
        raise ValueError(ast.dump(node))
    expr = ' '.join(rhs.split()).replace('^','**').replace('/','//')
    return read(ast.parse(expr,mode='eval').body)


def lean_nats(source):
    """Read the closed Nat abbreviations in declaration order."""
    values = {}
    for name,rhs in re.findall(r'^abbrev (\w+) : Nat := ([^\n]+)$', source, re.M):
        values[name] = nat_expr(rhs,values)
    return values


def check_lean(s, r, e):
    source = (SRC/'BudgetWitnesses.lean').read_text()
    got = lean_nats(source)
    unit, common = 10**168,4*10**9
    expected = dict(S_BYTES_CERT=r['S_BYTES'], VERIFY_COMPS_CERT=r['VERIFY_COMPS'],
                    KEYGEN_COMPS_CERT=r['KEYGEN_COMPS_base'], BUDGET_KEYGEN_CERT=BK, BUDGET_SIGN_CERT=B,
                    ZR_NUM=int(s['z_sign_upper']*10**10), ZR_DEN=10**10,
                    ZK_NUM=int(s['z_key_upper']*10**18), ZK_DEN=10**18, fpUnit=unit,
                    ZK_FP=int(s['z_key_upper']*unit), ZR_FP=int(s['z_sign_upper']*unit),
                    HMSG_PASS_174_CERT=int(s['Pmsg']*2**174), HMSG_DEN_174_CERT=2**174,
                    SF_FTS_NUM=e['SF_FTS_NUM'], SF_FTS_DEN=10**7, AFFINE_DEN=common,
                    GEO_DEN=10**12, TOP_G_UP=e['top_factor_n'], LOWER_G_UP=e['lower_factor_n'],
                    SMALL_PROD_CERT=r['SMALL_PROD_CERT'], SIGN_MILLIONTHS=r['sign_ceil_millionths'],
                    KEY_MILLIONTHS=e['key_millionths'], TREES_L0=r['reachable_trees'][0],
                    TREES_L1=r['reachable_trees'][1], NCAP_20_0=s['Ncap_20_0'])
    def fraction(prefix,x):
        expected[prefix+'_NUM'],expected[prefix+'_DEN'] = Q(x).as_integer_ratio()
    for name,key in [('ATOM','atom'),('TOP_HIT','p_top'),('LOWER_HIT','p_lower'),('TOP_G','G_top'),
                     ('LOWER_G','G_lower'),('KEY_G','G_key'),('KEY_FIXED','key_fixed_upper'),
                     ('KEY_TOTAL','key_moment'),('SIGN_PREFIX','sign_prefix')]:
        fraction(name,s[key])
    for i,(name,p) in enumerate([('TOP',s['p_top']),('LOWER',s['p_lower'])]):
        fraction(name+'_FAIL', s['search_fail_per_tree'][i])
        expected[name+'_MISS_FP'] = ceil((1-p)*unit)
    for name,key in [('PAD_UNION','pad_union_upper'),('COMPLETE','completeness_upper'),
                     ('SIGN_TOTAL','sign_moment')]:
        fraction(name,r[key])
    grids = {'zL3Pre':s['prefix_witness'],'zFr':s['bgs_witness'],
             'zDirty':s['dirty_exp_witness'],'zSib':e['sib_grid']}
    for i,layer in enumerate(r['layers']):
        for prefix in ['zTr','zRr']:
            grids[prefix+str(i)] = layer[prefix]
        fraction(f'WOTS{i}',layer['wotsHit'])
        expected[f'SR{i}_NUM'],expected[f'SR{i}_DEN'] = layer['SR_num'],10**7
    for name,vals in grids.items():
        expected.update({name+'_'+k:v for k,v in zip(['N','IP','FA','SN','SD'],vals)})
    for i,h in enumerate([0,2]):
        for j,name in enumerate(['A','B']):
            fraction(name+str(h)+'_EXACT',r['affine_exact'][i][j])
            fraction(name+str(h),r['affine'][i][j])
            if h==0:
                expected[name+'0_UB_1E12'] = r[name+'0_UB_1E12']
                expected[name+'0_SCALED'] = int(r['affine'][0][j]*common)
    assert got.keys()==expected.keys(), got.keys() ^ expected.keys()
    compare(got,expected,'BudgetWitnesses')

    udef = source.split('def Ujt : Nat → Nat\n',1)[1].split('\n\n',1)[0]
    rows = re.findall(r'\| (\d+|_) => (\d+)',udef)
    assert [k for k,_ in rows] == [str(j) for j in range(20)]+['_']
    us = [int(v) for _,v in rows]
    assert us==r['Ujt']
    # Evaluate the actual Lean polynomials, not another transcription of them.
    # Compare every *rational slack* to the independently solved affine recurrence.
    den = nat_expr(source.split('def retryDen : Nat :=',1)[1].split('\n\n',1)[0],got)
    numdef = source.split('def retryNum (j u v : Nat) : Nat :=\n',1)[1].split('\n\n',1)[0]
    lets = re.findall(r'^  let (\w+) := ([^\n]+)$',numdef,re.M)
    poly = '\n'.join(line for line in numdef.splitlines() if not line.lstrip().startswith('let '))
    assert den > 0 and len(lets)==2
    for j,(u,v) in enumerate(zip(us,us[1:])):
        env = dict(got,j=j,u=u,v=v)
        for k,rhs in lets: env[k] = nat_expr(rhs,env)
        num = nat_expr(poly,env)
        assert Q(den*u-num,den)==r['level_slack'][j] and num<=den*u
    print(f'Matched {len(got)} Lean Nat constants, all 21 potentials and all 20 integer row checks.')


def main():
    shared,row,extra = compute()
    ref = json.loads((ROOT/'docs/constants.json').read_text())
    compare(shared,ref,'shared')
    compare(row,ref['primary'],'primary')
    assert (extra['top_factor_n'],extra['lower_factor_n'],extra['key_millionths']) == (
        1000954476722,1003041674880,61439350445)
    # Compare the two draft inputs, not the still-wide codec's S_BYTES.
    params = (SRC/'Params.lean').read_text()
    for i in (0,2):
        m = re.search(rf'^abbrev N_HTX_{i} : Nat := (\d+)$',params,re.M)
        assert int(m[1]) == row['layers'][i]['N_HTX']
    for k in ['htV','htMaxCtr','htCarryT','htAuth0HiRadix','htPrBits']:
        fields = dict(re.findall(r'\| (\d+|_) => (\d+)',params.split(f'def {k} : Nat → Nat\n')[1].split('\n\n')[0]))
        assert [int(fields.get(str(i),fields.get('_'))) for i in range(4)] == (
            BITS if k=='htPrBits' else [e[k] for e in row['layers']])
    print('Matched all shared and primary BUD-A fields, including 20 exact retry slacks.')
    print(f"Sign {row['sign_ceil_millionths']}/10^6; keygen {extra['key_millionths']}/10^6; both < 65536.")
    if '--check-lean' in sys.argv: check_lean(shared,row,extra)
    if '--dump' in sys.argv: print(json.dumps([shared,row,extra],default=str,indent=2))


if __name__ == '__main__':
    main()
