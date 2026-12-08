"""CUT arithmetic; no study data enter the calculation. Python 3, standard library."""
import argparse
import json
import re
import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, prod
from pathlib import Path

WORK = Path(__file__).resolve().parent
ROOT = WORK.parent
TREE = ROOT / 'leader-2825/submission/ShrincsGolfCandidate/M167_2832'
W, L, H, LEAVES = (43, 43, 53, 43), (22, 22, 21, 22), (10, 10, 9, 9), (992, 992, 512, 416)
OLD = (419, 419, 471, 419)
CUT = (418, 418, 471, 418)
BITS, PR_T = (23, 23, 30, 92), (80000, 200, 18, 2)
M = 136 << 120
# Bound the K/2^144 contribution at the Merkle atom 1/M.
K = (1 << 144) // M
Z = Q(10000029614, 10**10)
BUDGET = 3744996


@lru_cache(None)
def bounded(n, w, s):
    """Coefficient of (1+x+...+x^(w-1))^n by inclusion/exclusion."""
    if n == 0:
        return int(s == 0)
    return sum((-1)**j * comb(n, j) * comb(s-w*j+n-1, n-1)
               for j in range(min(n, s//w)+1))


@lru_cache(None)
def avoid(n, w, s):
    """Exclude each possible occurrence of the exceptional digit w-2."""
    b = w-2
    return sum((-1)**j * comb(n, j) * bounded(n-j, w, s-b*j)
               for j in range(min(n, s//b)+1))


@lru_cache(None)
def split_table(w, left, right, v):
    prefix = [0]
    for s in range(v+1):
        t = v-s
        l0, r0 = avoid(left,w,s), avoid(right,w,t)
        l1 = left*avoid(left-1,w,s-(w-2))
        r1 = right*avoid(right-1,w,t-(w-2))
        # Exact left class 0, then 1; at most one exceptional digit in total.
        prefix.append(prefix[-1] + l0*(r0+r1))
        prefix.append(prefix[-1] + l1*r0)
    n = left+right
    assert prefix[-1] == avoid(n,w,v) + n*avoid(n-1,w,v-(w-2))
    assert all(0 <= a <= b < 1 << 128 for a,b in zip(prefix, prefix[1:]))
    return tuple(prefix)


def table_bytes(v):
    return b''.join(x.to_bytes(16, 'little') for x in split_table(43,11,11,v))


@lru_cache(None)
def power_witness(cost):
    """Smallest numerator on the 10^-9 grid for the 1/1024-bit exponent bound."""
    exp = ceil(Q(16 * 1024 * cost, BUDGET))
    ip, fa = divmod(exp, 1024)
    sd = 10**9
    target = (sd**1024) << fa
    lo, hi = sd-1, 2*sd
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**1024 < target:
            lo = m
        else:
            hi = m
    assert (hi-1)**1024 < target <= hi**1024
    return [ip,fa,hi,sd]


def price(witness):
    ip, _, sn, sd = witness
    return Q(sn << ip, sd)


def geom(p, z):
    assert (1-p)*z < 1
    return p*z/(1-(1-p)*z)


@lru_cache(None)
def metadata(i, v):
    w, n = W[i], L[i]
    ranks = split_table(w,n//2,n-n//2,v)[-1]
    t = M//ranks
    rem = ceil(Q(M,t))
    acc = K*ranks
    gate = t*acc
    bar = (1 << 175)//ranks
    assert gate < 2**144-1 and t*ranks <= M < (t+1)*ranks
    assert 2**111 + 2**33*((ranks >> 64)+1) < ranks and bar < 2**64 and 2*ranks < 2**128
    p = Q(acc,2**144)
    # Exact ceiling of the live sufficient log-tail inequality (not a float log).
    threshold = 2*BITS[i]*Q(6931471808,10**10)
    R = ceil(threshold / (p*(2+p)))
    assert (R-1)*p*(2+p) < threshold <= R*p*(2+p)
    sr = ceil(10**7 * geom(p,Z))
    pairs = (n+1)//2
    full = pairs+n*(w-1)+6
    tree = (pairs+n*(w-1)-v if i == 3 else
            LEAVES[i]*full + (2**H[i]-LEAVES[i])*7 + (2**H[i]-2))
    return dict(layer=i, L=n, w=w, V=v, N=ranks, N_low64=ranks % 2**64, N_high64=ranks >> 64,
                p_hit=str(p), N_ACC=acc, K_times_T=K*t, raw144_gate=gate, htCarryT=t, htMaxCtr=R,
                htAuth0RemLim=rem, htAuth0HiRadix=ceil(Q(rem,2**104)), barrett=hex(bar),
                SR_num=sr, SR_den=10**7, zRr_IP_FA_SN_SD=power_witness(R),
                zTr_blocks=tree, zTr_IP_FA_SN_SD=power_witness(tree))


def search_factor(modulus, joins):
    # Only used when comparing the paper's combined rows.
    atom = Q(1,M) + Q(1,2**184)
    hit = (1-(joins-1)*32769*atom)*Q(2**120//modulus,2**120)
    return geom(hit,Z**joins)


@lru_cache(None)
def upper_power(q, n):
    """Outward-rounded binary powering; independently bound the repeated-search cost."""
    scale = 10**100
    mul = lambda a,b: (a*b+scale-1)//scale
    power, result = ceil(q*scale), scale
    while n:
        if n&1:
            result = mul(result,power)
        n //= 2
        if n:
            power = mul(power,power)
    return Q(result,scale)


def retry(data, searched=(), tighter=False):
    """Existing BudgetsSign grids and 20 retry rows. Default is the isolated CUT."""
    affine = []
    for cutoff in (0,2):
        a, b = Q(1), Q(0)
        for d in reversed(data):
            i = d['layer']
            r = price(d['zRr_IP_FA_SN_SD'])
            tr = price(d['zTr_IP_FA_SN_SD'])
            if i in searched:
                # Previously built layer 0 can reappear only on the repeated-prefix branch.
                if cutoff==2 and i==0:
                    tr *= upper_power(Z,4*32767) if tighter else price(power_witness(4*32767))
                else:
                    tr *= search_factor(256,4)
            fresh = i >= cutoff
            success = (Q(d['SR_num'], d['SR_den']) if fresh else r)*tr
            failure = r*(Q(5017,5000) if i < 3 else 1) / (2**BITS[i] if fresh else 1)
            a, b = success*a, success*b+failure
        affine.append((a,b))
    (a,b),(c,d) = affine
    grid = [ceil(a*10**6),ceil(b*4*10**9),ceil(c),ceil(d)]
    a,b,c,d = Q(grid[0],10**6),Q(grid[1],4*10**9),grid[2],grid[3]
    # H_msg accepted mass from its independent packed fields.
    q1 = 2**54 // (31*31*13*402*171)
    q2 = 2**64 // 212**5
    passmass = Q(prod(LEAVES)*2**50*402*212**10*171*(q1*q2//128500)*q2,2**256)
    u = [1]
    for j in reversed(range(20)):
        x = u[0]
        rhs = Z*passmass*price(power_witness(573214))*(a+b*x + Q(j,416*512*992)*(c+d*x))
        u.insert(0,ceil(rhs / (1-Z*(1-passmass+passmass*Q(j,416)))))
    moment = price(power_witness(392638))*Z*u[0]
    if searched:
        moment *= search_factor(161,2)
    a12,b12 = [ceil(x*10**12) for x in affine[0]]
    bgs_geom = price(power_witness(573214))*Q(16143062,10**7)
    legacy = price(power_witness(392638))*bgs_geom*a12/(10**12-bgs_geom*b12)
    return dict(affine_grid=grid,U=u,sign_moment=str(moment),
                hb4_0_scaled_1e12=[a12,b12], legacy_mgf_certificate=str(legacy),
                hb4_0_exact=[str(x) for x in affine[0]])


def facts(sums):
    data = [metadata(i,v) for i,v in enumerate(sums)]
    caps = [d['htMaxCtr'] for d in data]
    hi = [d['htAuth0HiRadix'] for d in data]
    head = [*caps,70,*hi,64]
    stages = [v+1+6+H[i]-(i<3) for i,v in enumerate(sums)]
    assert sum(stages)+1+525 == 64+525+sum(sums)
    grind_steps, grind_cycles = [2+r*52 for r in caps], [2+r*198 for r in caps]
    return dict(meta=data, ht_stage_blocks=stages, verify_hash_blocks=sum(stages)+1+525,
                signing_chain_prefix=[l*(w-1)-v for l,w,v in zip(L,W,sums)],
                chain_steps=[190+59*l+19*v for l,v in zip(L,sums)],
                chain_cycles=[972+59*l+151*v for l,v in zip(L,sums)],
                chain_blocks=[v+6 for v in sums], chain_calls=[v+1 for v in sums],
                signer_grind_steps=grind_steps, signer_grind_cycles=grind_cycles,
                signer_layer_step_lhs=[26500+s+50022+b for s,b in zip(grind_steps,(22000000,22000000,14000000,20000))],
                signer_layer_cycle_lhs=[186000+c+50022+b for c,b in zip(grind_cycles,(150000000,150000000,94000000,150000))],
                head=head, head_product=prod(head), small_product=prod(head)*146**5*136**166,
                **retry(data))


def compare():
    """Compare only *after* generation; discrepancies identify the exact JSON field."""
    witness = json.loads((ROOT/'studies/t1b-witnesses.json').read_text())
    study_a = json.loads((ROOT/'studies/t1a-witnesses.json').read_text())
    errors = []
    def check(key, got, want):
        if got != want:
            errors.append(f'{key}: computed {got}, witness {want}')
    check('K_HIT_144', K, witness['K_HIT_144'])
    live = facts(OLD)
    check('live_U',live['U'],witness['live_U'])
    check('live_moment',live['sign_moment'],witness['live_moment'])
    for size,sums in [(2823,(418,418,471,419)),(2822,CUT)]:
        row = witness['rows'][str(size)]
        a_row = study_a['rows'][str(size)]
        f = facts(sums)
        for i, meta in enumerate(f['meta']):
            check(f'{size}.meta[{i}] keys',set(meta),set(row['meta'][i]))
            for k,x in meta.items():
                check(f'{size}.meta[{i}].{k}',x,row['meta'][i][k])
            fields = dict(V='V',N='N',p='p_hit',T='htCarryT',cap='htMaxCtr',H='htAuth0HiRadix',
                          KxT='K_times_T',N_ACC='N_ACC',N_lo='N_low64',N_hi='N_high64',
                          barrett='barrett',rem_lim='htAuth0RemLim',limit='raw144_gate')
            translated = {key:meta[value] for key,value in fields.items()}
            translated.update(Sr=str(Q(meta['SR_num'],meta['SR_den'])),zR=str(price(meta['zRr_IP_FA_SN_SD'])),
                              zT=str(price(meta['zTr_IP_FA_SN_SD'])))
            check(f't1a.{size}.constants[{i}]',translated,a_row['constants'][i])
            for j,kind,cost in [(i,'zRr','htMaxCtr'),(4+i,'zTr','zTr_blocks')]:
                pw = dict(zip(('N','IP','FA','SN','SD'),[meta[cost],*meta[kind+'_IP_FA_SN_SD']]))
                check(f't1a.{size}.updated_power_witnesses[{j}]',pw,a_row['updated_power_witnesses'][j])
        check(f'{size}.cuts',[v-s for v,s in zip(OLD,sums)],row['cuts'])
        check(f'{size}.verify_hash_blocks',f['verify_hash_blocks'],row['verify_hash_blocks'])
        check(f'{size}.cross_slack',4121*size-5024*f['verify_hash_blocks'],row['cross_slack'])
        # Wire lane changes only the top radix in SMALL, independently of CUT.
        head = f['head'][:]
        head[4] = ceil(Q(M,128500*161*2**96))
        small = prod(head)*146**5*136**166
        for k,x in [('small_head',head),('product',small),('capacity_unused',str(1-Q(small,2**1336)))]:
            check(f'{size}.wire.{k}',x,row['wire'][k])
        total=prod(LEAVES)
        tails=dict(bits=list(BITS),wots_fail_count_threshold=list(PR_T),
                   cap_weights=[ceil(Q(total,2**b)) for b in BITS],
                   M_PR=total-sum(prod(LEAVES[:i])*(k-1) for i,k in enumerate(PR_T)))
        check(f'{size}.tail_witnesses',tails,row['tail_witnesses'])
        # Verify cut-dependent totals in the studies without mixing the searches into CUT.
        searched = (0,) if size==2823 else (0,1)
        combined = retry(f['meta'],searched)
        a,b,c,d = combined['affine_grid']
        check(f'{size}.affine',[[str(Q(a,10**6)),str(Q(b,4*10**9))],[c,d]],row['affine'])
        tight = retry(f['meta'],searched,tighter=True)
        a,b,c,d = tight['affine_grid']
        check(f't1a.{size}.env',[str(Q(a,10**6)),str(Q(b,4*10**9)),c,d],a_row['env'])
        check(f't1a.{size}.U',tight['U'],a_row['U'])
        check(f't1a.{size}.moment',tight['sign_moment'],a_row['moment'])
        for key in ('U','sign_moment'):
            check(f'{size}.{key}',combined[key],row[key])
        check(f'{size}.sign_room',str(65536-Q(combined['sign_moment'])),row['sign_room'])
        total_cuts = sum(v-s for v,s in zip(OLD,sums))
        sweep = {}
        for cuts in product(range(total_cuts+1), repeat=4):
            if sum(cuts)==total_cuts:
                md = [metadata(i,v-cut) for i,(v,cut) in enumerate(zip(OLD,cuts))]
                sweep[str(cuts)] = retry(md,searched)['sign_moment']
        check(f'{size}.cut_sweep',sweep,row['cut_sweep'])
        # t1b's cycle envelope charges each added counter 198 cycles in each of 20 builds.
        delta = sum(n['htMaxCtr']-o['htMaxCtr'] for n,o in zip(f['meta'],live['meta']))
        machine = row['machine_estimates']
        base = (1+1+512*(3120+(462+22*130)*42+17*130)+510*(62+130)
                +120+130+130160+2**26*250+20*1680000000+55005+1)
        cycles = base+20*198*delta+32768*1000*(20*len(searched)+1)+4000000
        check(f'{size}.sign_cycles_live',base,machine['sign_cycles_live'])
        check(f'{size}.sign_cycle_envelope',cycles,machine['sign_cycle_envelope'])
        check(f'{size}.sign_cycle_room',2**36-cycles,machine['sign_cycle_room'])
    check('t1a.A418_lookup_entries',len(split_table(43,11,11,418)),study_a['A418_lookup_entries'])
    return errors


def check_contract():
    """Check the manually edited Lean numerals against the independently computed values."""
    params = (TREE/'Params.lean').read_text()
    def literal(name, source=params):
        return int(re.search(r'^abbrev '+name+r'\s*: Nat := (0x[0-9a-f]+|\d+)',source,re.M)[1],0)
    def profile(name):
        body = re.search(r'^def '+name+r' : Nat → Nat\n((?:  \| [^\n]+\n)+)',params,re.M)[1]
        cases = dict(re.findall(r'\| (\d+|_) => (\d+)',body))
        return [int(cases.get(str(i),cases['_'])) for i in range(4)]
    data = facts(CUT)
    for name,key in [('htV','V'),('htCarryT','htCarryT'),('htMaxCtr','htMaxCtr'),('htAuth0HiRadix','htAuth0HiRadix')]:
        assert profile(name) == [m[key] for m in data['meta']], name
    assert literal('N_HTX_0') == data['meta'][0]['N'] and literal('N_HTX_2') == data['meta'][2]['N']
    assert literal('VERIFY_COMPS') == data['verify_hash_blocks']
    assert literal('K_HIT_144') == K and profile('htPrBits') == list(BITS) and profile('htPrT') == list(PR_T)
    assert literal('M_PR') == prod(LEAVES)-sum(prod(LEAVES[:i])*(n-1) for i,n in enumerate(PR_T))
    rodata = (TREE/'Machine/Rodata.lean').read_text()
    for i in (0,2):
        assert literal(f'BARRETT_M{i}',rodata) == int(data['meta'][i]['barrett'],16)
    for k, ceilings in [('signer_layer_step_lhs',(66000000,66000000,61000000,171000000)),
                        ('signer_layer_cycle_lhs',(316000000,316000000,272000000,652000000))]:
        assert all(lhs<=rhs for lhs,rhs in zip(data[k],ceilings)), k
    for top in (70,111):
        head = data['head'][:]
        head[4] = top
        assert all(0<r<2**22 for r in head)
        h = prod(head)
        assert h*146**5*136**166 < 2**1336
        for n146,n136,limbs in ((0,0,40),(5,0,39),(5,40,30),(5,80,20),
                                 (5,120,11),(5,160,2),(5,164,1),(5,166,1)):
            assert 2**1336 <= h*146**n146*136**n136 << (32*limbs)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table',type=Path,help='write complete CUT RAM table (offset, index, decimal and 16 LE bytes)')
    parser.add_argument('--json',action='store_true',help='also print every isolated CUT and baseline value')
    args=parser.parse_args()
    errors=compare()
    if errors:
        raise SystemExit('\n'.join(errors))
    check_contract()
    if args.json:
        print(json.dumps({'live':facts(OLD),'cut_only':facts(CUT)},indent=2))
    if args.table:
        rows = ['ram_offset\tindex\tprefix\tle128']
        rows += [f'0x{16*i:04x}\t{i}\t{x}\t{x.to_bytes(16,"little").hex()}' for i,x in enumerate(split_table(43,11,11,418))]
        args.table.write_text('\n'.join(rows)+'\n')
    print('t1a/t1b item 3: both four-layer profiles, caps, powers, compression totals, SMALL products, retry rows and all 30 cut prices agree.',
          file=sys.stderr if args.json else sys.stdout)
