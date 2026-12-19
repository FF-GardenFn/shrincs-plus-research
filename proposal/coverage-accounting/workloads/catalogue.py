"""Rows and local curve engines. No reliance on the caller's import path."""
import importlib.util
import json
import exact_inputs
from dataclasses import dataclass, asdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import sys
from types import SimpleNamespace

if not __debug__:
    raise RuntimeError("Run without -O")

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
if not (BASE/'curves').is_dir():
    BASE = BASE/'inputs/repo/proposal/coverage-accounting'
ROOT = BASE/'curves'


def load(directory, stem, alias):
    spec = importlib.util.spec_from_file_location(alias, directory/(stem+'.py'))
    module = importlib.util.module_from_spec(spec)
    sys.modules[alias] = module
    spec.loader.exec_module(module)
    return module


def family(folder, names):
    # Some sibling imports in the original scripts are absolute. Expose an
    # alias only while loading dependencies, then restore the import table.
    modules, saved = {}, {}
    try:
        for stem in names.split():
            saved[stem] = sys.modules.get(stem)
            mod = load(ROOT/folder, stem, '_wl_'+folder.replace('-', '_')+'_'+stem)
            modules[stem] = sys.modules[stem] = mod
    finally:
        for stem, old in saved.items():
            if old is None:
                sys.modules.pop(stem, None)
            else:
                sys.modules[stem] = old
    return SimpleNamespace(**modules)


reference = load(BASE, 'routing', '_wl_reference')
forest = family('fors', 'curve')
pors = family('pors-fp', 'trees parameters')
bucket = family('bpors-fp', 'parameters octopus curves partial')
chains = family('chains-bfp', 'parameters counts comparisons exact pairs')
guards = family('guarded-sharing', 'parameters local curves exhaustive')
FORS, PORS, BP, CH, GS = 'FORS', 'PORS+FP', 'BPORS+FP', 'BPORS-C+BFP', 'guarded-sharing'
FOLDERS = {FORS:'fors', PORS:'pors-fp', BP:'bpors-fp', CH:'chains-bfp', GS:'guarded-sharing'}
KINDS = ('exact', 'raw histories', 'paper bound')
COMMON = {  # log Q, h, k, exponent of FORS tree size. 2026/2502, Table 4
    '128s': (64,63,14,12), '192s': (64,63,17,14), '256s': (64,64,22,14),
    '128f': (64,66,33,6), '192f': (64,66,33,8), '256f': (64,68,35,9),
    '128-24': (24,22,6,24), '192-24': (24,21,9,25), '256-24': (24,21,12,25)
}
# 2025/2069, Tables 2, 3 and 8. Final FORS tree from footnote 3.
MORE = {'128s2':(64,66,10,13,18), '192s2':(64,66,14,15,12), '256s2':(64,66,20,14,19),
        '128f2':(64,63,20,9,8), '192f2':(64,63,31,9,13), '256f2':(64,64,35,10,10),
        '128ID3':(30,30,12,13,13), '192ID5':(30,30,17,14,14), '256ID4':(30,35,18,15,15)}
# Abri and Katz, Appendix B. ID, log Q, h, log t (per FORS tree), k, m_max.
APPENDIX = {
    9: """
aa-1 10 12 9 17 118
aa-2 10 12 10 15 117
bb-2 10 12 13 11 110
bb-6 10 9 14 11 121
cc-1 10 12 15 9 101
cc-8 10 18 16 8 96
dd-3 10 12 22 6 99
dd-20 10 17 20 7 105
A-1 20 20 8 23 143
A-2 20 25 7 21 108
B-1 20 21 13 11 112
B-7 20 18 13 13 133
C-1 20 24 16 8 97
C-14 20 24 17 8 106
D-1 20 24 21 6 94
D-9 20 17 20 8 125
AAA-2 20 18 24 6 109
E-2 30 32 10 15 114
E-5 30 36 13 10 101
F-1 30 36 14 9 94
F-5 30 40 16 8 98
G-1 30 36 21 6 94
G-7 30 32 19 7 101
H-2 40 49 11 11 90
H-5 40 40 12 13 121
I-1 40 40 16 9 112
I-6 40 50 15 8 90
J-1 40 44 21 6 95
J-7 40 45 21 7 115
K-8 50 48 11 17 149
K-11 50 60 8 19 116
L-1 50 54 16 8 97
L-11 50 55 15 10 117
M-2 50 60 18 7 98
""",
    10: """
ee-5 10 15 7 36 196
ee-11 10 20 9 22 159
ff-1 10 14 13 16 168
ff-4 10 9 13 19 204
gg-1 10 16 16 12 155
gg-2 10 12 16 13 168
hh-1 10 13 20 10 159
hh-2 10 16 19 10 151
N-1 20 24 13 16 168
N-4 20 20 11 23 206
O-2 20 22 16 13 168
P-1 20 24 18 11 157
PPP-1 20 30 23 8 144
Q-1 30 30 12 20 193
Q-5 30 32 11 22 193
R-1 30 32 16 13 168
R-6 30 33 16 14 181
S-1 30 36 19 10 150
S-2 30 30 18 12 172
T-2 40 45 12 17 162
T-5 40 42 12 19 184
U-2 40 42 16 13 168
U-6 40 44 16 13 169
V-1 40 44 18 11 158
W-1 50 50 12 20 194
W-4 50 49 12 21 207
X-1 50 56 16 12 154
X-3 50 55 13 16 163
Y-1 50 55 18 11 158
Y-2 50 56 19 10 151
""",
    11: """
ii-2 10 14 11 27 241
ii-5 10 15 12 24 236
jj-4 10 12 15 19 235
jj-9 10 12 16 20 269
kk-2 10 11 20 14 233
kk-3 10 14 19 14 218
ll-1 20 24 11 27 241
ll-4 20 24 11 27 244
mm-1 20 24 14 20 228
mm-7 20 24 14 22 255
nn-1 20 24 19 14 219
nn-4 20 30 18 14 204
xx-2 20 19 21 14 242
xx-5 20 18 23 14 271
oo-1 30 35 11 26 231
oo-9 30 35 11 30 271
pp-2 30 32 15 19 235
pp-11 30 33 15 21 261
qq-1 30 33 20 14 233
qq-4 30 30 19 16 253
rr-4 40 42 10 33 266
rr-16 40 48 12 23 225
ss-1 40 42 15 19 235
ss-6 40 44 14 22 255
tt-1 40 44 19 14 219
tt-4 40 42 20 14 232
uu-1 50 50 9 43 314
uu-6 50 54 12 24 239
vv-2 50 56 14 20 230
vv-4 50 50 16 19 254
ww-1 50 55 15 18 218
ww-5 50 56 19 14 221
""",
}


@dataclass
class Setting:
    scheme: str
    name: str
    e: int
    h: int
    parameters: dict
    source: str
    obj: object = None
    alias: str = ''
    table: int = 0

    @property
    def key(self):
        return self.scheme, self.name

    @property
    def Q(self):
        return 1 << self.e


def forest_row(name, e, h, k, a, last, src, alias='', table=0):
    p = {'k':k, 'a':a}
    if last != a:
        p['a_last'] = last
    return Setting(FORS, name, e, h, p, src, None, alias, table)


def settings():
    yield Setting(FORS, 'component', 64, 64, dict(k=12, t=7168), pors.parameters.SOURCE)
    t, k, m = pors.parameters.PUBLISHED
    yield Setting(PORS, 'component', 64, 64, dict(t=t, k=k, m_max=m), pors.parameters.SOURCE)
    src = guards.parameters.PAPER+', §1, Table 1, PDF p. 3 and §6, PDF p. 25'
    yield forest_row('GS-comp',64,64,7,21,21,src)
    yield Setting(PORS,'GS-comp',64,64,dict(t=5767168,k=7,m_max=99),src)
    p = bucket.parameters.Params(2,10,1792,6,77)
    yield Setting(BP,'GS-comp',64,64,p._asdict(),src,p)
    p = chains.parameters.Setting('GS-comp',chains.parameters.Child(12,41,5,48,48),
                                  ((3,18),),64,64,'','')
    params = dict(setting=p.name,scope='block = FTS',**asdict(p.child),K=p.K,blocks=[[3,18]])
    yield Setting(CH,p.name,64,64,params,src,p)
    for name, (p, src, _) in bucket.parameters.PUBLISHED.items():
        e, h = (64,64) if name == 'intro' else COMMON[name][:2]
        yield Setting(BP, name, e, h, p._asdict(), src, p)
    for p in guards.parameters.SETTINGS[1:]:
        e, h = (64,64) if p.name == 'component' else COMMON[p.name][:2]
        params = dict(name=p.name, K=p.K, B=p.B, O=p.O, L=p.L, t=p.t, layers=p.layers,
                      c=list(p.caps), E=p.E, Delta=p.threshold, local_cutoff=p.cutoff)
        yield Setting(GS, p.name, e, h, params, guards.parameters.source(p), p)
    for p in chains.parameters.PUBLISHED:
        e, h = COMMON[p.name][:2]
        assert (e, h) == (p.logQ, p.h)
        params = dict(setting=p.name, scope='FTS' if len(p.blocks)>1 else 'block = FTS',
                      **asdict(p.child), K=p.K, blocks=[list(z) for z in p.blocks])
        yield Setting(CH, p.name, e, h, params, p.source, p)
    for table, label, alias, t, k, m, rate in pors.parameters.originals():
        if table == 1:
            continue
        src = pors.parameters.ORIGINAL+', '+pors.parameters.PAGES[table]
        if alias:
            e, h, kf, a = COMMON[alias]
            assert (t,k,m,rate) == pors.parameters.LATER_ROWS[alias]
            assert kf == k
            yield forest_row(alias, e, h, kf, a, a, guards.parameters.PAPER+
                             ', §6, Table 4, PDF p. 24', label)
        else:
            e, h, kf, a, last = MORE[label]
            yield forest_row(label, e, h, kf, a, last, src)
        yield Setting(PORS, alias or label, e, h, dict(t=t,k=k,m_max=m), src, rate,
                      label if alias else '')
    for table, block in APPENDIX.items():
        src = f'Abri and Katz, ePrint 2025/2069, §B.{table-8}, Table {table}, PDF p. {table+21}'
        for line in block.strip().splitlines():
            label, *values = line.split()
            e, h, a, k, m = map(int, values)
            yield forest_row(label, e, h, k, a, a, src, table=table)
            yield Setting(PORS, label, e, h, dict(t=k << a,k=k,m_max=m), src, table=table)


def saved(scheme, filename):
    return (ROOT/FOLDERS[scheme]/filename).read_text(encoding='utf8')


def marked(text, prefix):
    row, = [line for line in text.splitlines() if line.startswith(prefix)]
    return row[len(prefix):].strip()


def original_references():
    result, revised = {}, {}
    for scheme in FOLDERS:
        data = json.loads(saved(scheme, 'summary.json'))
        for x,_ in exact_inputs.records(data):
            if 'curve' not in x or 'parameters' not in x:
                continue
            p = x['parameters']
            if scheme == BP and x['curve'] == 'accepted comparisons':
                name = x['name']
                assert p == bucket.parameters.PUBLISHED[name][0]._asdict()
                revised[BP, name, 'exact'] = dict(
                    C=x['C_bounds'], exact_through=x['through'],
                    intervals=x['routing']['C'], status=x['status'])
                continue
            if not (x.get('intervals',{}).get('log2_ratio') or
                    x.get('log2_ratio_range') or x.get('log2_ratio')):
                continue
            if scheme in (FORS, PORS):
                key = tuple(sorted(p.items()))
            elif scheme == BP:
                key = x['name']
            elif scheme == CH:
                if p['scope'] == 'block':
                    continue
                key = p['setting']
            else:
                key = p['name']
            result[scheme, key, x['curve']] = x
    for x in json.loads(saved(CH, 'partial.json')):
        result[CH, x['parameters']['setting'], 'exact'] = x
    assert {name for scheme,name,_ in revised if scheme == BP} == set(bucket.parameters.PUBLISHED)
    t,k,m = pors.parameters.PUBLISHED
    component = PORS, tuple(sorted(dict(t=t,k=k,m_max=m).items())), 'exact'
    record = saved(PORS, 'selfcheck.out')
    for target, label in ((result, 'accepted law'), (revised, 'refined')):
        ratio = marked(record, f'CHECKED  {label}  log2_ratio ').strip('[]').split(', ')
        target[component] = dict(log2_ratio_range=ratio, status='CHECKED')
    # Cross-check the earlier reference too where both calculations are saved.
    for key, current in revised.items():
        if key in result:
            current['baseline'] = result[key]
        result[key] = current
    return result


REFERENCES = original_references()


def reference_record(s, kind):
    key = tuple(sorted(s.parameters.items())) if s.scheme in (FORS,PORS) else s.name
    return REFERENCES.get((s.scheme,key,kind))


def reference_ratio(record):
    if record.get('intervals',{}).get('log2_ratio'):
        return record['intervals']['log2_ratio']
    if 'log2_ratio_range' in record:
        return record['log2_ratio_range']
    return record['log2_ratio']


def original(s, kind):
    record = reference_record(s,kind)
    if record is not None:
        return reference_ratio(record)


def earlier_prefix(s, values):
    """Inputs for the previous pointwise sign test, using the current records."""
    if s.scheme == PORS:
        earlier = values[:2]
        if s.name == 'component':
            line = marked(saved(PORS,'selfcheck.out'), 'CHECKED  '+exact_inputs.PAIR_ENCLOSURE)
            earlier.append(tuple(map(F,line.split())))
        return earlier
    if s.scheme == BP:
        last = {'intro':4, '128s':2}.get(s.name,1)
        return values[:last+1]
    return values


def pair_totals():
    """Successful triples for each distinct PORS parameter tuple."""
    totals = {}
    for line in saved(PORS,'pairs.out').splitlines():
        if line.startswith('parameters '):
            key = tuple(map(int,line.split()[1:]))
        elif line.startswith('triples '):
            assert key not in totals
            totals[key] = int(line.split()[1])
    return totals


def five_coordinates(p, budget, cube):
    """Multiply three coordinate counts against a cumulative table for two."""
    from collections import Counter
    from fractions import Fraction as F
    slack = budget - 5*chains.counts.supports(p.t, p.k)[0][0]
    assert slack >= 0
    total = sum(cube.values())
    # Pack the third cost, using only the width needed at this stage.
    def convolution(a, b, degree):
        width=(total**degree).bit_length()
        def pack(terms):
            blocks=Counter()
            for (i,j,k),v in terms.items():
                if max(i,j,k)<=slack:
                    blocks[i,j]+=v << (width*k)
            return blocks
        x=pack(a)
        y=pack(b) if a is not b else x
        dest=Counter()
        for (i,j),v in x.items():
            for (u,l),w in y.items():
                if i+u<=slack and j+l<=slack:
                    dest[i+u,j+l]+=v*w
        digit=(1<<width)-1
        out={}
        for (i,j),v in dest.items():
            for k in range(slack+1):
                if not v:
                    break
                part=v&digit
                if part:
                    out[i,j,k]=part
                v>>=width
        return out
    pair=convolution(cube,cube,2)
    triple=convolution(cube,pair,3)
    # Ordinary three-dimensional cumulative counts for the two-coordinate side.
    n=slack+1
    table=[[[pair.get((i,j,k),0) for k in range(n)] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            for k in range(1,n):
                table[i][j][k]+=table[i][j][k-1]
        for j in range(1,n):
            for k in range(n):
                table[i][j][k]+=table[i][j-1][k]
        if i:
            for j in range(n):
                for k in range(n):
                    table[i][j][k]+=table[i-1][j][k]
    hits=sum(v*table[slack-i][slack-j][slack-k] for (i,j,k),v in triple.items())
    accepted=chains.counts.support_total(p,5,budget)*(p.B*p.N)**5
    return F(hits,p.D**5*accepted**2)


def prefix(s):
    """Prior finite counts as fractions, never the displayed decimal samples."""
    if s.scheme in (PORS, BP):
        p = s.parameters
        T = comb(p['t'],p['k']) if s.scheme==PORS else s.obj.omega
        values = exact_inputs.exact_rows(ROOT/FOLDERS[s.scheme],s,{0:F(0),1:F(1,T)})
        if s.scheme==BP and s.name in bucket.parameters.PUBLISHED:
            # Check the named records against the independent summary format
            # before the local two-history counters can fill a missing entry.
            record = REFERENCES[BP, s.name, 'exact']
            end = record['exact_through']+1
            assert values[:end] == list(map(F,record['C'][:end])), s.key
        if s.scheme==BP and s.name in ('128s','intro'):
            p = s.obj
            ch = chains.parameters.Child(p.B,p.t,p.k,0,0)
            cube = chains.pairs.coordinate_pairs(ch)
            if p.K==5:
                x = five_coordinates(ch,p.budget,cube)
            else:
                x = chains.pairs.pair_block(ch,p.K,p.budget,cube)
            entries = {j:v for j,v in enumerate(values) if v is not None}
            exact_inputs.combine(entries,2,x)
            values = [entries.get(j) for j in range(max(entries)+1)]
        return values
    if s.scheme == CH:
        if s.name=='GS-comp':
            p = s.obj.child
            cube = chains.pairs.coordinate_pairs(p)
            second = chains.pairs.pair_block(p,3,18,cube)
            return [F(0),F(1,(p.B*p.D)**3),second]
        if s.e == 24:
            return list(map(F, REFERENCES[CH, s.name, 'exact']['known_fractions']))
        large = {x['block']: x['successes'] for x in map(json.loads,saved(CH,'blocks.jsonl').splitlines())}
        curves = [chains.exact.normalize(s.obj.child,k,m,large[f'{s.name}.{k}.{m}'])
                  for k,m in s.obj.blocks]
        return [prod(items) for items in zip(*curves)]
    return []


def straightforward(s, length):
    if s.scheme == FORS:
        p = s.parameters
        if 'a_last' in p:
            row = [forest.curve.coverage(1 << p['a'], p['k']-1, r) *
                   forest.curve.coverage(1 << p['a_last'], 1, r) for r in range(length)]
        else:
            t = p['t'] if 't' in p else 1 << p['a']
            row = [forest.curve.coverage(t, p['k'], r) for r in range(length)]
        return [row]*3
    if s.scheme == PORS:
        t, k = s.parameters['t'], s.parameters['k']
        return [prefix(s), pors.trees.raw(t,k,length), pors.trees.bound(t,k,length)]
    if s.scheme == BP:
        return [prefix(s), *bucket.curves.independent_curves(*s.obj[:4], length)]
    if s.scheme == CH:
        p = s.obj.child
        raw = chains.comparisons.raw_curve(p, length-1)
        upper = chains.comparisons.bound_curve(p, length-1)
        return [prefix(s), [x**s.obj.K for x in raw], [x**s.obj.K for x in upper]]
    raise ValueError(s)


def guard_curves(s,length):
    """Outward matrix version of guarded-sharing Eq. (26). See DETAILS §5."""
    from visits import S, up
    from witness import box
    p = s.obj
    end = min(length-1,55) if p.B >= 16 else length-1
    grid = 1 << 400
    H = guards.local.numerators(p.caps,p.E,end)
    # Compare with the unmodified exact code. Reuse its local counts.
    old = guards.curves.numerators
    try:
        guards.curves.numerators = lambda caps,E,n: H[:n+1]
        test = guards.curves.curves(p,6)
    finally:
        guards.curves.numerators = old
    rows = {grant:[None]+[guards.local.last_row(p,m,H,grant) for m in range(1,end+1)]
            for grant in (False,True)}
    binom = [[comb(i,j)*(p.t-1)**(i-j) for j in range(i+1)] for i in range(end+1)]
    def child(n,grant,previous):
        # Recurrence for low owner counts does not use the local grant.
        tpower = p.t**n
        mat=[]
        for m in range(1,n+1):
            if grant and m <= p.cutoff:
                mat.append(previous[m-1])
                continue
            row = [0]*n
            for j,val in enumerate(rows[grant][m]):
                for i,w in enumerate(binom[n-m]):
                    row[i+j] += val*w
            den = tpower*p.N**(m+1)
            assert sum(row)<=den
            mat.append([x*grid//den for x in row])
        u = [grid]*n
        for _ in range(p.layers):
            u = [sum(x*y for x,y in zip(row,u)) >> 400 for row in mat]
        low = sum(comb(n,j)*(p.O-1)**(n-j)*v for j,v in enumerate(u,1))//p.O**n
        return (low*(S//grid),min(grid,low+(n+1)*p.layers+1)*(S//grid)),mat

    actual,relaxed = [(0,0)],[(0,0)]
    for n in range(1,end+1):
        val,mat = child(n,False,None)
        actual.append(val)
        relaxed.append(val if n<=p.cutoff else child(n,True,mat)[0])
    def bucket_box(row,r,rate):
        den = S*p.B**r
        l = u = 0
        for j in range(r+1):
            w = comb(r,j)*(p.B-1)**(r-j)
            x,y = row[j] if j<len(row) else (0,S)
            l += x*w
            u += y*w
        z = rate.numerator*S
        d = rate.denominator*den**p.K
        return z*l**p.K//d, up(z*u**p.K,d)
    result = []
    for kind,row,tau in zip(KINDS,(actual,actual,relaxed),(p.tau,F(1),p.tau)):
        curve = [bucket_box(row,r,tau) for r in range(length)]
        for v,(a,z) in zip(test[kind],curve):
            assert a <= S*v <= z
        result.append(curve)
    return result



# Signing columns of Tables 9-11, used to check the Appendix B interpretation.
TIMING = {label:(int(n),F(rate)) for label,n,rate in (line.split() for line in """
aa-1 99621 1.6
aa-2 91011 2.1
bb-2 885679 2.9
bb-6 851489 2.8
cc-1 7433050 3.5
cc-8 6509168 3.4
dd-3 98004671 3.8
dd-20 99044162 3.5
A-1 90529 1.1
A-2 99945 2.0
B-1 869977 1.1
B-7 916736 2.4
C-1 5235294 2.4
C-14 7815585 0.9
D-1 77561197 2.7
D-9 99800923 1.0
AAA-2 460846097 2.6
E-2 973177 0.8
E-5 843909 0.9
F-1 9972960 0.9
F-5 7543099 0.9
G-1 96443756 2.2
G-7 85269571 0.7
H-2 883934 1.3
H-5 893962 1.7
I-1 7746542 1.0
I-6 8735460 0.9
J-1 76628655 1.5
J-7 99844258 0.6
K-8 971740 0.4
K-11 999911 0.1
L-1 9958491 1.2
L-11 6790628 0.8
M-2 99979656 0.1
ee-5 93440 1.2
ee-11 99751 0.5
ff-1 966198 1.6
ff-4 894045 0.9
gg-1 5833333 1.1
gg-2 6034172 2.2
hh-1 89112970 3.6
hh-2 70418463 1.6
N-1 966196 1.6
N-4 998736 0.5
O-2 6034171 2.2
P-1 64401269 1.9
PPP-1 653380841 2.5
Q-1 969940 2.9
Q-5 994362 2.2
R-1 9501433 1.4
R-6 8023462 3.2
S-1 99408912 1.9
S-2 65253268 3.5
T-2 857925 2.6
T-5 875709 1.6
U-2 7796983 1.7
U-6 9334738 0.8
V-1 63901877 1.1
W-1 960257 1.9
W-4 997314 0.6
X-1 9285057 1.2
X-3 8935114 1.9
Y-1 77537460 0.9
Y-2 70418460 1.6
ii-2 925273 2.4
ii-5 794115 2.6
jj-4 6426066 2.5
jj-9 8449160 1.4
kk-2 63432737 2.5
kk-3 71898550 3.8
ll-1 925271 2.4
ll-4 997298 0.7
mm-1 7877067 2.7
mm-7 9965133 0.9
nn-1 94942988 1.7
nn-4 84158529 3.4
xx-2 670741787 3.0
xx-5 645131348 1.8
oo-1 830443 3.1
oo-9 885778 1.6
pp-2 7140815 2.3
pp-11 8905012 2.8
qq-1 99092511 1.6
qq-4 97654028 2.2
rr-4 951969 2.8
rr-16 856319 2.9
ss-1 8713165 1.9
ss-6 9965131 0.9
tt-1 94942986 1.7
tt-4 99415406 2.7
uu-1 996966 0.9
uu-6 919417 0.6
vv-2 9982416 0.9
vv-4 9385835 1.6
ww-1 47190719 1.8
ww-5 92995844 0.6
""".strip().splitlines())}
