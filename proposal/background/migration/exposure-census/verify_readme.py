"""Regenerate the study from aggregate data and compare every line, including prose figures.

No imports from the census. Integers are satoshis until presentation. Only the
rounded balances printed by the text queries are read as decimal BTC.
"""
import csv
import difflib
import json
import re
import sys
from collections import Counter
from dataclasses import dataclass
from datetime import datetime
from decimal import Decimal as D
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = HERE / "tables"
BTC = 100_000_000
CLASSES = ('p2wpkh', 'p2sh', 'p2pkh', 'p2wsh')
VISIBLE = ('p2pk', 'p2tr', 'multisig')
OTHER = ('nonstandard', 'witness_unknown', 'p2a')
OWN = 'its own script was spent before'
AWAY = 'the key was shown elsewhere'
PERIODS = ((2009, 2011), (2012, 2013), (2014, 2016), (2017, 2019), (2020, 2022), (2023, 2026))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rows(name):
    with (T / name).open(newline='', encoding='utf-8') as f:
        return list(csv.DictReader(f))


def checked_rows(name):
    raw = rows(name)
    seen = set()
    for r in raw:
        key = tuple(v for k, v in r.items() if k not in ('coins', 'satoshis', 'scripts'))
        require(key not in seen and int(r['coins']) >= 0 and int(r['satoshis']) >= 0,
                f'{name} duplicate or invalid row {key}')
        seen.add(key)
    return raw


def number(n):
    return f'{n:,}'


def btc(sats, places=2):
    return f'{D(sats)/BTC:,.{places}f}'


def pct(a, b, places=2):
    return f'{D(a)*100/b:.{places}f}%'


def table(header, data):
    columns = header.split('|')
    def line(row):
        require(len(row) == len(columns), f'Bad column count in {row}')
        return '| ' + ' | '.join(map(str, row)) + ' |'
    return '\n'.join([line(columns), '|' + '---|' * len(columns)] + [line(row) for row in data])


@dataclass(frozen=True)
class Cell:
    n: int
    s: int

    def __add__(self, b):
        return Cell(self.n + b.n, self.s + b.s)

    def __sub__(self, b):
        return Cell(self.n - b.n, self.s - b.s)


ZERO = Cell(0, 0)


def cell(row):
    return Cell(int(row['coins']), int(row['satoshis']))


def select(data, **filters):
    return [r for r in data if all(r[k] == x for k, x in filters.items())]


def total(data, **filters):
    return sum(map(cell, select(data, **filters)), ZERO)


def scripts(data):
    return sum(int(r['scripts']) for r in data)


def years(data, field, lo, hi):
    return [r for r in data if lo <= int(r[field]) <= hi]


def group(data, *fields):
    groups = {}
    for row in data:
        key = tuple(str(row[field]) for field in fields)
        groups[key] = groups.get(key, ZERO) + cell(row)
    return groups


def extract(pattern, text):
    match = re.search(pattern, text, re.M)
    require(match is not None, f'Missing query result {pattern}')
    return tuple(D(n.replace(',', '')) if '.' in n else int(n.replace(',', '')) for n in match.groups())


def minutes(start, end):
    dt = lambda t: datetime.strptime(t, '%H:%M')
    return int((dt(end) - dt(start)).total_seconds() // 60)


def comparisons(v):
    sources = rows('earlier.csv')
    out = []
    for r in sources:
        when = number(int(r['height'])) if r['height'] else r['date']
        label = f"[{r['author']}]({r['post']}), {when}"
        ours = ' / '.join(v[k] for k in r['fields'].split()) if r['fields'] != '-' else 'No counterpart'
        out.append((label, r['quantity'], r['quoted'], ours, r['comment']))
    v['comparison'] = table('Post and block or date|Measure|Earlier|Here|Scope of the comparison', out)

    def previous(post, fields):
        r, = [r for r in sources if r['post'].endswith('/' + post) and r['fields'] == fields]
        return r

    def decimals(text):
        return [D(s.replace(',', '')) for s in re.findall(r'\d+(?:,\d{3})*(?:\.\d+)?', text)]

    # Use unrounded values here, including in relative differences.
    differences = []
    for name, post, fields, i in (
            ('All exposed', '3088/1', 'exposed exposed_pct', 0),
            ('Visible', '3088/1', 'visible', 0), ('Matched', '3088/1', 'hit', 0),
            *((c.upper(), '3088/1', 'hit_'+c+' '+c, 0) for c in CLASSES),
            ('Spent from', '3088/5', 'own_s own', 1), ('P2PK', '3199/1', 'p2pk_n keys p2pk', 2)):
        r = previous(post, fields)
        key = fields.split()[i]
        earlier = decimals(r['quoted'])[i]
        diff = D(v['_sats'][key])/BTC - earlier
        differences.append((f"[{r['author']}]({r['post']}), {int(r['height']):,}", name,
                            f'{earlier:,.2f}', v[key], f'{diff:+,.2f}', f'{100*diff/earlier:+.2f}%'))
    v['differences'] = table('Earlier block|Measure|Earlier BTC|Here BTC|Change in BTC|Change', differences)
    a = previous('3088/1', 'hit')
    b = previous('3199/1', 'p2pk_n keys p2pk')
    v['gap_a'] = number(v['height']-int(a['height']))
    v['gap_b'] = number(v['height']-int(b['height']))
    n, k, balance = decimals(b['quoted'])
    v['fewer_p2pk'] = number(n - v['_counts']['p2pk'])
    v['fewer_keys'] = number(k - int(v['keys'].replace(',', '')))
    v['rewards'] = number(round((balance-D(v['_sats']['p2pk'])/BTC)/50))
    funded, spent = decimals(previous('3255/1', 'scripts own_s')['quoted'])
    v['fewer_own'] = number(spent - int(v['own_s'].replace(',', '')))
    v['more_funded'] = number(int(v['scripts'].replace(',', '')) - funded)
    v['list_away'] = previous('3255/1', 'away_s')['quoted']
    v['change_hit'] = f"{100*(D(v['_sats']['hit'])/BTC/decimals(a['quoted'])[0]-1):.1f}%"
    old_own = decimals(previous('3088/5', 'own_s own')['quoted'])[1]
    v['change_own'] = f"{100*(1-D(v['_sats']['own'])/BTC/old_own):.1f}%"


def results():
    v = {'_sats': {}, '_counts': {}}
    meta = json.loads((T/'summary.json').read_text())
    run = json.loads((T/'run.json').read_text())
    p, scan = meta['parameters'], meta['scan']
    height = meta['base_height']
    v.update(height=height, block=number(height), run=run, params=p, bench=run['benchmark'],
             offline=run['offline'], independent=run['independent'], base=meta['base_hash'])
    require(height+1 == scan['blocks'] and run['base_hash'] == v['base'], 'Base block')
    require(p['height_mode'] == 'linked' and p['xor'] and p['network'] == 'mainnet', 'Scan mode')
    require(p['reused_file_checkpoints'] == run['pilot_files'], 'Pilot files')
    v.update({name: number(x) for name, x in scan.items()})
    v.update({name+'_seconds': f'{x:,.3f}' for name, x in meta['timing_seconds'].items()})
    v.update(files=number(p['files']), pending=number(p['files']-p['reused_file_checkpoints']),
             dump_min=minutes(run['dump_start'], run['dump_end']),
             tables_min=minutes(run['scan_end'], run['tables_end']),
             builders=len(set(run['fingerprints'])), tip=number(run['tip']),
             snapshot_bytes=number(run['snapshot_bytes']), dbcache=number(run['dbcache']),
             record_gb=f"{D(scan['record_bytes'])/10**9:.2f}")
    candidates = meta['candidates']
    stages = ('tested','prefilter_passed','matched')
    for k in stages:
        require(candidates[k] == sum(candidates[event][k] for event in ('payments','publications')),
                'candidate count ' + k)
    v['probes'] = table('Observation|Tested|Passed bitmap|Full matches',
                        [[key.title(), *[number(data[k]) for k in stages]] for key, data in
                         [('payments', candidates['payments']), ('publications', candidates['publications']),
                          ('all', candidates)]])
    by = {r['script_class']: cell(r) for r in checked_rows('by-type.csv')}
    h = checked_rows('hashed-all.csv')
    e = checked_rows('exposed-hashed.csv')
    pk = checked_rows('p2pk.csv')
    fp = checked_rows('extra/extra-first-paid.csv')
    ba = checked_rows('extra/extra-before-after.csv')
    t_public = rows('public/quantum-by-type-2026-12-06.csv')
    y_public = rows('public/quantum-by-year-2026-12-06.csv')
    require(all(int(r['as_of_block']) == height for r in t_public+y_public), 'Public table block')
    require(len(t_public) == len(by) == len(CLASSES+VISIBLE+OTHER), 'Class count')
    require(by == {k: cell(r) for k,r in meta['by_type'].items()} ==
            {r['output_type']: Cell(int(r['outputs']), int(r['amount_sats'])) for r in t_public},
            'Class totals differ from summary or public table')
    supply = sum(by.values(), ZERO)
    visible = sum((by[c] for c in VISIBLE), ZERO)
    other = sum((by[c] for c in OTHER), ZERO)
    hashed, hit = total(h), total(e)
    miss = total(h, exposed='no')
    exposed = visible + hit
    own, away = total(e, route=OWN), total(e, route=AWAY)
    require(supply == cell(meta['totals']) == visible + other + hashed and
            supply.n == run['node_coins'], 'Snapshot totals')
    require(own + away == hit == total(h, exposed='yes') == hashed-miss, 'Exposed rows')
    require(set(r['script_class'] for r in h+e+fp+ba) == set(CLASSES), 'Hashed classes')
    require(sum(int(r['all_unspent_sats']) for r in y_public) == supply.s, 'Public year total')
    for c in VISIBLE:
        require(sum(int(r[c+'_sats']) for r in y_public) == by[c].s, 'Year total ' + c)
    require(all(int(r['exposed_sats']) == sum(int(r[c+'_sats']) for c in VISIBLE)
                for r in y_public), 'Public visible value by year')
    require(total(pk) == by['p2pk'], 'P2PK total')
    require(group(h, 'script_class','exposed') == group(fp, 'script_class','exposed'), 'First paid totals')
    require(group(e, 'script_class','year_first_paid') ==
            group(select(fp, exposed='yes'), 'script_class','year_first_paid'), 'First paid years')
    require(group(e, 'script_class','year_created') == group(ba, 'script_class','year_created') ==
            group(select(h, exposed='yes'), 'script_class','year_created'), 'Creation years')
    require(group(e, 'script_class') == group(meta['exposed_by_first_shown_year'], 'script_class'),
            'First publication totals')
    require(scripts(fp) == meta['distinct_hashed_scripts'], 'Distinct hashed scripts')
    require(all(int(r['year_created']) >= int(r['year_first_paid']) for r in e), 'First paid year')
    for c in CLASSES:
        require(total(h, script_class=c) == by[c], c+' funded')
        require(total(e, script_class=c) == cell(meta['exposed_by_class'][c]), c+' published')
        for route in (OWN, AWAY):
            require(total(e, script_class=c, route=route) ==
                    cell(meta['exposed_by_class_and_route'][c][route]), c+' '+route)

    def record(key, pair):
        v[key], v[key+'_n'], v[key+'_pct'] = btc(pair.s), number(pair.n), pct(pair.s, supply.s)
        v['_sats'][key], v['_counts'][key] = pair.s, pair.n
        v[key+'_sat'] = number(pair.s)

    groups = dict(visible=visible, hit=hit, miss=miss, other=other, supply=supply, exposed=exposed)
    for key, pair in {**by, **groups, 'own': own, 'away': away, 'hashed': hashed,
                      'visible_own': visible+own, 'no_own': hashed-own,
                      'ex_no_tr': exposed-by['p2tr']}.items():
        record(key, pair)
    v['modeled'] = number(supply.n-other.n)
    v['snapshot'] = table('Unspent at the base block|Outputs|Satoshis|BTC|Share of BTC',
        [(label, number(x.n), number(x.s), btc(x.s), pct(x.s, supply.s))
         for label, x in zip(('Visible by type','Hashed, match','Hashed, no match','Other','All',
                              'Of which exposed'), groups.values())])
    v['types'] = table('Class|Outputs|Satoshis|BTC',
                       [(c.upper(), number(x.n), number(x.s), btc(x.s)) for c,x in by.items()])
    v['sort_gb'] = f'{D(supply.n)*45/10**9:.2f}'
    disk = run['benchmark']
    bitmap = D(12*(1 << (p['bitmap_bits']-12)) + 8*meta['distinct_hashed_scripts'])/10**9
    result_db = D(disk['result_mb'])*meta['distinct_hashed_scripts']/disk['targets']/1000
    estimated = D(run['db_gb']) + bitmap + result_db + D(scan['record_bytes'])/10**9
    v.update(bitmap_gb=f'{bitmap:.2f}',result_gb=f'{result_db:.2f}',work_gb=f'{estimated:.2f}')
    count = scripts(fp)
    matched = scripts(select(fp, exposed='yes'))
    v.update(scripts=number(count), hit_s=number(matched), hit_s_pct=pct(matched, count),
             hit_n_pct=pct(hit.n, hashed.n), matched_value_pct=pct(hit.s, hashed.s))
    class_rows = []
    for c in (*CLASSES, None):
        filt = {'script_class':c} if c else {}
        all_c, hit_c = total(h, **filt), total(e, **filt)
        nc = scripts(select(fp, exposed='yes', **filt))
        ow, el = total(e, route=OWN, **filt), total(e, route=AWAY, **filt)
        if c:
            record('hit_'+c, hit_c)
            record('own_'+c, ow)
            v['s_'+c] = number(nc)
        class_rows.append((c.upper() if c else 'All', number(nc), number(hit_c.n), btc(hit_c.s),
                           pct(hit_c.s, all_c.s), btc(ow.s), btc(el.s)))
    v['classes'] = table('Class|Matched scripts|Matched coins|Matched BTC|Share of class BTC|Own BTC|Elsewhere only BTC', class_rows)
    v['own_kh_pct'] = pct(sum(total(e, route=OWN, script_class=c).s for c in ('p2pkh','p2wpkh')),
                          by['p2pkh'].s+by['p2wpkh'].s)

    # A wrapped key program is a type of script. It need not have revealed its inner key.
    sh = total(e, script_class='p2sh')
    wrap = total(e, script_class='p2sh', kind_shown='wrapped-p2wpkh')
    single = total(e, script_class='p2pkh') + total(e, script_class='p2wpkh') + wrap
    rest = hit-single
    multis = total([r for r in e if r['kind_shown'].startswith('multisig-')])
    three = total([r for r in e if r['script_class']=='p2wsh' and r['kind_shown'].startswith('multisig-3-of-5-')])
    multi_forms = Counter()
    for r in e:
        if r['kind_shown'].startswith('multisig-'):
            multi_forms[r['script_class'], r['kind_shown'].split('-')[1], r['kind_shown'].split('-')[3]] += cell(r).s
    require(three.s == max(multi_forms.values()), 'Largest multisig kind')
    record('sh_rest', sh-wrap)
    v.update(wrap_pct=pct(wrap.s, sh.s), script_remainder_pct=pct(rest.s, sh.s+total(e, script_class='p2wsh').s),
             single_share=pct(single.s, hit.s), multi_pct=pct(multis.s, rest.s))
    kinds = [('P2WPKH', total(e, script_class='p2wpkh')),
             ('P2PKH, compressed', total(e, script_class='p2pkh', kind_shown='compressed')),
             ('P2PKH, uncompressed', total(e, script_class='p2pkh', kind_shown='uncompressed')),
             ('P2SH wrapping P2WPKH', wrap)]
    require(sum((x for _, x in kinds), ZERO) == single, 'Key types')
    for key, pair in [('single', single), ('rest', rest), ('three', three)]:
        record(key, pair)
    kinds += [('Single-key forms', single), ('Other script matches', rest),
              ('Of which recognized multisig', multis), ('Of which P2WSH 3-of-5', three),
              ('P2SH wrapping P2WSH', total(e, script_class='p2sh', kind_shown='wrapped-p2wsh'))]
    v['kinds'] = table('First kind matched|Coins|BTC|Share of matched BTC',
                       [(name, number(x.n), btc(x.s), pct(x.s, hit.s)) for name, x in kinds])

    # Keep creation, first payment and first publication separate.
    order_rows = []
    for key in ('before','same block','after'):
        x = total(ba, order=key)
        record(key.replace(' ', '_'), x)
        order_rows.append((key.capitalize(), number(x.n), pct(x.n, hit.n), number(x.s), btc(x.s), pct(x.s, hit.s)))
    require(sum((total(ba, order=k) for k in ('before','same block','after')), ZERO) == hit,
            'Publication order')
    v['order'] = table('Creation relative to publication|Coins|Share of coins|Satoshis|BTC|Share of BTC',order_rows)
    v['after_classes'] = ', '.join(f"{c.upper()} {pct(total(ba, order='after', script_class=c).s, total(e, script_class=c).s, 1)}"
                                  for c in CLASSES)
    v['after_coins_pct'] = pct(total(ba, order='after').n, hit.n, 0)
    v['after_value_pct'] = pct(total(ba, order='after').s, hit.s, 0)
    first, creation = [], []
    shown = meta['exposed_by_first_shown_year']
    for lo, hi in (*PERIODS, (PERIODS[0][0], PERIODS[-1][1])):
        label = f'{lo} to {hi}' if (lo,hi) in PERIODS else 'All'
        window = years(fp, 'year_first_paid', lo, hi)
        paid = select(window, exposed='yes')
        x, y = total(paid), total(window, exposed='no')
        a = years(h, 'year_created', lo, hi)
        born, found = total(a), total(a, exposed='yes')
        pub = total(years(shown, 'year_first_shown', lo, hi))
        first.append((label, number(scripts(paid)), number(x.n), btc(x.s), btc(y.s), pct(x.s, x.s+y.s)))
        creation.append((label, btc(born.s), btc(found.s), pct(found.s,born.s), btc(pub.s)))
    require(x == found == pub == hit and x+y == born == hashed, 'Year coverage')
    v['payments'] = table('First paid|Matched scripts|Matched coins|Matched BTC|Unmatched BTC|Matched share', first)
    v['creation'] = table('Period|Created, hashed BTC|Of which matched|Matched share|First published, matched BTC', creation)
    early = years(fp, 'year_first_paid', 2009, 2011)
    recent = years(fp, 'year_first_paid', 2020, 2026)
    record('old_paid', total(early))
    record('old_hit', total(early, exposed='yes'))
    record('old_miss', total(early, exposed='no'))
    for key, pool, name in [('yes',hit,'recent_hit'),('no',miss,'recent_miss')]:
        x = total(recent, exposed=key)
        record(name, x)
        v[name+'_share'] = pct(x.s, pool.s, 1)

    pk_all = by['p2pk']
    old = total(years(pk, 'year_created', 2009, 2011))
    old_bound = old + total(early, exposed='yes')
    rewards = total(pk, coinbase='yes')
    record('early_cb', total(years(pk, 'year_created', 2009, 2010), coinbase='yes'))
    record('later_cb', total(years(pk, 'year_created', 2011, 2012), coinbase='yes'))
    record('reward', rewards)
    record('early_pk', old)
    record('bound', old_bound)
    v.update(early_pct=pct(old.s,pk_all.s), bound_share=pct(old.s,old_bound.s,1),
             reward_share=pct(rewards.s,pk_all.s))
    origin = [('Coinbase',rewards), ('Other',pk_all-rewards)]
    pk_kinds = [(label.capitalize(),total(pk,key_kind=label)) for label in ('uncompressed','compressed','hybrid')]
    require(sum((value for _,value in pk_kinds),ZERO) == pk_all, 'Serialized key types')
    v['pk_breakdown'] = table('P2PK split|Category|Outputs|Satoshis|BTC',
            [(name,label,number(x.n),number(x.s),btc(x.s))
             for name, data in [('Origin',origin), ('Key encoding',pk_kinds)] for label,x in data])
    by_year = {int(r['year']):int(r['p2pk_sats']) for r in y_public}
    require(len(by_year)==len(y_public) and sum(by_year[y] for y in (2009,2010,2011)) == old.s,
            'Public early P2PK balance')
    pk_rows = []
    for lo,hi in [(y,y) for y in range(2009,2013)] + [(2013,2026), (2009,2026)]:
        ours = total(years(pk, 'year_created', lo, hi))
        source = sum(by_year[y] for y in range(lo,hi+1))
        label = str(lo) if lo == hi else ('All' if lo == 2009 else '2013 and later')
        pk_rows.append((label, number(ours.n), btc(ours.s), pct(ours.s, pk_all.s), btc(source),
                        number(ours.s-source)))
    require(ours == pk_all, 'P2PK coverage')
    v['pk_years'] = table('Created|Outputs|Our BTC|Our share|Public BTC|Ours less public, satoshis', pk_rows)
    v['pk_shift'] = btc(total(pk,year_created='2009').s-by_year[2009])
    v['pk_2010'] = btc(by_year[2010]-total(pk,year_created='2010').s)
    v['pk_2011'] = btc(by_year[2011]-total(pk,year_created='2011').s)

    keys = (T/'extra/extra-p2pk-keys.txt').read_text()
    n,s = extract(r'^snapshot: ([\d,]+) coins, (\d+) sats$', keys)
    require(Cell(n,s) == supply, 'P2PK query snapshot')
    n,s,distinct = extract(r'^p2pk: ([\d,]+) outputs, (\d+) sats .*? ([\d,]+) distinct keys$',keys)
    require(Cell(n,s) == pk_all,'P2PK query totals')
    v['keys'] = number(distinct)
    sizes = []
    for k in ('one output','two to ten','more than ten'):
        num, outputs, value = extract(r'^  '+k+r': ([\d,]+) keys, ([\d,]+) outputs, ([\d,.]+) BTC$', keys)
        if k=='one output':
            v.update(one_pk=number(num), one_pk_pct=pct(value*BTC,pk_all.s))
        sizes.append((k,num,outputs,value))
    require(sum(x[1] for x in sizes)==distinct and sum(x[2] for x in sizes)==pk_all.n, 'P2PK keys')
    v['pk_sizes'] = table('Outputs per key|Keys|Outputs|BTC|Share of BTC',
                          [(k.capitalize(),number(m),number(n),f'{s:,.2f}',pct(s*BTC,pk_all.s)) for k,m,n,s in sizes])
    fifty,fifty_btc = extract(r'^  exactly 50 BTC: ([\d,]+) keys, ([\d,.]+) BTC$',keys)
    require(fifty*50 == fifty_btc, 'P2PK balance band')
    v.update(fifty=number(fifty), fifty_btc=f'{fifty_btc:,.2f}',
             fifty_out=number(extract(r'^  exactly 50 BTC: ([\d,]+) outputs,', keys)[0]))

    conc = (T/'extra/extra-concentration.txt').read_text()
    for name, exposed_label in [('exposed','yes'),('not exposed','no')]:
        for c in (*CLASSES, 'all'):
            rows_c = select(fp, exposed=exposed_label, **({} if c=='all' else {'script_class':c}))
            m,n,s = extract(f'^  {c} {name}'+r': ([\d,]+) scripts, ([\d,]+) coins, (\d+) sats', conc)
            require(m == scripts(rows_c) and Cell(n,s) == total(rows_c), 'Concentration totals '+c)
    flags = [extract(f'^  flags {i}'+r': ([\d,]+) scripts, ([\d,.]+) BTC$',conc) for i in (1,2,3)]
    (one,x), (two,y), (both,z) = flags
    require(one+two+both == matched and btc(away.s)==f'{y:,.2f}' and
            abs((x+z)*BTC-own.s) <= D('0.01')*BTC, 'Route flags')
    v.update(own_s=number(one+both), away_s=number(two))
    v['routes'] = table('Evidence over the whole history|Scripts|BTC',
                        [(label,number(n),f'{b:,.2f}') for label,(n,b) in zip(
                            ('Own only','Elsewhere only','Both'), flags)] +
                        [('Any own shape', v['own_s'], btc(own.s))])
    marks = re.findall(r'^    (\d+)% of the value is on the largest ([\d,]+) scripts$', conc, re.M)
    require([m for m,_ in marks] == ['50','90','99']*2,'Balance cutoffs')
    v['concentration'] = table('Share reached|Matched scripts|Unmatched scripts',
                               [(m+'%',n,marks[i+3][1]) for i,(m,n) in enumerate(marks[:3])])
    b = re.findall(r'^  exposed \| (.+?) BTC \| ([\d,]+) scripts \| ([\d.,]+) BTC \| ([\d.]+%) of',conc,re.M)
    require(sum(int(r[1].replace(',','')) for r in b) == matched and len(b)==9, 'Balance counts')
    require(abs(sum(D(r[2].replace(',','')) for r in b)*BTC-hit.s)<=len(b)*500000, 'Rounded balance bands')
    u = re.findall(r'^  not exposed \| (.+?) BTC \| ([\d,]+) scripts \| ([\d.,]+) BTC \| ([\d.]+%) of',conc,re.M)
    require([r[0] for r in b] == [r[0] for r in u], 'Band boundaries')
    require(sum(int(r[1].replace(',','')) for r in u) == count-matched, 'Unmatched band counts')
    require(abs(sum(D(r[2].replace(',','')) for r in u)*BTC-miss.s)<=len(u)*500000, 'Unmatched balances')
    def band_total(data):
        return sum(D(r[2].replace(',','')) for r in data)
    for name, section in [('low',slice(-2)), ('large',slice(-2,None)), ('largest',slice(-1,None))]:
        amount = band_total(b[section])
        v[name+'_share'] = pct(amount, amount+band_total(u[section]))
    val, = extract(r'^  ([\d,.]+) BTC \| 1 outputs \(0 block rewards\)', keys)
    require(extract(r'^  over 1,000 BTC: ([\d,]+) keys, ([\d,.]+) BTC$', keys)==(1,val),
            'Largest P2PK key')
    v['largest_pk'] = f'{val:,.2f}'
    v['bands'] = table('BTC per matched script|Scripts|BTC|Share of matched BTC',b)
    v.update(largest_s=b[-1][1],largest=b[-1][2],tiny_s=b[0][1],tiny=b[0][2],
             large_s=number(sum(int(r[1].replace(',','')) for r in b[-2:])),
             large=f"{sum(D(r[2].replace(',','')) for r in b[-2:]):,.2f}")

    # This query prints independent whole-BTC roundings. Never infer fractional digits.
    bins = (T/f"extra/coins-per-script-{height}.txt").read_text()
    bucket = {}
    for line in bins.splitlines()[1:-1]:
        cls,rest = line.split(maxsplit=1)
        label,m,n,amount,pc,pb = rest.rsplit(None,5)
        bucket[cls,label] = tuple(int(a.replace(',','')) for a in (m,n,amount))+(pc,pb)
    labels = ('1 coin','2 to 9','10 to 99','100 to 999','1,000 or more')
    require(len(bucket)==len(labels)*(len(CLASSES)+1), 'Script bucket count')
    for c in (*CLASSES,'ALL'):
        nc = hashed if c=='ALL' else by[c]
        ns = count if c=='ALL' else scripts(select(fp,script_class=c))
        cls_rows = [bucket[c,label] for label in labels]
        require(sum(x[0] for x in cls_rows)==ns and sum(x[1] for x in cls_rows)==nc.n, c+' script counts')
        require(abs(sum(x[2] for x in cls_rows)*BTC-nc.s)<=len(labels)*BTC//2,c+' rounded amounts')
        for label,(m,n,a,pc,pb) in zip(labels,cls_rows):
            require(pct(n,nc.n,1)==pc and pct(a*BTC,nc.s,1)==pb, c+' percentages')
            if c=='ALL':
                for i,value in enumerate((m,n)):
                    require(sum(bucket[k,label][i] for k in CLASSES)==value, 'Class sum '+label)
    require(extract(r'^totals: scripts ([\d,]+) coins ([\d,]+) BTC ([\d,]+)',bins) ==
            (count,hashed.n,round(D(hashed.s)/BTC)), 'Printed bucket totals')
    single_s,single_n,single_btc,*_ = bucket['ALL','1 coin']
    v['buckets'] = table('Coins per script|Scripts|Coins|BTC, whole|Share of coins|Share of BTC',
                         [(label,*[number(x) for x in r[:3]],*r[3:]) for label,r in zip(labels,cls_rows)] +
                         [('All',number(count),number(hashed.n),btc(hashed.s,0),'100%','100%')])
    v.update(many_s=number(count-single_s),many_n=number(hashed.n-single_n),
             many=number(round(D(hashed.s)/BTC)-single_btc),
             many_s_pct=pct(count-single_s,count,1),many_n_pct=pct(hashed.n-single_n,hashed.n,1),
             many_pct=pct(hashed.s-single_btc*BTC,hashed.s,1),
             reduction=pct(hashed.n-count,hashed.n,1),saved=number(hashed.n-count),
             band_sum=number(sum(x[2] for x in cls_rows)))
    comparisons(v)
    return v


def render(values):
    return (HERE/'check/study.in').read_text(encoding='utf-8').format_map(values)


def main():
    data = results()
    expected = render(data)
    if sys.argv[1:] == ['--print']:
        sys.stdout.write(expected)
        return
    if len(sys.argv) != 1:
        sys.exit('Usage: python3 -I -B verify_readme.py [--print]')
    actual = (HERE/'README.md').read_text(encoding='utf-8')
    if expected != actual:
        sys.stderr.writelines(difflib.unified_diff(expected.splitlines(True),actual.splitlines(True),
                                                   fromfile='computed',tofile='README.md',n=1))
        sys.exit('FAIL  README.md differs')
    print(f"PASS  block {data['block']}, {data['supply_n']} outputs, {data['supply_sat']} satoshis")
    print(f"PASS  classes, routes, publication and creation years, first payment and order")
    print(f"PASS  P2PK years, {data['early_pk_sat']} satoshis in the first three years in both sources")
    print(f"PASS  concentration, P2PK keys and coins per script at the recorded precision")
    print(f"PASS  {data['exposed']} BTC exposed ({data['exposed_pct']}), {data['hit']} BTC in hash matches")
    print(f"PASS  {len(rows('earlier.csv'))} comparisons, earlier figures from the cited posts")
    print(f"PASS  README.md regenerated, {len(expected.splitlines())} lines, no differences")


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        sys.exit(f'FAIL  {error}')
