"""Render only from computed rows + recorded method; no measured rows in the template."""
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
from model import cap, ceil4, shape, pack, MAX, BLOCK

def table(headers, rows):
    def line(row): return '| ' + ' | '.join(map(str,row)) + ' |'
    return '\n'.join([line(headers),line(['---']*len(headers)),*(line(row) for row in rows)])

def comma(x): return f'{int(x):,}'
def triple(x): return f'{Decimal(x):,.3f}' if x != 'NA' else 'n/a'
def short(x):
    x=Decimal(x)
    if x and abs(x) < Decimal('.0001'): return f'{x:.4E}'
    return f'{x:,.4f}'.rstrip('0').rstrip('.')

def costs(r, key, formatter):
    return ' / '.join(formatter(r[key.format(s)]) for s in (5777,548))

def render(rows,meta):
    samples=defaultdict(list)
    lookup={}
    for r in rows:
        samples[r['n']].append(r)
        lookup[r['n'],r['case'],r['approach']]=r
    n=1000
    head=[r for r in samples[n] if r['case']=='combined' and r['approach']!='fixed-standard']
    ref=head[2]
    top=(f"**Combined case, {n:,} starting coins.** {ref['spent']} were spent normally. "
         f"The first archive was forced down. {ref['sites_up']} other copies were available. "
         f"The orphaned tip covered {ref['orphan_block_owners']} original inputs and was re-enrolled. "
         "Direct moves confirmed on time. Helpers delivered after cutoff. Costs are stateless / first-stateful.\n\n")
    top+=table(['Approach','Protected at cutoff','Without owner, by cutoff / eventual',
                'All moves, by cutoff / eventual','Lifetime vB, cohort','vB / starting coin'],
               [(r['approach'],r['protected'],f"{r['helper_deadline']} / {r['helper_eventual']}",
                 f"{r['moved_deadline']} / {r['moved_eventual']}", costs(r,'life{}_vB',comma),
                 costs(r,'life{}_vB_per_start',triple)) for r in head])
    direct=head[0]
    lo=lookup[n,'combined-no-repair','pairs-root']
    lost=lookup[n,'combined-one-site','pairs-root']
    simple=lookup[128,'exactly-one','pairs-root']
    no=lookup[128,'exactly-one','fixed-one']
    top+=(f"\n\n**Simulation.** With exactly one designated withdrawal out of 128, direct and pairs each "
          f"move {simple['moved_eventual']}. The fixed transaction moves {no['moved_eventual']}. "
          f"At N={n:,}, forgoing repair in the combined case leaves {lo['protected']} protected. "
          f"Losing the sole archive leaves {lost['protected']} protected and {lost['helper_eventual']} delivered. "
          f"With repair and the stated independent failure law, expected pair protection is {short(ref['E_protected'])} "
          f"and expected eventual delivery without another owner signature is {short(ref['E_helper_eventual'])}. "
          "Protection is not conditional on having a broadcaster. The fixed row’s zero vB bought no completed move.\n\n")
    early=lookup[n,'baseline','pairs-root']
    ecd=lookup[n,'baseline','direct']
    top+=(f"**Simulation.** In the baseline with {n:,} inputs, using a shared root costs "
          f"{early['life5777_vB']-ecd['life5777_vB']:,} vB more than direct for the cohort with either later signature. "
          f"In the late combined run the root openings alone use {ref['proof_vB']:,} vB. "
          "A public record costs more at enrollment but can cost less over the lifetime when every surviving pair opens late.")
    top+='\n\n**Where the combined-case lifetime vB go.** Sponsor and proof columns are already inside assembly. Orphaned bytes are outside the active bill. Add them once for gross work on both branches.\n\n'
    top+=table(['Approach','Active enrollment','Orphaned enrollment','Re-enrollment (in active)',
                'Assembly incl. sponsor/proofs','Sponsor input+change, marginal vB','Root proofs, vB',
                'Later spends, stateless / stateful'],
               [(r['approach'],comma(r['chain_enroll_vB']),comma(r['orphan_vB']),
                 comma(r['re_enroll_vB']),comma(r['assembly_vB']),
                 short(Decimal(r['sponsor_marginal_WU'])/4),comma(r['proof_vB']),
                 costs(r,'later{}_vB',comma)) for r in head])
    sizes='**Weight of the fixed transaction and direct batches.**\n\n'
    sizes+=table(['Original N','One ALL WU','One ALL vsize','Weight policy','Fits a block<sup>1</sup>',
                  'Optimized direct txs','Direct WU','Direct billed vB','Direct WU/4 per owner'],
                 [(n,comma(shape(n,'direct')[0]),comma(ceil4(shape(n,'direct')[0])),
                   'yes' if shape(n,'direct')[0]<=MAX else 'no','yes' if shape(n,'direct')[0]+4000<=BLOCK else 'no',
                   pack(n,'direct')[0],comma(pack(n,'direct')[1]),comma(pack(n,'direct')[2]),
                   f'{pack(n,"direct")[1]/(4*n):.4f}') for n in samples])
    sizes+=("\n\n<sup>1</sup> [BIP 141](https://bips.dev/141/) limits block weight to "
            "4,000,000 WU. Allow 4,000 WU for coinbase/other overhead in this illustrative otherwise-empty block. "
            "The 400,000 WU per transaction is vnprc’s policy assumption. "
            "A miner could take the middle batch directly. "
            "Removing only the policy limit gives N·u^N expected moved with an available archive, adequate fees and timely execution. "
            "The largest single transaction cannot fit even without the allowance. The separate fixed-standard rows "
            "pre-sign one ALL transaction per optimal standard group (no regrouping after dropout).\n\n")
    sizes+='**Maximum participants with each serialized shape.**\n\n'
    sizes+=table(['Shape','Max owners','WU at maximum','WU with one more'],
                 [(s,cap(s),comma(shape(cap(s),s)[0]),comma(shape(cap(s)+1,s)[0]))
                  for s in ('direct','early','root','record')])
    sizes+='\n\nThe early shape includes sponsorship. Root and record here denote *late* sponsored assembly.'
    cases=[r for r in samples[1000] if r['approach']=='pairs-root']
    grid=('**Scenario inputs and simulated outcomes.** '
          'Copies include unavailable sites. The probability q applies only to the remaining sites. '
          'Fee is in sat/vB at execution. Repair is conditional on a live archive. The single withdrawal is a fixed '
          'case.\n\n')
    grid+=table(['Case','Early p','Copies / forced','q','Pr(any up)','Sites up','Fee','Tip','Helpers',
                 'Sponsor','Spent at N=128 / 1,000 / 10,000'],
                [(r['case'],str(r['spend_p']).replace('exactly-one@index41','one pinned'),
                  f"{r['copies']} / {r['forced_down']}", r['other_site_failure_p'],r['archive_P_up_exact'],
                  r['sites_up'],r['exec_sat_vB'],('repair' if r['repair'] else 'orphan') if r['roll'] else 'kept',
                  'late' if r['late'] else 'timely','yes' if r['sponsor_offered'] else 'no',
                  ' / '.join(str(lookup[n,r['case'],'direct']['spent']) for n in samples)) for r in cases])
    tab=[]; exp=[]
    for n,rr in samples.items():
        tab.append(f'### {n:,} starting coins\n\n'+table(
            ['Case','Approach','P','H<sub>D</sub>','H<sub>∞</sub>','M<sub>D</sub>','M<sub>∞</sub>',
             'Lifetime vB, stateless / stateful','Per start vB','Per moved vB'],
            [(r['case'],r['approach'],r['protected'],r['helper_deadline'],r['helper_eventual'],
              r['moved_deadline'],r['moved_eventual'],costs(r,'life{}_vB',comma),
              costs(r,'life{}_vB_per_start',triple),costs(r,'life{}_vB_per_moved',triple)) for r in rr]))
        exp.append(f'<details><summary>Probability-weighted means, {n:,} original coins</summary>\n\n'
                   +table(['Case','Approach','E[P]','E[H by cutoff]','E[H eventual]','E[M eventual]',
                           'E[lifetime cohort vB], stateless / stateful'],
                          [(r['case'],r['approach'],short(r['E_protected']),short(r['E_helper_deadline']),
                            short(r['E_helper_eventual']),short(r['E_moved_eventual']),
                            costs(r,'E_life{}_vB',short)) for r in rr])+'\n\n</details>')
    notes=('**Fixture fingerprints.** Each entry is SHA-256 over the ordered root list, or over '
           'the length-framed ALL signatures for the literal batch. The last column hashes the list of the '
           'standard group signature hashes. The observed signature-size range is diagnostic. All weights use the same nominal size.\n\n')
    notes+=table(['N','Cohort face value (sat)','Actual pair sig bytes incl. 0x83','Enrollment roots hash',
                  'Literal ALL hash','Standard groups hash'],
                 [(d['n'],comma(d['amount']),f"{d['min_sig']}–{d['max_sig']}",
                   *(f"`{d[k]}`" for k in ('roots','allhash','stdhash'))) for d in meta])
    data=Path(__file__).with_name('study.md').read_text(encoding='utf-8')
    for key,val in {'HEADLINE':top,'SIZES':sizes,'CASES':grid,'ROWS':'\n\n'.join(tab),
                    'EXPECT':'\n\n'.join(exp),'FIXTURES':notes}.items():
        assert data.count('@@'+key+'@@')==1
        data=data.replace('@@'+key+'@@',val)
    return data
