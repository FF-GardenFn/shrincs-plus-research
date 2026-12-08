"""Native Lean checks: no finite enumeration substitutes for the seed-coordinate inverse."""
import argparse,hashlib,json,math,os,re,subprocess,sys,tempfile
from pathlib import Path
from fractions import Fraction
from seedwire import *
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'v3window'))
import screen as parent
sys.path.pop(0)
NS='ShrincsGolfCandidate.SeedStream'
T=parent.T
Q=1<<192
D=10**9
def sha(b):return hashlib.sha256(b).hexdigest()
def upper(n,d,power):
    """Produce an exact 192-bit upper bound via a small addition chain."""
    vals={1:(n*Q+d-1)//d}
    lines=[f'  have h1 : Upper {n} {d} {Q} 1 {vals[1]} := by unfold Upper; decide']
    def add(a,b):
        k=a+b;v=(vals[a]*vals[b]+Q-1)//Q; vals[k]=v
        lines.append(f'  have h{k} : Upper {n} {d} {Q} {k} {v} := @upper_add {n} {d} {Q} {a} {b} {vals[a]} {vals[b]} {v} (by decide) h{a} h{b} (by decide)')
        return k
    k=1
    while 2*k<=power:k=add(k,k)
    for j in reversed(range(k.bit_length()-1)):
        if power>>j&1:k=add(k,1<<j)
    assert k==power
    return '\n'.join(lines),vals[k]

def run(lean):
    compiler=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in compiler
    parent.sources()
    data={};facts={};mods={}
    pre=f'import {T}\nopen ShrincsGolfCandidate.CounterRank\nnamespace {NS}\nattribute [local irreducible] Upper\n'
    suffix='\nend '+NS+'\n'
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        root=Path(td)
        def build(m,body,names):
            src=root/(m.replace('.','/')+'.lean');src.parent.mkdir(parents=True,exist_ok=True)
            src.write_text(body+'\nset_option format.width 800\n'+''.join('#print axioms '+NS+'.'+k+'\n' for k in names))
            cmd=[lean,'-j1','-M540','-R',str(root),'-o',str(src.with_suffix('.olean')),str(src)]
            p=subprocess.run(cmd,env=dict(os.environ,LEAN_PATH=str(root)),capture_output=True,text=True,timeout=38)
            if p.returncode or p.stderr or 'warning:' in p.stdout:raise ValueError(m+'\n'+(p.stdout+p.stderr)[-3500:])
            mods[m]=sha(src.read_bytes())
            for k in names:
                a=re.findall(re.escape("'"+NS+'.'+k+"'")+r' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',p.stdout); assert len(a)==1
                a=[v.strip() for v in a[0].split(',') if v];assert set(a)<={'propext','Classical.choice','Quot.sound'};facts[k]=a
        build(T,(ROOT/'wct42/Tail.lean').read_text(),[])
        b=(HERE/'SeedSlices.lean').read_text();build(NS+'.Slices',b,re.findall(r'^theorem (\w+)',b,re.M))
        ev=[]
        for i,p in enumerate(PROB):
            h=math.ceil(math.log(.5)/math.log1p(-p/D));s,u=upper(D-p,D,h);tag=f'site{i}'
            body=pre+f'theorem {tag}_half : 2*{D-p}^{h}≤{D}^{h} := by\n'+s+f'\n  exact @half_of_upper {D-p} {D} {Q} {h} {u} (by decide) h{h} (by decide)\n'
            widths=[('lifetime',FG*13,388)] if i==0 else [('cap',13*((1<<BITS[i])//13),13*((1<<BITS[i])//13)//h),('chunk',13*RAD[i-1],3)]
            for name,cap,e in widths:
                assert cap>=h*e
                body+=f'theorem {tag}_{name} : PowerClaim {D-p} {D} {e} {cap} := @power_claim {D-p} {D} {h} {tag}_half (by decide) {e} {cap-h*e}\n'
            build(NS+'.Tail'+str(i),body+suffix,[tag+'_half',*(tag+'_'+a for a,_,_ in widths)])
            ev.append(dict(half_life=h,bounds=widths))
        data['conditional_tail_powers']=ev
        den=10**11;num=100000296145;det=3440204;budget=3744996
        up=[]
        for name,n,d,k in [('det',num,den,det),('budget',den,num,budget)]:
            s,u=upper(n,d,k);up.append(u)
            body=pre+f'theorem {name}_power : Upper {n} {d} {Q} {k} {u} := by\n'+s+f'\n  exact h{k}\n'
            build(NS+'.Moment'+name,body+suffix,[name+'_power'])
        fs=[Fraction(num*p,den*D-(D-p)*num) for p in PROB]
        assert all(x>1 for x in fs)
        prod=math.prod(fs);data['sign_moment_upper']={'numerator':str(up[0]*prod.numerator),'denominator':str(Q*prod.denominator),'upper_decimal_for_display':float(up[0]*prod/Q),'limit':65536}
        body='import Init.Omega\nnamespace '+NS+'\nset_option maxRecDepth 8192\n'+'''def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * falling n k
def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k
def fc (n k : Nat) := falling n k / fact k
def coeff (w n s : Nat) : Int := ((List.range (n+1)).map fun j =>
  if j*w ≤ s then (-1 : Int)^j * (fc n j : Int) * (fc (s-j*w+n-1) (n-1) : Int) else 0).sum
'''
        ks=[]
        def th(k,claim):
            nonlocal body
            body+=f'theorem {k} : {claim} := by decide\n';ks.append(k)
        counts=[]
        for i,(l,w,s,p) in enumerate(zip(L,W,SUM,PROB[1:],strict=True)):
            c=parent.cardinal(l,w,s);counts.append(c)
            th('digits'+str(i),f'coeff {w} {l} {s} = {c} ∧ {p}*2^128 ≤ {D}*{c} ∧ {w}^{(l+1)//2} < 2^64')
        data['accepted_low_128']=counts
        for i,(p,z) in enumerate(zip(PROB,fs,strict=True)):
            th('geometric'+str(i),f'{num}*({D}*{z.denominator}+{D-p}*({z.numerator}-{z.denominator})) = {den}*{D}*{z.numerator}')
        th('moment_product',f'{up[0]}*{prod.numerator} ≤ 2^16*{Q}*{prod.denominator}')
        th('budget_scaling',f'2^16*{up[1]} ≤ {Q}')
        th('prefix_and_lanes',f'2912+(41+44+55+47+45)/8=2941 ∧ {A_LIMIT}≤2^47 ∧ {B_LIMIT}≤2^45 ∧ {COUNT}=64*63*62*61/24')
        th('resource','491+(457+406+531+402)+(9+10+9+9)+4*7+5*12=2412 ∧ 4121*2941/5024=2412 ∧ 200*2941=588200')
        th('private_blocks','16*(64-33)+6*64*(64-33)+64*(32-17)=13360 ∧ 512*(21-11)+1024*(22-12)+512*(20-11)+384*(22-12)=23808')
        th('deterministic','759552+(512*(21*56+7)-1)+(1024*(22*45+7)-1)+(512*(20*68+7)-1)+(384*(22*46+7)-1)-37168=3440204 ∧ 391295-384*10=387455')
        # Use one denominator 2^384 to add the FTS, four caps, and 61-chunk simplex terms.
        exps=[ev[i]['bounds'][0][2] for i in range(1,5)]
        rat=' + '.join(['2^(384+256-388)',*(f'2^(384+{sites}-{e})' for sites,e in zip((37,28,18,9),exps,strict=True)),'41664*2^(384+37-183)'])
        th('union_failure',f'64*63*62/6=41664 ∧ {rat} ≤ 2^(384-128)')
        build(NS+'.Arithmetic',body+suffix,ks)
    return dict(command='python3 -B seedstream/prove.py --receipt seedstream/proof.json',compiler=compiler,parent_revision=parent.REV,parent_archive_sha256=parent.PIN,source_sha256={p:sha((ROOT/p).read_bytes()) for p in ['seedstream/prove.py','seedstream/SeedSlices.lean','seedstream/seedwire.py','v3window/screen.py','wct42/Tail.lean']},generated_module_sha256=mods,theorems=facts,profile=dict(bases=W,chains=L,targets=SUM,rates_per_billion=PROB,windows=WINDOW,radices=RAD,fts_groups=FG),**data,official_checker=False,scope='Integer bounds plus seed-bit recombination. No probability transfer, resource refinement of a machine, or full-game certificate.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path);p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean')
    a=p.parse_args();r=run(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(len(r['theorems']),'kernel declarations; moment upper',r['sign_moment_upper']['upper_decimal_for_display'])
