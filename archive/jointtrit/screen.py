"""Exact public-parameter screen, joint witness arithmetic and reversible wire checks."""
import argparse,hashlib,json,math,os,random,re,subprocess,sys,tarfile,tempfile
from fractions import Fraction
from pathlib import Path
from wire import *
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'seedstream'))
from prove import upper,Q,T
sys.path.pop(0)
sys.path.insert(0,str(ROOT/'v3window'))
from screen import cardinal
sys.path.pop(0)
NS='ShrincsGolfCandidate.JointTrit'
P=(8557,28166,22355,21767,32489);D=10**9
def sha(b):return hashlib.sha256(b).hexdigest()
def wire_tests():
    rng=random.Random(2692934);p=rng.randbytes(PREFIX);good=bad=0
    def verify(z,gs):
        nonlocal good,bad
        ex=parent(p,z,gs);sig=pack(ex)
        if code(gs) is None:assert sig is None;bad+=1;return
        assert len(sig)==2934 and expand(sig)==ex and pack(expand(sig))==sig and decode_code(code(gs))==gs
        good+=1
    for r in [0,1,635375,*[rng.randrange(635376) for _ in range(600)]]:
        h=unrank(r);s=sum(h)
        for top in (0,1):
            gs=[h[i]*rad+top*(rad-1) for i,rad in enumerate(R)]
            if any(g>=1<<(b-3) for g,b in zip(gs,RAW_BITS[1:],strict=True)):continue
            for f in [0,FCAP[s]-1,FCAP[s]]:
                if f<1<<22:verify(top*(TRIT-1),(f,*gs))
    for g in [0,1,10**20,LIMIT-1]:
        short=scatter(p,0)+(g<<82).to_bytes(22,'little');ex=expand(short)
        if ex:assert pack(ex)==short
    z=TRIT;assert expand(scatter(p,z)+((z>>140)).to_bytes(22,'little')) is None
    assert expand(scatter(p,0)+(LIMIT<<82).to_bytes(22,'little')) is None and expand(bytes(2935)) is None
    assert all(code((0,61*v if i==0 else 0,61*v if i==1 else 0,61*v if i==2 else 0,61*v if i==3 else 0)) is None for i,v in enumerate(R))
    return dict(valid_boundary_signatures=good,withheld_or_rejected_cases=bad,spare_rank_and_trit_reject=True)
def evaluate(lean):
    compiler=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in compiler
    lock=json.loads((ROOT/'sources/PROMOTION-2935-269.json').read_text());ar=ROOT/'sources'/lock['archive'];assert sha(ar.read_bytes())==lock['archive_sha256']
    with tarfile.open(ar) as t:
        def source(name):return t.extractfile(next(m for m in t if m.name.endswith('/V3/'+name+'.lean'))).read()
        units={name:source(name) for name in ('BgsCode','Digits','Spec','Budgets','BgsOccupancy','VerifyRun','SecFinishTransfer','Security')}
    for m,token in [('BgsCode','BGS_DELTA : Nat := 103840'),('Digits','WOTS_TRIT1_COUNT : Nat := (2 ^ 128 - 1) / 3'),('Spec','SIGN_DET_COMPS : Nat := 3401084'),('Budgets','none => 8557'),('Budgets','![37, 28, 18, 9]'),('Budgets','private def wotsFor'),('Budgets','private theorem wots_product_moment')]:
        assert token.encode() in units[m],(m,token)
    tests=wire_tests();facts={};mods={};counts=[];halves=[];exps=[];rates=[];n2=2**128
    pre=f'import {T}\nopen ShrincsGolfCandidate.CounterRank\nnamespace {NS}\nattribute [local irreducible] Upper\n'
    end='end '+NS+'\n'
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td)
        def module(name,body):
            ks=re.findall(r'^theorem (\w+)',body,re.M) if name.startswith(NS) else []
            src=d/(name.replace('.','/')+'.lean');src.parent.mkdir(parents=True,exist_ok=True)
            src.write_text(body+'\nset_option format.width 800\n'+''.join('#print axioms '+NS+'.'+k+'\n' for k in ks))
            p=subprocess.run([lean,'-j1','-M540','-R',str(d),'-o',str(src.with_suffix('.olean')),str(src)],env=dict(os.environ,LEAN_PATH=str(d)),text=True,capture_output=True,timeout=38)
            if p.returncode or p.stderr or 'warning:' in p.stdout:raise ValueError(name+'\n'+(p.stdout+p.stderr)[:3200])
            mods[name]=sha(src.read_bytes())
            for k in ks:
                a=re.findall(re.escape("'"+NS+'.'+k+"'")+r' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',p.stdout);assert len(a)==1
                facts[k]=[u.strip() for u in a[0].split(',') if u];assert set(facts[k])<={'propext','Quot.sound','Classical.choice'}
        module(T,(ROOT/'wct42/Tail.lean').read_text())
        for i,p in enumerate(P):
            h=math.ceil(math.log(.5)/math.log1p(-p/D));halves.append(h);s,u=upper(D-p,D,h);k=f'site{i}'
            b=pre+f'theorem {k}_half : 2*{D-p}^{h} ≤ {D}^{h} := by\n'+s+f'\n  exact @half_of_upper {D-p} {D} {Q} {h} {u} (by decide) h{h} (by decide)\n'
            cap=2**RAW_BITS[i];e=cap//h;exps.append(e)
            for name,n,v in [('cap',cap,e),('unit',8*((FR,*R)[i]),3)]:
                assert n>=h*v
                b+=f'theorem {k}_{name} : PowerClaim {D-p} {D} {v} {n} := @power_claim {D-p} {D} {h} {k}_half (by decide) {v} {n-h*v}\n'
            module(NS+'.Site'+str(i),b+end)
        num,den,det,budget=100000296145,10**11,3433852,3744996;ups=[]
        for label,n,d0,pow_ in [('det',num,den,det),('budget',den,num,budget)]:
            lines,u=upper(n,d0,pow_);ups.append(u);module(NS+'.Scale'+label,pre+f'theorem {label}_scale : Upper {n} {d0} {Q} {pow_} {u} := by\n'+lines+f'\n  exact h{pow_}\n'+end)
        b='import Init.Omega\nnamespace '+NS+'\nset_option maxRecDepth 8192\n'+'''def fall (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => (n-k)*fall n k
def fac : Nat → Nat
 | 0 => 1
 | k+1 => (k+1)*fac k
def choose (n k : Nat) := fall n k/fac k
def coeff (w l s : Nat) : Int := ((List.range (l+1)).map fun j =>
 if j*w≤s then (-1 : Int)^j * (choose l j : Int) * (choose (s-j*w+l-1) (l-1) : Int) else 0).sum
def cells : Nat := ((List.range 61).map fun s => choose (s+3) 3 * min (2^22) (30377*(148-s))).sum
'''
        def th(k,claim):
            nonlocal b
            b+=f'theorem {k} : {claim} := by decide\n'
        for i,(l,w,s,p) in enumerate(zip(L,W,TARGET,P[1:],strict=True)):
            c=cardinal(l,w,s);counts.append(c)
            th('layer'+str(i),f'coeff {w} {l} {s}={c} ∧ {D}*(4*{c}*((2^128-1)/3)) ≥ {p}*2^256 ∧ 4*{w}^{l//2} ≤ 2^64 ∧ {w}^{l-l//2} ≤ 2^64')
        th('counter_domain',f'cells={BEFORE[-1]} ∧ cells*9229*11628*11942*8001={LIMIT} ∧ 2^93 < {LIMIT} ∧ {LIMIT}≤2^94')
        th('wire','2^221 < 3^140 ∧ 3^140 ≤ 2^222 ∧ 2912+(222-140+94)/8=2934')
        th('witnesses','choose 64 3=41664 ∧ choose 64 4=635376 ∧ 3*61=183 ∧ 3*148=444')
        # 2^384 is a common denominator; all reduced exponents fit the kernel literal threshold.
        terms=[f'2^({384+z-e})' for z,e in zip((256,37,28,18,9),exps,strict=True)]
        terms+=['41664*2^(384+37-183)','635376*2^(384+256+37-444)']
        th('all_message_fractions','+'.join(terms)+' ≤ 2^256')
        th('cost','491+464+412+536+403+37+4*7+5*7=2406 ∧ 4121*2934/5024=2406 ∧ 200*2934=586800')
        th('det_count','759552+(512*(21*55+7)-1)+(1024*(22*44+7)-1)+(512*(20*67+7)-1)+(384*(22*46+7)-1)=3433852 ∧ 391295≤395263')
        for i,p in enumerate(P):
            z=Fraction(num*p,den*D-(D-p)*num);assert z>1;rates.append(z)
            th('geometric'+str(i),f'{num}*({D}*{z.denominator}+{D-p}*({z.numerator}-{z.denominator}))={den}*{D}*{z.numerator}')
        pr=prod(rates);upperM=Fraction(ups[0],Q)*pr;assert upperM<65536
        th('moment',f'{ups[0]}*{pr.numerator}≤2^16*{Q}*{pr.denominator} ∧ 2^16*{ups[1]}≤{Q}')
        module(NS+'.Counts',b+end)
    failure=sum((Fraction(2)**(z-e) for z,e in zip((256,37,28,18,9),exps,strict=True)),Fraction(0))+41664*Fraction(2)**(37-183)+635376*Fraction(2)**(256+37-444)
    return dict(command='python3 -B jointtrit/screen.py --receipt jointtrit/screen.json',compiler=compiler,official_checker=False,source_revision=lock['promoted'],archive_sha256=lock['archive_sha256'],source_digests={k:sha(v) for k,v in units.items()},local_digest={p:sha((ROOT/p).read_bytes()) for p in ['jointtrit/screen.py','jointtrit/wire.py','seedstream/prove.py','seedstream/seedwire.py','v3window/screen.py','wct42/Tail.lean']},module_digest=mods,theorems=facts,counter_cells=LIMIT,trit_cells=TRIT,digit_counts=counts,half_lives=halves,cap_exponents=exps,wire_tests=tests,moment_upper=[str(upperM.numerator),str(upperM.denominator)],moment_display=float(upperM),conditional_failure_in_units_of_2_to_minus_128=float(failure*2**128),scope='Wire, acceptance counts and exact conditional arithmetic. No full shared-oracle/game theorem, machine certificate, or official score.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');p.add_argument('--receipt',type=Path);a=p.parse_args()
    r=evaluate(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(len(r['theorems']),'theorems; conditional moment',r['moment_display'],'failure / 2^-128',r['conditional_failure_in_units_of_2_to_minus_128'])
