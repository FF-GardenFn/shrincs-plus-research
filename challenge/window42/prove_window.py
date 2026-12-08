"""Small pinned Lean checks; all reductions happen in the kernel, one module at a time."""
import argparse,json,os,re,subprocess,sys,tarfile
from pathlib import Path
from fractions import Fraction as F
from codec import HERE,ROOT,V,LEGACY_H,RAD
from arithmetic import run as audit
from images import AR,PIN,sha
sys.path.append(str(ROOT/'wct'));from source import get,decl
N='ShrincsGolfCandidate.Window42';O='ShrincsGolfCandidate.CounterRank';U='ShrincsGolfCandidate.Wct5'
def numbers():
    r=audit();p=[F(82076**5,2**99),F(r['HT_accepted_128bit_words'],2**128)];M=[702*65536,10000000];P=640;q=2**P
    clauses=['import '+O+'.Tail','import '+N+'.CodebookCheck','namespace '+N+'.Numbers','open '+O,'set_option maxRecDepth 8192','set_option exponentiation.threshold 1024','attribute [local irreducible] Upper']
    for label,x,m,want in zip(['fts','ht'],p,M,r['tail_upper_numerators'],strict=True):
        n,d=x.denominator-x.numerator,x.denominator;earlier={1:(n*q+d-1)//d};h=1
        rows=[f'  have h1 : Upper {n} {d} {q} 1 {earlier[1]} := by unfold Upper; decide']
        def add(a,b):
            k=a+b;v=(earlier[a]*earlier[b]+q-1)//q
            if k not in earlier:
                rows.append(f'  have h{k} : Upper {n} {d} {q} {k} {v} := @upper_add {n} {d} {q} {a} {b} {earlier[a]} {earlier[b]} {v} (by decide) h{a} h{b} (by decide)');earlier[k]=v
            return k
        for bit in bin(m)[3:]:
            h=add(h,h)
            if bit=='1':h=add(h,1)
        assert h==m
        # Upper endpoint from this addition chain can exceed a binary right-to-left estimate by a few units.
        clauses.append(f'def {label}Bound : Nat := {earlier[m]}')
        clauses.append(f'theorem {label}_power : Upper {n} {d} {q} {m} {label}Bound := by\n'+'\n'.join(rows)+f'\n  exact h{m}')
    clauses+=['theorem union_tail : 2^256*ftsBound+(2^42+2^33+2^24+2^16+2^8)*htBound ≤ (2:Nat)^(640-132) := by decide',
              'theorem fixed_fifth : 5*16*2987257 ≤ 64*3744996 := by decide',
              'theorem verify_budget : 2785+6*7=2827 ∧ 5024*2827≤4121*3450 ∧ 3450*200=690000 := by decide',
              'theorem dimensions : 702*153^5<2^46 ∧ 2^45<702*153^5 ∧ 27476+46+6*13=8*3450 := by decide',
              'theorem security_payback (Q : Nat) (keygen : 367871 ≤ 6*Q) : 19*(Q+2785)≤20*Q := by omega']
    for name,x,ff in zip(['fts','ht'],p,r['mgf_trial_factors'],strict=True):
        factor=F(ff);n,d=x.numerator,x.denominator;a,b=factor.numerator,factor.denominator
        clauses.append(f'theorem {name}_mgf_step : 1000003*(({d}-{n})*{a}+{n}*{b}) ≤ 1000000*{d}*{a} := by decide')
    f,h=[F(x)for x in r['mgf_trial_factors']]
    clauses.append(f'theorem mgf_product : ({f.numerator}*{h.numerator}^5)^5 ≤ (2:Nat)^16*({f.denominator}*{h.denominator}^5)^5 := by decide')
    clauses+=['end '+N+'.Numbers'];return '\n\n'.join(clauses)+'\n'
def combinatorial():
    with tarfile.open(AR)as t:
        code=get(t,'Wct5/Codebook.lean').decode();occ=get(t,'Wct5/Security/WctOccupancy.lean').decode()
    body=['import Init','namespace '+N+'.CodebookCheck','set_option maxRecDepth 32768','set_option maxHeartbeats 4000000','def HT_V : Nat := 495']
    for name in ['convWinGo','convWin','dpWotsFast']:body.append(decl(code,name))
    for name in ['addAt','stepWctPolyAux','stepWctPoly','scaledQuarterSum']:body.append(decl(occ,name))
    r=audit();n=r['HT_accepted_128bit_words'];coef=r['coverage_falling_coefficients']
    body.extend(['def wctFive : List Nat := '+'stepWctPoly ('*5+'[1]'+')'*5,
                 'theorem wct_poly_coefficients : wctFive=['+', '.join(map(str,coef))+'] := rfl',
                 'theorem sharp_occupancy : 5*scaledQuarterSum 0 wctFive ≤ 4*(3*2^26)^5 := by decide',
                 'private def row0 := 1 :: List.replicate HT_V 0','private theorem layer0 : dpWotsFast 0=row0 := rfl'])
    row=[1]+[0]*495
    for j in range(1,21):
        acc=0;nxt=[]
        for i in range(496):
            acc+=row[i]-(row[i-72] if i>=72 else 0);nxt.append(acc)
        row=nxt;body.append(f'private def row{j} : List Nat := ['+', '.join(map(str,row))+']')
        body.append(f'private theorem layer{j} : dpWotsFast {j}=row{j} := by change convWin 72 HT_V (dpWotsFast {j-1})=row{j}; rw [layer{j-1}]; rfl')
    body.extend([f'theorem changed_codebook : (dpWotsFast 20).getD HT_V 0 = {n} := by rw [layer20]; rfl','end '+N+'.CodebookCheck'])
    return '\n\n'.join(body)+'\n'
def prove(lean):
    assert sha(AR.read_bytes())==PIN
    cache=ROOT/'.cache/window42-lean';cache.mkdir(exist_ok=True);env=dict(os.environ,LEAN_PATH=str(cache))
    version=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in version
    hashes={};facts={}
    def comp(mod,s,names=(),namespace=None):
        f=cache/(mod.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True);hashes[mod]=sha(s.encode())
        t='\nset_option format.width 450\n'+''.join('#print axioms '+(namespace or N)+'.'+x+'\n'for x in names);f.write_text(s+t)
        v=subprocess.run([lean,'-j1','-M520','-R',str(cache),'-o',str(f.with_suffix('.olean')),str(f)],env=env,capture_output=True,text=True,timeout=45)
        if v.returncode or v.stderr or 'warning:'in v.stdout:raise RuntimeError((v.stdout+v.stderr)[:4500])
        for x in names:
            k=(namespace or N)+'.'+x;line=next(l for l in v.stdout.splitlines()if "'"+k+"'"in l)
            ax=line.split('axioms: [',1)[1][:-1].split(', ')if 'axioms: ['in line else []
            assert set(ax)<={'propext','Quot.sound','Classical.choice'};facts[k]=ax
    for n in ['Rank','Tail']:comp(O+'.'+n,(ROOT/'wct42'/(n+'.lean')).read_text())
    comp(N+'.First',(ROOT/'packed/FirstSuccess.lean').read_text().split('#print axioms')[0].removeprefix('prelude\n'))
    for m in ('Wire','Recovery'):
        s=(HERE/(m+'.lean')).read_text();comp(N+'.'+m,s,re.findall(r'^theorem (\w+)',s,re.M),N)
    core,raw=combinatorial().split('private def row0',1);C=N+'.CodebookCheck';prev=N+'.Codebase'
    comp(prev,core+'end '+C+'\n',re.findall(r'^theorem (\w+)',core,re.M),C)
    row_src,final=('private def row0'+raw).split('theorem changed_codebook',1)
    chunks=re.split(r'(?=private def row\d+ :?)',row_src)
    for j,data in enumerate(x for x in chunks if x.strip()):
        name=N+'.CodeRow'+str(j)
        body='import '+prev+'\nnamespace '+C+'\nset_option maxRecDepth 8192\nset_option maxHeartbeats 1000000\n'+data.replace('private def ','def ').replace('private theorem ','theorem ')+'end '+C+'\n'
        comp(name,body,[],C);prev=name
    comp(C,'import '+prev+'\nnamespace '+C+'\nset_option maxRecDepth 8192\ntheorem changed_codebook'+final,['changed_codebook'],C)
    s=numbers();comp(N+'.Numbers',s,re.findall(r'^theorem (\w+)',s,re.M),N+'.Numbers')
    return {'compiler':version,'official_checker':False,'archive_sha256':PIN,'modules_sha256':hashes,'theorems':facts,'scope':'Actual 27,600-bit compact wire plus six recovered residues, restore/encode roundtrips and no alias. Global first successes inside each aligned window for a stateful sequence of public predicates. Changed codebook cardinal integer from the parent sliding-window recurrence; sharpened coverage from the original falling-polynomial recurrence; exact dyadic all-message union bound and integer MGF, payback and resource inequalities. No assertion of full VCVio or executable refinement here.'}
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');a.add_argument('--receipt',type=Path);v=a.parse_args();r=prove(str(v.lean.resolve()))
    if v.receipt:v.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'native_facts':len(r['theorems']),'official_checker':False}))
