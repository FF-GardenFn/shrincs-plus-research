"""Pin V3's inputs, test the wire on boundary cases, and kernel-check the 2,942-byte arithmetic."""
import argparse, hashlib, json, math, os, re, subprocess, tarfile, tempfile
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from codec import *

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
REV="4696508b6dd813c157c38dd97a28d62d9fdc7551"
PIN="742e33b425fd57f2d8da2b8bc27eadc379471dda83938e78c97416933c5fc182"
IMG=ROOT/"sources/golf-4696508.tar.gz"
N="ShrincsGolfCandidate.V3Window"
T="ShrincsGolfCandidate.CounterRank.Tail"
W=(54,44,66,46)
L=(21,22,20,22)
SUM=(639,534,762,580)
PROB=(12526,20375,16766,14422,28546)
SITE=(256,37,28,18,9)
D=10**9
def sha(b):return hashlib.sha256(b).hexdigest()
def sources():
    assert sha(IMG.read_bytes())==PIN
    with tarfile.open(IMG) as t:
        def source(k):return t.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/V3/{k}.lean").read().decode()
        keys=("Digits","Spec","Requests","Budgets","CompactPrefix","CompactLifetime","VerifyRun","VerifyHt","Compact2943/Counters","Compact2943/Wire","Compact2943/VerifyRole","Compact2943/VerifyTight","Images")
        units={k:source(k) for k in keys}
    for k,q in [("Digits","⟨2, _⟩ => 746"),("Spec","def SIGN_DET_COMPS : Nat := 3412860"),("Spec","def KEYGEN_COMPS : Nat := 391295"),("Budgets","![20375, 16766, 18074, 28546]"),("Budgets","![37, 28, 18, 9]"),("Budgets","none => 12526"),("CompactPrefix","Fintype.card Composition = 969"),("CompactLifetime","![376832, 458752, 425984, 270336]"),("VerifyRun","491 + (htOn answer sig dec.treeIdx.val 4 0 491 rBgs).comps"),("VerifyHt","htL l * (htW l - 1) - htTargetSum l + htH l + 2"),("Compact2943/VerifyRole","v.comps≤2413"),("Compact2943/VerifyTight","c + 1 ≤ 542000")]: assert q in units[k],(k,q)
    return units
def cardinal(l,w,s):
    choose=sum((-1)**i*comb(l,i)*comb(s-i*w+l-1,l-1) for i in range(s//w+1))
    row=[1]+[0]*s
    for _ in range(l):
        nextrow=[];v=0
        for j in range(s+1):
            v+=row[j]-(row[j-w] if j>=w else 0);nextrow.append(v)
        row=nextrow
    assert row[s]==choose
    return choose
def wire_tests():
    high=[(a,b,c,d) for a in range(16) for b in range(16-a) for c in range(16-a-b) for d in range(16-a-b-c)]
    assert sorted(rank(h) for h in high)==list(range(3876))
    assert all(unrank(rank(h))==h for h in high)
    p=bytes((i*19+7)%256 for i in range(PREFIX)); flags=((1<<41)-1,0x923456789ab,(1<<55)-1)
    valid=out=0
    for h in high:
        for top in (0,1):
            cs=(2**25-1,*(8192*(z*n+top*(z-1))+top*8191 for n,z in zip(h,RAD,strict=True)))
            if any(c>=1<<k for c,k in zip(cs,BITS,strict=True)): continue
            long=full(p,flags,cs);short=pack(long)
            assert short is not None and len(short)==2942 and full_parts(long)==(p,flags,cs)
            assert bases(short)==(p,flags,tuple(c-c%w for c,w in zip(cs,WINDOW,strict=True)))
            assert recover(short,lambda i,prev,n: prev==cs[:i] and n==cs[i])==long
            valid+=1
    cs=(7,7,3,3,3);short=pack(full(p,flags,cs));assert short
    for i in range(5):
        visits=[];assert recover(short,lambda j,prev,n: visits.append((j,n)) is None and j!=i and n==cs[j]) is None
        assert len([1 for j,n in visits if j==i])==WINDOW[i]
    many=full_parts(recover(short,lambda i,prev,n: n in (1,cs[i])))[2]
    assert many==(1,1,1,1,1)
    assert pack(full(p,flags,(0,16*RAD[0]*8192,0,0,0))) is None
    # Out-of-range 23-bit counter 2; there are valid colex ranks outside the original field bounds.
    for h in [(0,0,0,15),(0,15,0,0),(0,0,15,0)]:
        mixed=rank(h)*prod(RAD)+prod(RAD)-1
        x=p+join((*flags,0,1023,2047,2047,2047,mixed),SHORT_WIDTH).to_bytes(30,'little')
        if bases(x) is None:out+=1
    assert out>=1
    for bad in (MIX_LIMIT,2**35-1):
        assert bases(p+join((*flags,0,0,0,0,0,bad),SHORT_WIDTH).to_bytes(30,"little")) is None
    return dict(all_simplex_ranks=len(high),valid_boundary_roundtrips=valid,discarded_out_of_range=out,no_hit_cases=5,multiple_hits_choose_first=True)
def compile_mod(lean,d,name,body,checks):
    f=d/(name.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True)
    f.write_text(body+'\nset_option format.width 800\n'+''.join('#print axioms '+N+'.'+k+'\n' for k in checks))
    p=subprocess.run([lean,'-j1','-M540','-R',str(d),'-o',str(f.with_suffix('.olean')),str(f)],env=dict(os.environ,LEAN_PATH=str(d)),text=True,capture_output=True,timeout=38)
    if p.returncode or p.stderr or 'warning:' in p.stdout:raise RuntimeError(name+'\n'+(p.stderr+p.stdout)[:2600])
    out={}
    for k in checks:
        arr=re.findall(re.escape("'"+N+'.'+k+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",p.stdout)
        assert len(arr)==1,(k,p.stdout);v=[a.strip() for a in arr[0].split(',') if a];assert set(v)<={'propext','Quot.sound','Classical.choice'};out[k]=v
    return out
def tails(i,p):
    n=D-p;q=2**192
    # Establish one half-life at a modest power, then use the checked repeat-halves lemma.
    h=math.ceil(math.log(2)/(-math.log1p(-p/D)))
    vals={1:(n*q+D-1)//D}
    lines=[f"  have h1 : Upper {n} {D} {q} 1 {vals[1]} := by unfold Upper; decide"]
    def add(a,b):
        k=a+b;v=(vals[a]*vals[b]+q-1)//q;vals[k]=v
        lines.append(f"  have h{k} : Upper {n} {D} {q} {k} {v} := @upper_add {n} {D} {q} {a} {b} {vals[a]} {vals[b]} {v} (by decide) h{a} h{b} (by decide)")
        return k
    k=1
    while k*2<=h:k=add(k,k)
    for j in reversed(range(k.bit_length()-1)):
        if (h>>j)&1:k=add(k,1<<j)
    assert k==h and 2*vals[h]<=q
    name='site'+str(i)
    body=f"import {T}\nnamespace {N}\nopen ShrincsGolfCandidate.CounterRank\nattribute [local irreducible] Upper\ntheorem {name}_half : 2*{n}^{h}≤{D}^{h} := by\n"+'\n'.join(lines)+f"\n  exact @half_of_upper {n} {D} {q} {h} {vals[h]} (by decide) h{h} (by decide)\n"
    checks=[name+'_half'];ev={}
    for label,cap,exp in [('search',2**BITS[i],(2**BITS[i])//h)]+([('chunk',RAD[i-1]*8192,11)] if i else []):
        rem=cap-h*exp; assert rem>=0
        body+=f"theorem {name}_{label} : PowerClaim {n} {D} {exp} {cap} := @power_claim {n} {D} {h} {name}_half (by decide) {exp} {rem}\n"
        checks.append(name+'_'+label);ev[label]=dict(trials=cap,exponent=exp)
    return body+'end '+N+'\n',checks,ev
def check(lean):
    ver=subprocess.check_output([lean,'--version'],text=True).strip();assert '819816b2' in ver
    upstream=sources();wire=wire_tests();counts=[cardinal(l,w,s) for l,w,s in zip(L,W,SUM,strict=True)]
    assert all(str(c) in upstream['Digits'] for i,c in enumerate(counts) if i!=2)
    facts={};modules={};tdata=[];base=ROOT/'wct42/Tail.lean'
    (ROOT/'.cache').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT/'.cache') as td:
        d=Path(td)
        def build(m,s,ks):
            modules[m]=sha(s.encode());facts.update(compile_mod(lean,d,m,s,ks))
        build(T,base.read_text(),[])
        for i,p in enumerate(PROB):
            body,ks,ev=tails(i,p);build(N+'.Tail'+str(i),body,ks);tdata.append(ev)
        body='import Init.Omega\nnamespace '+N+'\nset_option maxRecDepth 8192\n'
        body+='''def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * falling n k
def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k
def fc (n k : Nat) := falling n k / fact k
def coeff (w n s : Nat) : Int := ((List.range (n+1)).map fun j =>
  if j*w ≤ s then (-1 : Int)^j * (fc n j : Int) * (fc (s-j*w+(n-1)) (n-1) : Int) else 0).sum
'''
        ks=[]
        def th(k,x):nonlocal body;ks.append(k);body+=f"theorem {k} : {x} := by decide\n"
        for i,(w,l,s,c,p) in enumerate(zip(W,L,SUM,counts,PROB[1:],strict=True)):
            th('digits'+str(i),f'coeff {w} {l} {s} = {c}');th('rate'+str(i),f'{p} * 2^128 ≤ {D} * {c}')
        th('mixed_width',f'3876*46*56*65*33 = {MIX_LIMIT} ∧ 2^34 < {MIX_LIMIT} ∧ {MIX_LIMIT} ≤ 2^35')
        th('wire_width','(41+44+55+22+10+11+11+11+35 : Nat)=240 ∧ 2912+240/8=2942')
        th('hash_budget','(491+(21*53-639+9+7)+(22*43-534+10+7)+(20*65-762+9+7)+(22*45-580+9+7) : Nat) =2390 ∧ 2390+7+7+3+3+3=2413 ∧ 4121*2942/5024=2413')
        base_exp=[x['search']['exponent'] for x in tdata]
        th('base_union','+'.join(f'2^({384+s-e})' for s,e in zip(SITE,base_exp,strict=True) if e<=384+s)+' ≤ 2^(384-130)' if all(e<=384+s for s,e in zip(SITE,base_exp,strict=True)) else 'False')
        th('simplex_lifetime','(969*2^37)*2^129 ≤ 2^(16*11) ∧ 2^128*(1+2) ≤ 2^130')
        d0,b=10**11,100000296145
        extras=[]
        for i,p in enumerate(PROB):
            top=(b-d0)*D*1000;den=d0*D-(D-p)*b;z=(top+den-1)//den;extras.append(z)
            th('moment'+str(i),f'{b}*(1000*{D}+{D-p}*{z}) ≤ {d0}*{D}*(1000+{z})')
        th('extra_sign_cost',f'1000*{b}^16 ≤ 1001*{d0}^16')
        th('moment_product','*'.join(str(1000+z) for z in extras)+' * 2^14 * 152 * 1001 ≤ 2^16 * 1000^5 * 100 * 1000')
        build(N+'.Arithmetic',body+'end '+N+'\n',ks)
    return dict(source_revision=REV,archive_sha256=PIN,compiler=ver,command='python3 -B v3window/screen.py --receipt v3window/screen.json',official_checker=False,source_sha256={k:sha(v.encode()) for k,v in upstream.items()},module_sha256=modules,theorems=facts,wire_tests=wire,profile=dict(w=W,chains=L,sums=SUM,window=WINDOW,mixed_radices=RAD),accepted_low128=counts,lower_rates_per_billion=PROB,tails=tdata,moment_extra_per_thousand=extras,sign_det_parent=3412860,sign_delta_allowance=16,core_compression_arithmetic=2390,max_extra_if_final_digest_reused=23,max_total=2413,limit=2413,proposed_bytes=2942,scope='Wire and conditional resource/security arithmetic; no candidate program refinement, full game theorem, cycle or official score is implied.')
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--lean',type=Path,default=ROOT/'.cache/lean-mini/bin/lean');parser.add_argument('--receipt',type=Path)
    a=parser.parse_args();r=check(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(dict(theorems=len(r['theorems']),wire=r['wire_tests'],hash_limit=r['limit'],official_checker=False)))
