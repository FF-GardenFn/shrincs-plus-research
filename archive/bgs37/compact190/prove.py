"""Native Lean receipts for the full wire, codebook recurrence, cap tails and moment arithmetic."""
import argparse, hashlib, json, math, os, re, subprocess, tarfile, tempfile
from fractions import Fraction as F
from pathlib import Path
from design import HERE,ROOT,REV,PIN,ARCHIVE,RAD,LOW,sha,COUNT
from reference import L,W,V
N="ShrincsGolfCandidate.BgsCompact190"
TAIL="ShrincsGolfCandidate.CounterRank.Tail"
Q=2**512
def source(tf,name):
    return tf.extractfile(f"shrincs.golf-{REV}/submission/ShrincsGolfCandidate/Bgs4/{name}.lean").read().decode()
def block(s,name,after):
    begin=s.index("def "+name+" ");end=s.index("\n\n"+after,begin)
    return s[begin:end]+"\n"
def rates():
    n=[sum((-1)**j*math.comb(l,j)*math.comb(v-j*w+l-1,l-1) for j in range(v//w+1))
       for l,w,v in zip(L,W,V,strict=True)]
    for l,w,v,want in zip(L,W,V,n,strict=True):
        row=[1]+[0]*v
        for _ in range(l):
            p=0;nr=[]
            for i in range(v+1):
                p+=row[i]-(row[i-w] if i>=w else 0);nr.append(p)
            row=nr
        assert row[v]==want
    return [(2**155,2254*41056**2*4604**8)]+[(2**128,a) for a in n]
def scaled():
    return """theorem scaled {n d q k u s : Nat} (hq : 0<q)
    (h : Upper n d q k u) (cap : s*u≤q) : s*n^k≤d^k := by
  apply Nat.le_of_mul_le_mul_right (c:=q) _ hq
  calc
    (s*n^k)*q = s*(n^k*q) := Nat.mul_assoc _ _ _
    _ ≤ s*(d^k*u) := Nat.mul_le_mul_left _ h
    _ = d^k*(s*u) := by ac_rfl
    _ ≤ d^k*q := Nat.mul_le_mul_left _ cap
"""
def tail_source(label,den,pass_n,rad):
    n=den-pass_n;cap=rad<<LOW;q=Q
    # Every intermediate is an integer rounded upwards; all inequalities are rechecked by Lean.
    us={1:(n*q+den-1)//den};lines=[f"  have h1 : Upper {n} {den} {q} 1 {us[1]} := by unfold Upper; decide"]
    def add(i,j):
        k=i+j;u=(us[i]*us[j]+q-1)//q;us[k]=u
        lines.append(f"  have h{k} : Upper {n} {den} {q} {k} {u} := @upper_add {n} {den} {q} {i} {j} {us[i]} {us[j]} {u} (by decide) h{i} h{j} (by decide)")
        return k
    k=1
    while 2*k<=cap:k=add(k,k)
    total=k
    for i in reversed(range(k.bit_length()-1)):
        if cap&(1<<i):total=add(total,1<<i)
    assert total==cap
    u=us[cap];power=(q//u).bit_length()-1
    lines.append(f"  exact @scaled {n} {den} {q} {cap} {u} {2**power} (by decide) h{cap} (by decide)")
    body=f"import {N}.Scaled\nnamespace {N}\nopen ShrincsGolfCandidate.CounterRank\nattribute [local irreducible] Upper\nset_option maxRecDepth 8192\ntheorem {label}_tail : {2**power}*{n}^{cap} ≤ {den}^{cap} := by\n"+"\n".join(lines)+"\nend "+N+"\n"
    return body,dict(cap=cap,pass_numerator=pass_n,pass_denominator=den,upper_numerator=u,precision_bits=512,tail_exponent=power)
def compile_one(lean,build,mod,s,checks):
    f=build/(mod.replace(".","/")+".lean");f.parent.mkdir(parents=True,exist_ok=True)
    f.write_text(s+"\nset_option format.width 800\n"+"".join("#print axioms "+N+"."+k+"\n" for k in checks))
    p=subprocess.run([lean,"-j1","-M540","-R",str(build),"-o",str(f.with_suffix(".olean")),str(f)],
         env=dict(os.environ,LEAN_PATH=str(build)),capture_output=True,text=True,timeout=38)
    if p.returncode or p.stderr or "warning:" in p.stdout:raise RuntimeError(mod+"\n"+(p.stderr+p.stdout)[:2800])
    answer={}
    for k in checks:
        pat=re.escape("'"+N+"."+k+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        arr=re.findall(pat,p.stdout);assert len(arr)==1,(k,p.stdout)
        v=[x.strip() for x in arr[0].split(",") if x];assert set(v)<={"propext","Quot.sound","Classical.choice"};answer[k]=v
    return answer
def check(lean):
    version=subprocess.check_output([lean,"--version"],text=True).strip();assert "4.33.1" in version and "819816b2" in version
    assert sha(ARCHIVE.read_bytes())==PIN
    with tarfile.open(ARCHIVE) as t:
        sd={k:source(t,k) for k in ("Codebook","Params","Budgets","Scheme","Security/BlindBound","Machine/Images","Machine/VerifyProof")}
    cb=sd["Codebook"];p=sd["Params"];budget=sd["Budgets"]
    for x in ["def VERIFY_MAX_BLOCKS : Nat := 2446","def SIGN_FIXED_BLOCKS : Nat := 3511612","def BGS_VERIFY_BLOCKS : Nat := 326"]:
        assert x in p
    assert all(f"(posBits := {k})" in budget for k in (37,27,17,8)) and "((2 : ENNReal) ^ 256) * failMass decodeHMsg" in budget
    rs=rates();codes="import Init.Data.List.Lemmas\nnamespace "+N+"\nnoncomputable section\n"+block(cb,"convWinGo","def convWin ")+block(cb,"convWin","def convSpec")+block(cb,"dpWotsFast","private theorem dpWotsFast_eq_iter")
    # One concrete evaluation of the exact promoted recurrence at the changed sum; the three
    # unchanged cardinalities are checked against the source. The general count proof is upstream.
    for l,n in [(0,rs[1][1]),(2,rs[3][1])]:assert f"def N_HT_{l} : Nat := {n}" in cb
    codes+="def limbs : Nat → Nat → List Nat\n  | 0, _ => []\n  | k+1,x => (x % 2^128) :: limbs k (x / 2^128)\n"
    codes+="def row (k : Nat) := limbs 578 (((((2:Nat)^128)^68-1)/(2^128-1))^k % ((2:Nat)^128)^578)\nend\nend "+N+"\n"
    wire=(HERE/"Wire.lean").read_text()
    mods={N+".Wire":(wire,re.findall(r"^theorem (\w+)",wire,re.M)),N+".Codeword":(codes,[])}
    prev="Codeword"
    for k in range(21):
        name="Row"+str(k)
        rsrc=f"import {N}.{prev}\nnamespace {N}\nset_option maxRecDepth 20000\nset_option exponentiation.threshold 640\n"
        if k==0:rsrc+="theorem row0 : dpWotsFast 68 577 0 = row 0 := rfl\n"
        else:
            rsrc+=f"private theorem step{k} : convWin 68 577 (row {k-1}) = row {k} := rfl\n"
            rsrc+=f"theorem row{k} : dpWotsFast 68 577 {k} = row {k} := (congrArg (convWin 68 577) row{k-1}).trans step{k}\n"
        mods[N+"."+name]=(rsrc+"end "+N+"\n",[]);prev=name
    rsrc=f"import {N}.Row20\nnamespace {N}\nset_option maxRecDepth 20000\nset_option exponentiation.threshold 640\ntheorem top_count : (dpWotsFast 68 577 20).getD 577 0 = {rs[-1][1]} := by rw [row20]; rfl\nend {N}\n"
    mods[N+".TopCount"]=(rsrc,["top_count"])
    mods[TAIL]=((ROOT/"wct43/Tail.lean").read_text(),[])
    mods[N+".Scaled"]=("import "+TAIL+"\nnamespace "+N+"\nopen ShrincsGolfCandidate.CounterRank\n"+scaled()+"end "+N+"\n",["scaled"])
    data={};mom=[];bodies={};keys=("message","lower","middle","third","top")
    for label,(d,pn),r in zip(keys,rs,RAD,strict=True):
        if (d,pn,r) in bodies:
            # The two equal lower layers reuse one actual Lean theorem.
            alias,stats=bodies[d,pn,r];data[label]=dict(stats,checked_by=alias+"_tail")
        else:
            s,stats=tail_source(label,d,pn,r);mods[N+"."+label.capitalize()+"Tail"]=(s,[label+"_tail"])
            data[label]=dict(stats,checked_by=label+"_tail");bodies[d,pn,r]=label,stats
        f=F(1000003,1000000)*pn/(d-F(1000003,1000000)*(d-pn));assert f>1;mom.append(f)
    ns=[data[k]["tail_exponent"]-bits for k,bits in zip(keys,(256,37,27,17,8),strict=True)]
    common=max(ns);lhs="+".join("2^"+str(common-x) for x in ns)
    caps=[F(61,50),F(114,100),F(114,100),F(1131,1000),F(1096,1000)]
    assert all(x<=y for x,y in zip(mom,caps,strict=True)) and math.prod(caps)*F(101,100)<=2
    s="namespace "+N+"\n"
    s+=f"theorem all_sites_union : {lhs} ≤ (2:Nat)^({common}-131) := by decide\n"
    for key,(den,pn),f in zip(keys,rs,caps,strict=True):
        a,b=f.numerator,f.denominator
        s+=f"theorem {key}_moment : 1000003*(({den}-{pn})*{a}+{pn}*{b}) ≤ 1000000*{den}*{a} := by decide\n"
    s+="theorem moment_product : 101*61*114*114*1131*1096 ≤ 2*100*50*100*100*1000*1000 ∧ 1600*3511612 ≤ 1501*3744996 ∧ 2*100^100 ≤ (101:Nat)^100 := by decide\n"
    s+="theorem verifier_resources : 1+326+(1+444+6+10)+(1+444+6+10)+(1+588+6+9)+(1+577+6+8)=2445 ∧ 4121*2981/5024=2445 ∧ (4121*2980/5024:Nat)=2444 ∧ 200*2981=596200 := by decide\n"
    s+="theorem counter_bits : 31*9*9*8*6=120528 ∧ (120528:Nat)≤2^17 ∧ 5*19+17=14*8 ∧ 2967+14=2981 := by decide\n"
    s+="end "+N+"\n";mods[N+".Numbers"]=(s,re.findall(r"^theorem (\w+)",s,re.M))
    facts={};hashes={}
    with tempfile.TemporaryDirectory(dir=ROOT/".cache") as td:
        build=Path(td)
        for mod,(s,checks) in mods.items():
            facts.update(compile_one(lean,build,mod,s,checks));hashes[mod]=sha(s.encode())
    return dict(official_checker=False,source_revision=REV,archive_sha256=PIN,compiler=version,
        command="python3 -B bgs37/compact190/prove.py --receipt bgs37/compact190/kernel.json",
        source_sha256=hashes,parent_modules_sha256={k:sha(v.encode()) for k,v in sd.items()},theorems=facts,tail_rows=data,
        site_bits=[256,37,27,17,8],conditional_union_at_most="2^-131",fixed_sign_compressions=3511612,
        moment_factors=[str(x) for x in mom],upper_product_including_fixed_fraction=str(math.prod(caps)*F(101,100)),
        scope="Full-width wire bijection on the accepted subset; the actual upstream dynamic program evaluated at sum 577; deterministic upper bounds on the fixed-frame failure powers, union and moment. Identifying these with the candidate's all-message probability, strong game and machine semantics requires further theorems.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,default=ROOT/".cache/lean-mini/bin/lean");p.add_argument("--receipt",type=Path)
    a=p.parse_args();r=check(str(a.lean.resolve()))
    if a.receipt:a.receipt.write_text(json.dumps(r,indent=2)+"\n")
    print(json.dumps(dict(theorems=len(r["theorems"]),union=r["conditional_union_at_most"],official_checker=False)))
