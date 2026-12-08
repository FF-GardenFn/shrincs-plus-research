"""Exact separate gate for one fewer early WOTS chain step, not a signing implementation."""
import argparse
import json
import tarfile
from fractions import Fraction
from hashlib import sha256
from math import prod
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def digits(n,w,target):
    # Coefficients by digit sum and by whether the special digit has already been used.
    v=[[0]*(target+1) for _ in range(2)];v[0][0]=1
    for _ in range(n):
        new=[[0]*(target+1) for _ in range(2)]
        for used in range(2):
            for d in range(w):
                hit=used+int(d==w-2)
                if hit<2:
                    for s in range(target-d+1):new[hit][s+d]+=v[used][s]
        v=new
    return v[0][target]+v[1][target]

def check():
    lock=json.loads((ROOT/"sources/PROMOTION-2888-370.json").read_bytes());arc=ROOT/"sources"/lock["archive"]
    assert sha256(arc.read_bytes()).hexdigest()==lock["archive_sha256"]
    files={}
    with tarfile.open(arc) as a:
        for f in ("Params","Codebook","Scheme","SchemeCodec","Machine/VerifyProof"):
            raw=a.extractfile(f"shrincs.golf-{lock['promoted']}/submission/ShrincsGolfCandidate/Bgs4/{f}.lean").read()
            files[f]=sha256(raw).hexdigest()
            if f=="Params":
                for mark in ("VERIFY_MAX_BLOCKS : Nat := 2367","SMALL_BITS     : Nat := 1184","BIT_PAD        : Nat := 23103","| 0 => 756428","| 1 => 790811"):
                    assert mark.encode() in raw
            if f=="Machine/VerifyProof":assert b"def VERIFY_CYCLES_MAX : Nat := 569000" in raw
    m=1<<136;coef=496
    old=digits(20,65,528);new=digits(20,65,527);late=digits(22,43,403)
    assert old==3540613495127784913712703755507705 and new==3485591626626358376064091949276320
    # Rational interval for ln 2 via atanh(1/3); use one more term and
    # the geometric majorant for the tail. No floating-point cap decisions.
    terms=14
    lo=sum(Fraction(2,(2*j+1)*3**(2*j+1)) for j in range(terms))
    hi=lo+Fraction(9,4*(2*terms+1)*3**(2*terms+1))
    def f(n,b,raw):
        T=m//(coef*n);Q=66<<(121-raw);sq=-(-Q//T)
        l=lo*b*m/(coef*n);h=hi*b*m/(coef*n)
        assert int(l)==int(h)
        counter=int(l)+1
        assert counter*coef*n*10**10>=b*6931471808*m
        return dict(counter=counter,T=T,sq=sq)
    rows=[]
    for changed in (None,0,1):
        counts=[old,old,late,late]
        if changed is not None:counts[changed]=new
        fs=[f(n,b,r) for n,b,r in zip(counts,(22,23,25,30),(101,101,107,107))]
        P=prod(x["counter"]*x["sq"] for x in fs)*27*137**12*66**163
        assert 2**1183<P<2**1184
        vs=443+sum((542 if i==changed else 543) if i<2 else 419 for i in range(4))
        cut=coef*(m//(coef*new))*new
        assert cut<coef*(m//(coef*old))*old<m
        rows.append(dict(changed_layer=changed,fields=fs,small_bits=(P-1).bit_length(),small_cardinality=str(P),ideal_blocks=vs))
    assert rows[0]["fields"][0]==dict(counter=756428,T=49604,sq=1396)
    assert rows[1]["fields"][0]==dict(counter=768369,T=50387,sq=1374)
    assert rows[2]["fields"][1]==dict(counter=803295,T=50387,sq=1374)
    omissions={11:3,20:3,30:2,39:15}
    payload=1184+12*121+94+128*122+35*121+2*101+2*107+106-sum(omissions.values())
    assert payload==23080 and divmod(4121*2885,5024)==(2366,2301)
    return dict(command="python3 -B loweragree/gate.py", parent=lock["promoted"],official_source_sha256=files,
                new_count=new,old_count=old,omitted_bits={str(k):v for k,v in omissions.items()},
                unpadded_bits=payload,reinstating_parent_pad_bits=payload+1,rows=rows,executable=False,official_score=None)

if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");args=a.parse_args()
    r=check();p=HERE/"gate.json"
    if args.record:p.write_text(json.dumps(r,indent=2)+"\n")
    else:assert json.loads(p.read_bytes())==r
    print(r["unpadded_bits"],[(v["changed_layer"],v["small_bits"],v["ideal_blocks"]) for v in r["rows"]])
