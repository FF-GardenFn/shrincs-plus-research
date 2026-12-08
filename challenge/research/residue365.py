"""Exact capacity test for #365-style counter residues on the frozen Gate16 alphabet."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import sys
import tarfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"enum15/full"))
from reference import NUM, RAD, raw_width
SCALE=1<<192
C=1<<15
TARGET=2888
TAU=F(1,1<<30)

def enclosure(x):
    return x.numerator*SCALE//x.denominator,-(-x.numerator*SCALE//x.denominator)

def mul(x,y):
    return x[0]*y[0]//SCALE,-(-x[1]*y[1]//SCALE)

def power(x,n):
    y=(SCALE,SCALE)
    while n:
        if n&1:y=mul(y,x)
        x=mul(x,x);n//=2
    return y

def fail_test(one,r):
    lo,hi=power(one,r)
    if hi*TAU.denominator<=SCALE:return True
    if lo*TAU.denominator>SCALE:return False
    raise AssertionError("precision does not separate the threshold")

def minimum_residues(p):
    # Outward rounding at 192 fractional bits; either result is an exact inequality.
    one=enclosure(1-p)
    low=0;high=1
    while not fail_test(one,high):high*=2
    while high-low>1:
        mid=(high+low)//2
        if fail_test(one,mid):high=mid
        else:low=mid
    assert not fail_test(one,high-1) and fail_test(one,high)
    return high

def merit(n,k):
    fixed=F(489*n,1<<136)
    public=C*fixed
    assert 0<fixed<=public<=1
    return (1-(1-public)**k)/C

def toy():
    # Two target values, one wrong value, and three rejects in this toy alphabet.
    # Use a nonuniform target mass here to test the first-public rather than first-target rule.
    a=(2,2,1,0,0,0)
    for k in range(1,5):
        hits=sum(next((z for z in xs if z),0)==2 for xs in product(a,repeat=k))
        assert F(hits,len(a)**k)==F(2,3)*(1-F(1,2)**k)

def run():
    toy()
    lock=json.loads((ROOT/"sources/PROMOTION-2889-365.json").read_bytes())
    archive=ROOT/"sources"/lock["archive"];H=lambda x:sha256(x).hexdigest()
    assert H(archive.read_bytes())==lock["archive_sha256"]
    with tarfile.open(archive) as t:
        def src(tail):return t.extractfile(next(m for m in t if m.name.endswith("/Bgs4/"+tail+".lean"))).read()
        sc,pa,bu=[src(m) for m in ("Scheme","Params","BudgetsInfra")]
        assert b"else resSearch inputs decAny targetCarry R K fuel (r + 1) 0" in sc
        assert b"def HT_CANDS : Nat := 7" in pa and b"def htWireRadix (_l : Nat) : Nat := 278528" in pa
        assert b"theorem ht_range_fail" in bu and b"resClassFailR l HT_CANDS ^ htWireRadix l" in bu
    raw=sum(raw_width(i) for i in range(181))-16
    wire=(1<<raw)*141**12*67**168
    original=[r*(2 if i<2 else 1) for i,r in enumerate(RAD)]
    size=lambda rs:(wire*prod(rs)-1).bit_length()
    assert raw==21926 and size(original)==23112
    targetbits=8*TARGET
    blocks=TARGET*4121//5024
    spare=blocks-2356
    assert spare==12
    unlimited=minimum_residues(F(1,C))
    min_bits=size([unlimited]*4)
    assert min_bits>targetbits
    rad=[[minimum_residues(merit(n,k)) for k in range(1,spare+2)] for n in NUM]
    grouped=power(enclosure(1-F(1,C)),278528)
    assert grouped[0]*(1<<13)>SCALE and grouped[1]*(1<<12)<SCALE
    best=None;feasible=0
    for ks in product(range(1,spare+2),repeat=4):
        if sum(ks)-4>spare:continue
        rs=[rad[i//2][k-1] for i,k in enumerate(ks)]
        if any(k*r>1<<23 for k,r in zip(ks,rs)):continue
        feasible+=1
        key=(prod(rs),ks,rs)
        if best is None or key<best:best=key
    _,ks,rs=best
    return dict(command="python3 -B research/residue365.py",source_revision=lock["promoted"],
        source_sha256=dict(Scheme=H(sc),Params=H(pa),BudgetsInfra=H(bu)),
        candidate_image_revision="334eef7a430eefcc8ee875b48a5c6cdd01e98e90",
        fixed_target_rates=[str(F(489*n,1<<136)) for n in NUM],
        public_hit_rates=[str(C*F(489*n,1<<136)) for n in NUM],carry_labels=C,
        message_origin_bits=94,original_bits=size(original),target_bits=targetbits,
        target_verifier_blocks=blocks,extra_blocks_at_original_sums=spare,
        original_counter_ranges=original,minimum_residues_even_with_unlimited_probes=unlimited,
        optimistic_bits_even_with_unlimited_probes=min_bits,
        failure_at_278528_residues_even_with_unlimited_probes="strictly between 2^-13 and 2^-12",
        finite_min_residues_by_k_1_to_13=rad,feasible_allocations=feasible,
        best_k=ks,best_radices=rs,best_bits=size(rs),
        excess_capacity_ratio_at_best=str(F(wire*prod(rs),1<<targetbits)),
        scope="Independent fresh answers; same 32,768 equiprobable target labels, original sums, 94 salt bits, and full declared field product. Require class-exhaustion miss <= 2^-30 at each layer as in the parent proof. Ignore total signer fuel and every other cause of failure: a necessary screen only. Not an impossibility for other designs or proofs.",
        official_score=None)
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--record",action="store_true");args=a.parse_args()
    out=run();path=Path(__file__).with_suffix(".json")
    pretty=json.dumps(out,indent=2)+"\n"
    if args.record:path.write_text(pretty)
    else:assert json.loads(path.read_bytes())==json.loads(pretty)
    print("infinite K:",out["minimum_residues_even_with_unlimited_probes"],out["optimistic_bits_even_with_unlimited_probes"],"bits; finite best:",out["best_k"],out["best_radices"],out["best_bits"],"bits; target",out["target_bits"])
