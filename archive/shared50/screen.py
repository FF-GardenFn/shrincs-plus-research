"""Integer and rational certificates for the Shared50 parameter screen; no floating point."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import tarfile

from codec import BUDGET, COUNTER_STATES, HIGH_BASES, LOW_BITS, RANGES, S, SMALL_BITS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LAYERS = ((20,67,512), (20,67,512), (22,43,400), (22,43,401))
GATE = 15441834 * 95 // 100
HIT = 496
SCALE = 1 << 120


def ceilq(x):
    return -(-x.numerator // x.denominator)


def up(x):
    return F(ceilq(x * SCALE), SCALE)


def pow_upper(q, n):
    """Positive powers by squaring with every intermediate rounded upwards."""
    result, step = F(1), up(q)
    while n:
        if n & 1:
            result = up(result * step)
        n //= 2
        if n:
            step = up(step * step)
    return result


def count_vectors(L, w, total):
    """Coefficient of x^total in A(x)^L + L*x^(w-2)*A(x)^(L-1), A omits w-2."""
    zero, one = [1] + [0] * total, [0] * (total + 1)
    for _ in range(L):
        p0 = p1 = 0
        row0, row1 = [], []
        for j in range(total + 1):
            p0 += zero[j] - (zero[j-w] if j >= w else 0)
            p1 += one[j] - (one[j-w] if j >= w else 0)
            h0 = zero[j-w+2] if j >= w-2 else 0
            h1 = one[j-w+2] if j >= w-2 else 0
            row0.append(p0-h0)
            row1.append(p1-h1+h0)
        zero, one = row0, row1
    return zero[total] + one[total]


def archive_sources():
    pin = json.loads((ROOT / "sources/PROMOTION-2897-330.json").read_text())
    path = ROOT / "sources" / pin["archive"]
    assert sha256(path.read_bytes()).hexdigest() == pin["archive_sha256"]
    sections = ("Params","Scheme","Codebook","BudgetsQueries","BudgetsCompleteness","BudgetsSignNum",
                "BudgetsSignPot","Security/WaveD/WaveDKernel","Ext2899/Ext12/MaxForm2899Closure",
                "Ext2899/Ext16/CoverGTOcc2899")
    base = "shrincs.golf-" + pin["promoted"] + "/submission/ShrincsGolfCandidate/Bgs4/"
    with tarfile.open(path) as t:
        src = {s:t.extractfile(base+s+".lean").read() for s in sections}
    assert str(count_vectors(20,65,515)).encode() in src["Codebook"]
    assert str(count_vectors(22,43,395)).encode() in src["Codebook"]
    return pin, {s:sha256(v).hexdigest() for s,v in src.items()}


def screen():
    pin, src = archive_sources()
    # Match the pinned capped signer's two affine attempt bounds numerically;
    # an actual game/machine refinement is required to apply them to this program.
    z = F(80000237,80000000)  # published upper bound on 2^(16/3744996)
    log2_hi = F(6931471808,10**10)
    inst = 512*512*1024*416
    a = F(GATE*inst*22483**2*5352**8, 2**205)
    trees, probs, ranges, ns = [], [], [], []
    for i, (L,w,v) in enumerate(LAYERS):
        assert w**((L+1)//2) <= 2**64 and HIT*w**(L//2) <= 2**72
        count = count_vectors(L,w,v)
        p = F(HIT*count,2**136)
        cap = ceilq(30*log2_hi/p)
        assert p*cap >= 30*log2_hi and 0 < cap < 2**23
        n,h = ((512,9),(512,9),(1024,10),(416,9))[i]
        leaf_hash = (2+2*L+7)//8
        leaf = (L+1)//2 + L*(w-1) + leaf_hash
        tree = n*leaf + (2**h-n)*(1+leaf_hash) + 2**h-1 - (i<3)
        trees.append(tree);probs.append(p);ranges.append(cap);ns.append(count)
    assert tuple(ranges) == RANGES
    kblock = trees[-1]
    vblock = 442 + sum(v+(2+2*l+7)//8 for l,_,v in LAYERS) + 37-3 + BUDGET
    assert kblock <= 395263 and vblock <= 4121*S//5024

    def hb(danger):
        a0,b0 = F(1),F(0)
        for i in reversed(range(4)):
            t,r,p = trees[i],ranges[i],probs[i]
            growth = pow_upper(z,t)
            if i >= danger:
                sf = up(z*p / (1-z*(1-p)))
                assert sf>0
                scale,fail = up(sf*growth), pow_upper(z*(1-p),r)
            else:
                zr = pow_upper(z,r)
                scale,fail = up(zr*growth),zr
            a0,b0 = up(scale*a0),up(scale*b0+fail)
        return a0,b0
    af,bf = hb(0); ad,bd = hb(2); forest = pow_upper(z,680366)
    U=[1]  # rejection 15 ends the signing call
    for j in reversed(range(15)):
        pw=a/inst
        skip=1-a+pw*2**28*j
        assert z*skip<1
        v=U[-1]
        attempt = a*(af+bf*v)+pw*512*j*(ad+bd*v)
        u=max(1,ceilq(z*forest*attempt/(1-z*skip)))
        assert z*(skip*u + forest*attempt)<=u
        U.append(u)
    moment = ceilq(z*U[-1])
    assert moment <= 2**16
    # No good H_msg on any message: (1-3*a/4)^T <= exp(-3*a*T/4).
    # Two remaining tails (parent shape/30-bit path bounds unchanged) need the game lift.
    no_good_bits = int((F(3,4)*a*2**25)/log2_hi)-256
    assert no_good_bits >=130

    # All nine ideal rows, the parent variance/excess bound, and the complete O5 fee.
    mc, ma, ms = 132*2**121,132*2**120,273*2**120
    pair = min(mc,ma)**2
    cc = F(2,mc)+F(1,2**178)
    rows = [F(2,mc),F(1,2**128)+F(1,ms),F(1,ms)+F(1,mc),F(2,mc),
            F(1,pair)+F(1,ma),F(1,pair)+F(1,mc),F(1,pair)+F(1,2**128),
            F(1,2**256)+F(HIT,2**136),F(1,2**128)]
    assert max(rows)+F(1,2**182)<=cc
    mu=F(203981751913282,2**160)
    var=F(986103,10**6)*F(184530145793364,2**160)**2
    excess=F(9142949852369,2**160)
    rest=F(1,2**367)+F(1+2**31,2**176)+2**80*4*(var+mu**2)+F(1,2**160)
    allowed=F(1,2**127)-rest-a*excess
    rhs=2*allowed-cc-a*mu
    lhs=a*a*var+(cc-a*mu)**2
    assert rhs>0 and rhs*rhs>=lhs
    # Explicit conservative ceiling in millionths of the official per-query allowance.
    def fee_ok(k):
        r=2*(F(k,10**6*2**127)-rest-a*excess)-cc-a*mu
        return r>=0 and r*r>=lhs
    lo,hi=0,10**6
    while hi-lo>1:
        mid=(lo+hi)//2
        if fee_ok(mid):hi=mid
        else:lo=mid
    assert fee_ok(hi) and not fee_ok(hi-1)
    return dict(command="python3 -B shared50/screen.py",parent_revision=pin["promoted"],
        parent_archive_sha256=pin["archive_sha256"],parent_sections_sha256=src,
        scheme="Shared50",wire_bytes=S,raw_bits=sum(LOW_BITS),small_bits=SMALL_BITS,
        counter_states=COUNTER_STATES,wire_uses_all_bits=SMALL_BITS+sum(LOW_BITS)==8*S,
        layers=LAYERS,ht_hit_numerator=HIT,hmsg_gate=GATE,valid_digit_vectors=ns,
        search_caps=ranges,probe_budget=BUDGET,sign_tree_blocks=trees,keygen_blocks=kblock,
        modeled_verification_blocks=vblock,official_compression_ceiling=4121*S//5024,
        sign_moment_upper=moment,sign_moment_limit=2**16,level_majorants=list(reversed(U)),
        all_message_no_good_bound_bits=no_good_bits,per_site_rows=9,
        ideal_per_query_fee_ceiling_millionths=hi,whole_scheme_kernel_checked=False,
        exact_machine_cycles=None,official_checker=False,official_score=None,
        scope="Exact arithmetic conditional on the signed parent's structural bounds for this changed scheme. No end-to-end signature, total security or all-path machine-cost claim from this screen.")


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--receipt",type=Path)
    args=parser.parse_args()
    record=screen()
    if args.receipt: args.receipt.write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({k:record[k] for k in ("wire_bytes","counter_states","sign_moment_upper","all_message_no_good_bound_bits","ideal_per_query_fee_ceiling_millionths","modeled_verification_blocks")}))
