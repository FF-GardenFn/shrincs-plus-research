"""Independent exact integer/fraction checks for the fixed-sum code and an idealized FORS model."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import json, sys
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/"ref"))
from params import COUNTS, L, W, T, coefficient, rank_of, unrank, work


def exhaustive_small():
    sets=0
    for l in range(1,6):
        for w in (2,3,4):
            counts=[0]*(l*(w-1)+1)
            for tup in product(range(w),repeat=l):
                counts[sum(tup)]+=1
            assert counts==[coefficient(l,w,t) for t in range(len(counts))]
            sets+=1
    return sets


def best_layer_bound(l):
    # Each of 512 leaves pays sum(widths) single block derivations and chain steps.
    # The entire top tree also pays a padded endpoint commitment and 511 branches.
    budget=(395263-511)//512-(16+l*16+63)//64
    q,r=divmod(budget,l)
    widths=[q+1]*r + [q]*(l-r)
    poly=[1]
    for w in widths:
        new=[0]*(len(poly)+w-1)
        acc=0
        for i in range(len(new)):
            acc+=(poly[i] if i<len(poly) else 0)-(poly[i-w] if i>=w else 0)
            new[i]=acc
        poly=new
    return dict(chains=l,sum_widths=budget,max_codewords=max(poly))


def stirling(k):
    a=[1]
    for i in range(k):
        a=[0]+[a[j-1]+(j*a[j] if j<len(a) else 0) for j in range(1,i+2)]
    return a


def coverage_bound(h,k,a,n=2**40):
    """Exact E[T^k]/2^(ka), T binomial; a one-fresh-digest upper bound under iid tuples."""
    B=1<<h
    return sum(Fraction(s*comb(n,j)*factorial(j),B**j) for j,s in enumerate(stirling(k)))/2**(a*k)


def summary():
    assert all(coefficient(j,W,t)==n for j,row in enumerate(COUNTS) for t,n in enumerate(row))
    assert COUNTS[L][T-1] < 2**128 <= COUNTS[L][T]
    assert max(max(r) for r in COUNTS[:L])<2**128
    # Check packed table bytes used by both binaries, not only table-generation code.
    wire=b"".join(n.to_bytes(16,"little") for row in COUNTS[:L] for n in row)
    assert all((ROOT/"rv/images"/(prog+".data")).read_bytes()==wire for prog in ("sign","verify"))
    # Every first-digit interval's present boundaries plus deterministic full-width trials.
    ends=[sum(COUNTS[L-1][T-i] for i in range(d)) for d in range(W+1)]
    ranks={0,1,2**128-2,2**128-1}
    ranks.update(q for e in ends for q in (e-1,e,e+1) if 0<=q<2**128)
    ranks.update(int.from_bytes(sha256(i.to_bytes(4,"big")).digest()[:16],"little") for i in range(512))
    assert all(rank_of(unrank(r))==r and sum(unrank(r))==T for r in ranks)
    bounds=[best_layer_bound(l) for l in range(1,30)]
    assert max(v["max_codewords"] for v in bounds[:28])<2**128<=bounds[28]["max_codewords"]
    p=coverage_bound(45,8,16)*2**128
    assert p<Fraction(186408,10**6)
    return {"numeric_scope":"source arithmetic and synthetic executions; not a challenge certificate",
            "work":work(),"table_cells_including_terminal_row":sum(map(len,COUNTS)),
            "embedded_table_sha256":sha256(wire).hexdigest(),
            "small_box_enumerations":exhaustive_small(),"boundary_and_sample_ranks":len(ranks),
            "top_tree_constant_sum_bound_by_chain_count":bounds,
            "one_fresh_iid_digest_scaled_upper_2pow128":{"numerator":p.numerator,"denominator":p.denominator,
                    "decimal_display":float(p),"strictly_below":"0.186408"},
            "expected_equal_address_pairs":str(Fraction(comb(2**40,2),2**45))}

if __name__=="__main__":
    print(json.dumps(summary(),indent=2))
