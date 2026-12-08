"""Exact integer enclosure of the block tails and all-path union; no floats are used."""
from math import comb
from fractions import Fraction
import json
from codec import ALLOWED, REV

def compositions(n,w,s):
    return sum((-1)**j*comb(n,j)*comb(s-j*w+n-1,n-1) for j in range(s//w+1))

def report():
    p = [compositions(23,37,414), compositions(24,31,360)]
    B = 2**128
    Q = 2**200
    rates = []
    for count, target in zip(p, (20,12)):
        # For ratio (1-p), its binary upper enclosure Q*r rounds upwards on
        # every squaring. After 19 steps it dominates (1-p)^(2^19).
        x = ((B-count)*Q+B-1)//B
        for _ in range(19):
            x = (x*x+Q-1)//Q
        assert x*2**target <= Q
        rates.append(dict(accepted_128bit_words=count,block_rejections=2**19,
                          upper_numerator=x,upper_denominator=Q,at_most_inverse_power=target))
    # Excluded integer weight is at least 46, hence exponent at least 184.
    extra = Fraction(2**39*16**4, 2**184)
    # Separate, stronger fields in the parent's Num.CompletenessNumeric, not its
    # already-rounded final <= 2^-128. Absolute probabilities, not conditionals.
    inherited = sum(Fraction(1,2**e) for e in (250,190,200,210,150))
    total = extra+inherited
    assert total < Fraction(1,2**128)
    return dict(parent=REV, official_checker=False,rank_count=len(ALLOWED),
                ranks_rejected=[979,1023],layer_index_paths=2**39,
                bin_vectors_per_path=16**4,excluded_bin_min_exponent=184,
                new_failure_at_most="2^-129",parent_terms_inverse_powers=[250,190,200,210,150],
                combined_over_target=str(total*2**128),rates=rates,
                dependency="for each fixed bottom key, condition on the table outside all ODIG queries; the four disjoint counter prefixes then have product rejection probabilities",
                signature_bytes=3311,unchanged_parent_compression_bound=2185,
                compression_limit=4121*3311//5024,parent_cycle_bound=660779,
                verifier_cycle_limit=200*3311,room_above_parent_bound=200*3311-660779)
if __name__=="__main__":
    print(json.dumps(report(), indent=2))
