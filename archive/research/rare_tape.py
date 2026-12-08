"""Independent exact arithmetic for the alternative bounded-differences tape argument."""
from fractions import Fraction as F
from math import factorial
import json
B=2**45;N=2**40;U=2**128
def run():
    stir=[0,1,127,966,1701,1050,266,28,1]
    mean=sum(F(s,32**j) for j,s in enumerate(stir))
    assert mean==F(204956838785,2**40)<F(3,16)
    delta=4**8-3**8
    exponent=F(2*B**2,80**2*N*delta**2)
    # Prove ln 2 < 139/200 without a floating point logarithm.
    x=F(139,200)
    assert sum(x**i/factorial(i) for i in range(5))>2 and exponent>145*x
    mu=lambda j:F(B,32**j*factorial(j))
    # r! >= (r/e)^r and e < 3; no 65536th power or machine precision involved.
    assert 2*3*mu(5)<65536
    assert mu(7)**32/factorial(32)<F(1,2**181)
    assert mu(22)<F(1,2**134)
    outside=F(B,5)+65536*6**8+32*21**8
    assert outside<F(B,4)
    assert F(3,2**145)+F(1,2**134)<F(1,2**133)
    assert F(1,2**133)<F(2*372223,U)
    return {"official_checker":False,"scope":"arithmetic for four exceptional events of an iid full signing tape; not an actual-game coupling",
            "mean_eighth_moment_upper":str(mean),"lipschitz":delta,"mcdiarmid_exponent":str(exponent),
            "exponent_greater_than_145_log2":True,"rare_event_upper_powers_of_two":[-145,-65536,-181,-134],
            "total_exception_probability_below":"2^-133","outside_exception_coverage_at_most":"2^-130",
            "outside_exception_volume_bound":str(outside),"maximum_volume_threshold":str(F(B,4))}
if __name__=="__main__":print(json.dumps(run(),indent=2))
