"""Rational certificates for the FOREST parameter page. Python 3.9+."""
import sys
from difflib import unified_diff
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

if not __debug__:
    raise SystemExit("Assertions must be enabled. Remove -O.")
HERE = Path(__file__).resolve().parent
BITS, LIMIT = 768, 160
UNIT = 1 << BITS


class Shape(NamedTuple):
    name: str
    ln: int
    h: int
    k: int
    a: int
    ll: int
    shape: tuple
    tail: int
    split: int

    @property
    def N(self):
        return 1 << self.ln

    @property
    def L(self):
        return 1 << self.ll

    @property
    def t(self):
        return 1 << self.a

    @property
    def p(self):
        return F(1, 1 << self.h)


SETS = [
    Shape("reference", 40,45,10,13,128, (), 220, 17 << 52),
    Shape("128s", 64,63,14,12,128, (16,7,7856), 215, 27*(1 << 65)//20),
    Shape("128f", 64,66,33,6,128, (16,22,17088), 234, 197 << 57),
    Shape("192s", 64,63,17,14,192, (24,7,16224), 330, 9 << 90),
    Shape("192f", 64,66,33,8,192, (24,22,35664), 335, 5 << 94),
    Shape("256s", 64,64,22,14,256, (32,8,29792), 430, 1 << 117),
    Shape("256f", 64,68,35,9,256, (32,17,49856), 430, 1 << 118),
]


def ceil(x):
    return -(-x.numerator // x.denominator)


def down(x, scale=UNIT):
    return (x.numerator * scale) // x.denominator


def up(x, scale=UNIT):
    return -down(-x, scale)


def roots(x, bits=200):
    """Adjacent dyadics around a nonnegative square root."""
    unit = 1 << bits
    a = isqrt(down(x, unit*unit))
    b = a + (a*a*x.denominator < x.numerator*unit*unit)
    return F(a, unit), F(b, unit)


def power_bounds(x, n):
    """Enclose x**n on [0,1] by directed products."""
    a, b = down(x), up(x)
    lo = hi = UNIT
    while n:
        if n & 1:
            lo = lo*a >> BITS
            hi = (hi*b + UNIT-1) >> BITS
        a, b = a*a >> BITS, (b*b+UNIT-1) >> BITS
        n >>= 1
    return lo, hi


def masses(s, limit):
    """Scaled binomial probabilities from zero through limit, inclusive."""
    if s.p == 1:
        for r in range(limit+1):
            mass = UNIT if r == s.N else 0
            yield mass, mass
        return
    lo, hi = power_bounds(1-s.p, s.N)
    yield lo, hi
    for r in range(1, limit+1):
        den = r*((1 << s.h)-1)
        num = s.N-r+1
        lo = lo*num//den
        hi = (hi*num+den-1)//den
        yield lo, hi


def coverage(s):
    """First route uses only k+1 PGF evaluations."""
    u = F(s.t-1, s.t)
    lo = hi = 0
    for j in range(s.k+1):
        a,b = power_bounds(1-s.p+s.p*u**j, s.N)
        coeff = comb(s.k,j)
        if j % 2:
            a,b = -b,-a
        lo += a*coeff
        hi += b*coeff
    return F(lo, UNIT), F(hi, UNIT)


def by_visits(s):
    """Independent positive sum, with a factorial-moment bound on the rest."""
    u = F(s.t-1, s.t)
    lo = hi = 0
    limit = min(LIMIT, s.N)
    for r,(a,b) in enumerate(masses(s, limit)):
        c = (1-u**r)**s.k
        lo += a*down(c) >> BITS
        hi += (b*up(c)+UNIT-1) >> BITS
    tail = comb(s.N,limit+1)*s.p**(limit+1)
    return F(lo,UNIT), F(hi,UNIT)+tail


def moment(s):
    """Single out the first labelled tree, leaving the other visits binomial."""
    @lru_cache(None)
    def raw(n, j):
        if not j:
            return F(1)
        if not n:
            return F(0)
        return n*s.p*sum(comb(j-1,i)*raw(n-1,i) for i in range(j))
    v = raw(s.N,s.k)/s.t**s.k
    # Independent count by number of distinct slots, using surjections.
    total = sum(comb(s.N,m)*s.p**m *
                sum((-1)**i*comb(m,i)*(m-i)**s.k for i in range(m+1))
                for m in range(1,s.k+1))
    assert total == v*s.t**s.k
    return v


def log_bounds(x):
    """Enclose log2 x by extracting bits, stopping at an ambiguous square."""
    shift = x.numerator.bit_length()-x.denominator.bit_length()
    x /= F(2)**shift
    if x < 1:
        x *= 2
        shift -= 1
    assert 1 <= x < 2
    if x == 1:
        return F(shift), F(shift)
    scale = 1 << 200
    a,b = down(x,scale),up(x,scale)
    value, step = F(shift), F(1)
    for _ in range(60):
        a,b = a*a//scale, (b*b+scale-1)//scale
        if a < 2*scale <= b:
            break
        step /= 2
        if a >= 2*scale:
            value += step
            a,b = a//2,(b+1)//2
    return value, value+step


def logs(pair):
    return log_bounds(pair[0])[0], log_bounds(pair[1])[1]


def fixed(i, digits):
    if i < 0:
        return '-' + fixed(-i,digits)
    if not digits:
        return str(i)
    return ('%d.%0*d' % (i//10**digits, digits, i%10**digits))


def rounded(pair, digits):
    a,b = (round(x*10**digits) for x in pair)
    assert a == b, (a,b,digits)
    return fixed(a,digits)


def ceiling_text(x, digits):
    return fixed(ceil(x*10**digits),digits)


def level(x, bits):
    return ((roots(F(1,2**bits)/x[1])[0]-1)/2,
            (roots(F(1,2**bits)/x[0])[1]-1)/2)


def left_value(s, v, q):
    return v*(1+2*F(q, isqrt(s.L)))**(2*s.k)


def beta(s,q):
    return F(2*s.N*q,s.L*(2*q+1)**2)


def after_crossing(s,v,x,q):
    excess = left_value(s,v,q) - x - beta(s,q)
    return excess > 0 and excess*excess > 4*x*beta(s,q)


def crossing(s,v,x,end):
    # Find adjacent integers on opposite sides for BOTH endpoints of X.
    lo,hi = 1, int(end[0])
    assert not after_crossing(s,v,x[0],lo) and after_crossing(s,v,x[1],hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if after_crossing(s,v,x[0],mid):
            hi = mid
        else:
            lo = mid
    gap = left_value(s,v,lo)-x[0]-beta(s,lo)
    assert gap < 0 or gap*gap < 4*x[0]*beta(s,lo)
    assert after_crossing(s,v,x[1],hi) and hi < end[0]
    return lo,hi


def old_bounds(s,v,x,qs):
    lo,hi = qs
    assert lo >= 1
    a = left_value(s,v,lo)/x[1],left_value(s,v,hi)/x[0]
    b = ((1+roots(beta(s,hi)/x[1])[0])**2,
         (1+roots(beta(s,lo)/x[0])[1])**2)
    return tuple(min(c,d) for c,d in zip(a,b))


def grid_point(e):
    q = (F(1 << e),)*2
    for _ in range(4):
        q = roots(q[0])[0],roots(q[1])[1]
    return q


def old_grid(s,v,x,cross):
    # Both branches are monotone on [1,infinity), hence only two candidates.
    left,right = (int(16*l) for l in logs(cross))
    assert left == right
    assert grid_point(left+1)[1] < level(x,0)[0]
    a,b = [old_bounds(s,v,x,grid_point(e)) for e in (left,left+1)]
    if a[0] > b[1]:
        return left,a
    assert b[0] > a[1]
    return left+1,b


# Reference transcription solely for checking the old rounded columns.
LEGACY = [
    "130.238 1.0009 64.12 1.029 53.50 1.0015 1.0115",
    "133.749 1.0143 65.87 266.3 60.88 1.0175 2.2369",
    "131.365 7.7828 64.68 225.0 58.75 7.8080 17.713",
    "193.905 1.0049 95.95 1.007 81.12 1.0059 1.0007",
    "195.165 1.6936 96.58 1.694 69.62 1.0136 1.0008",
    "256.008 1.0059 127.00 1.006 79.75 1.0000 1.0000",
    "255.914 1.2442 126.96 1.244 69.12 1.0000 1.0000",
]


def legacy_check(index, data):
    actual = " ".join(rounded(x, len(t.split('.')[1])) for x,t in
                      zip(data,LEGACY[index].split()))
    assert actual == LEGACY[index], (actual,LEGACY[index])
    return actual


def basic(index, s):
    assert isqrt(s.L)**2 == s.L
    if s.shape:
        n,layers,size = s.shape
        assert s.ll == 8*n
        assert n*(1+s.k*(s.a+1)+s.h+layers*(2*n+3)) == size
    v = moment(s)
    x = coverage(s)
    xl = by_visits(s)
    assert max(x[0],xl[0]) <= min(x[1],xl[1])
    assert 0 < x[0] <= x[1] <= v
    assert max(x[1]-x[0],xl[1]-xl[0]) < x[0]*F(1, 1<<320)
    bits = logs((1/x[1],1/x[0]))
    ratio = (v/x[1],v/x[0])
    end = level(x,0)
    cross = crossing(s,v,x,end)
    # Both real and integer maxima lie in this bracket.
    top = (left_value(s,v,cross[0])/x[1],left_value(s,v,cross[1])/x[0])
    e,old = old_grid(s,v,x,cross)
    levels = [old_bounds(s,v,x,level(x,q)) for q in (32,16)]
    original = legacy_check(index, [bits,ratio,logs(end),old,(F(e,16),)*2,*levels])
    row = [s.name, rounded(bits,5), rounded(ratio,6), rounded(logs(end),5),
           rounded(logs(cross),5), rounded(top,6), *(rounded(y,6) for y in levels)]
    return x, end, cross, top, original, row


def upper_count(mu, tail):
    """Exponential Markov bounds, rounded conservatively."""
    return min(mu + roots(2*tail*mu)[1]+F(2*tail,3),
               min((tail+((1<<i)-1)*mu)*1000/(693*i) for i in range(1,9)))


def bad_row(s):
    return (s.k+1)*3**s.k * F(1,1 << (10*s.tail//7))


def build(s, q, ideal=False, check_choice=False):
    """Column lists for the backward step, conditional on a formal visit."""
    cap = 1 + q*roots(F(2,s.L))[1]
    rate = s.L*s.p
    miss = F(s.t-1,s.t)
    loss = (roots(2*s.tail*rate)[1]+2*s.k+2)/rate
    seen = [set() for _ in range(s.k+1)]
    seen[0].add(0)
    arcs = defaultdict(list)
    for d in range(s.k+1):
        for j in range(1,d+1):
            for b in sorted(seen[d-j]):
                choices = comb(d-b,j)
                nominal = F(1, s.t**j)*miss**(d-j)
                if ideal:
                    cost, other = nominal, b
                else:
                    mu = rate*choices*nominal
                    ordinary = (upper_count(mu,s.tail)+s.k+2)/(rate*choices)
                    prescribed = cap*cap/s.t**j
                    if check_choice:
                        # Confirm that upper rounding did not change the
                        # destination, even before comparing the two totals.
                        lower_g = (1+q*roots(F(2,s.L))[0])**2
                        low_u = min(upper_count(mu,s.tail),
                                    mu+roots(2*s.tail*mu)[0]+F(2*s.tail,3))
                        lower_o = (low_u+s.k+2)/(rate*choices)
                        assert prescribed < lower_o or ordinary < lower_g/s.t**j
                    cost, other = ((prescribed,b+j) if prescribed < ordinary
                                   else (ordinary,b))
                seen[d].add(other)
                arcs[d-j,b].append(((d,other), comb(d,j)*cost))
        stay = miss**d if ideal else min(F(1), miss**d+loss)
        for b in sorted(seen[d]):
            arcs[d,b].append(((d,b),stay))
    assert all(type(a) == F for row in arcs.values() for _,a in row)
    return arcs


def transpose_check(s, matrix, ends, norm, upper):
    """Independent expansion of the same rounded matrix, starting at the other end."""
    size = len(matrix)
    vec = [0]*size
    for i in ends:
        vec[i] = UNIT
    limit = min(s.N,LIMIT)
    # Use the binomial identity for I + p(A-I) instead of (1-p) I + p A.
    term, total, uncertainty, error = F(1), F(), F(), 0
    for r in range(limit+1):
        total += vec[0]*term
        uncertainty += error*term
        if r == limit:
            break
        vec = [(sum(v*vec[i] for i,v in col) >> BITS)-vec[j]
               for j,col in enumerate(matrix)]
        # Rounding one coordinate down costs at most one grid unit, with
        # total absolute error amplified by the transposed matrix 1-norm.
        error = (norm+1)*error + size
        term = term*(s.N-r)*s.p/(r+1)
    tail = F()
    if limit < s.N:
        ratio = (norm+1)*s.N*s.p
        assert ratio < limit+2
        tail = len(ends)*ratio**(limit+1)/factorial(limit+1)/(1-ratio/(limit+2))
    center = total/UNIT
    err = uncertainty/UNIT + tail
    assert center-err <= upper
    assert abs(upper-center)+err < upper*F(1,1 << 155)


def iterate(s, arcs):
    # Upper enclosure in the nonnegative cone. No subtraction of probabilities.
    keys = sorted(arcs)
    order = {k:i for i,k in enumerate(keys)}
    matrix = [[(order[target], up(v)) for target,v in arcs[key]] for key in keys]
    assert keys[0] == (0,0)
    ends = [i for i,(d,b) in enumerate(keys) if d == s.k]
    # Use a row-sum bound (our lists are columns), so the infinity norm
    # of A^r e00 is bounded independently of the number of starting states.
    sums = [0]*len(keys)
    for column in matrix:
        for i,c in column:
            sums[i] += c
    norm = max(1, (max(sums)+UNIT-1)//UNIT)
    limit = min(s.N, LIMIT)
    v = [UNIT] + [0]*(len(keys)-1)
    total = 0
    for r,(_,pr) in enumerate(masses(s,limit)):
        total += pr*sum(v[i] for i in ends)
        if r == limit:
            break
        new = [0]*len(keys)
        for j,column in enumerate(matrix):
            if v[j]:
                for i,c in column:
                    new[i] += c*v[j]
        v = [(a+UNIT-1) >> BITS for a in new]
    tail = F(0)
    if limit < s.N:
        z = norm*s.N*s.p
        assert z < limit+2
        tail = len(ends)*z**(limit+1)/factorial(limit+1)/(1-z/(limit+2))
    upper = F(total,UNIT**2)+tail
    transpose_check(s, matrix, ends, norm, upper)
    return upper, norm, tail


def revised(s, x, q):
    val,norm,tail = iterate(s, build(s,q,check_choice=True))
    assert norm <= 2
    extra = (2*(q+s.N)+1)**2*bad_row(s)
    assert tail < x[0]*F(1,1<<150)
    return (val+extra)/x[0], norm, tail, extra/x[0]


def new_row(s,x,end):
    q = s.split
    assert 1 <= q < end[0]
    first,norm,tail,err = revised(s,x,q)
    second = (1+roots(beta(s,q)/x[0])[1])**2
    trivial = 1/((2*q+1)**2*x[0])
    last = min(second,trivial)
    full = max(first,last)
    uncapped = revised(s,x,ceil(end[1]))[0] if s.name in ("128s","128f") else None
    row = [s.name, str(s.tail), str(q),ceiling_text(first,9),
           ("cap" if trivial < second else "replacement"),ceiling_text(last,9),
           ceiling_text(full,9)]
    return row, full, uncapped, norm, tail, err


# Named tables are shared by the saved record and the page comparison.
HEADINGS = {
    "inputs": [
        "| Set | $\\log_2 N$ | $h$ | $k$ | $a$ | $\\log_2 L$ | $n$ | Layers | Bytes |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|"],
    "old": [
        "| Set | $-\\log_2 X$ | $V/X$ | $\\log_2 q_0$ | $\\log_2 q_*$ | $\\sup c$ | $c(q_{32})$ | $c(q_{16})$ |",
        "|---|---:|---:|---:|---:|---:|---:|---:|"],
    "new": [
        "| Set | $\\tau$ | $Q$ | Through $Q$ | Above $Q$ by | Above $Q$ | All $q$ |",
        "|---|---:|---:|---:|---|---:|---:|"],
    "uncapped": [
        "| Set | Later split | Through it by (13) | Above it by replacement | All budgets without the cap |",
        "|---|---:|---:|---:|---:|"],
    "games": [
        "| Play | $L$ | $t$ | $k$ | $N$ | $q$ | $\\tau$ | Win | (13) | Assignment | Replacement |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"],
    "direct": [
        "| Set | Counting factor in (11) | (13) through $q_0$ without the cap |",
        "|---|---:|---:|"]
}


def line(row):
    return "| "+" | ".join(map(str,row))+" |"


def certificate():
    import finite, games, crosscheck
    data, examples = finite.check(sys.modules[__name__])
    tables = {name:head[:] for name,head in HEADINGS.items()}
    old, switches, enclosures = [],[],[]
    figures = examples.copy()
    play,records,tests = games.compare(sys.modules[__name__])
    figures.update(tests)
    tables["games"].extend(line(row) for row in play)
    checks = []
    all_bounds, norms = [], []
    for i,s in enumerate(SETS):
        x,end,cross,top,original,row = basic(i,s)
        rr,full,uncapped,norm,tail,error = new_row(s,x,end)
        assert norm <= 2 and error < F(1,4096)
        all_bounds.append(full)
        norms.append(norm)
        stay = 1-s.p*(1-F(s.t-1,s.t)**s.k)
        factor = F(UNIT, power_bounds(stay,s.N)[0])
        tables["inputs"].append(line([s.name,s.ln,s.h,s.k,s.a,s.ll,*(s.shape or ("-","-","-"))]))
        tables["old"].append(line(row))
        tables["new"].append(line(rr))
        if uncapped is not None:
            tables["direct"].append(line([s.name,ceiling_text(factor,7),
                                          ceiling_text(uncapped,9)]))
        splits = [(s.split,rr[3],rr[5],rr[4])]
        if uncapped is not None:
            splits.append((ceil(end[1]),ceiling_text(uncapped,9),None,None))
            split = (9 if s.name == "128s" else 13)*2**64
            through = revised(s,x,split)[0]
            later = (1+roots(beta(s,split)/x[0])[1])**2
            row2 = [s.name, str(split), ceiling_text(through,9), ceiling_text(later,9),
                    ceiling_text(max(through,later),9)]
            tables["uncapped"].append(line(row2))
            splits.append((split,row2[2],row2[3],"replacement"))
        checks.extend(crosscheck.compare(s,x,moment(s),splits))
        old.append(s.name+"  "+original)
        switches.append(f"{s.name}  {cross[0]} < q* < {cross[1]}  "
                        f"peak in [{fixed(down(top[0],10**9),9)}, {ceiling_text(top[1],9)}]")
        enclosures.append(f"{s.name}  [{down(x[0])}, {up(x[1])}]")
        if s.name in ("128s","128f"):
            tag = s.name
            figures[tag+"_nearest"] = rounded(top,0)
            figures[tag+"_all"] = ceiling_text(full,2)
            figures[tag+"_direct"] = ceiling_text(uncapped,3)
            figures[tag+"_peak"] = row[5]
            if tag == "128f":
                figures["counting"] = ceiling_text(factor,3)
                figures["ratio"] = row[2]
        if s.name == "128s":
            scale = logs((s.N/(s.L*x[1]),s.N/(s.L*x[0])))
            figures["scale"] = rounded(scale,3)
            figures["switch_lo"],figures["switch_hi"] = map(str,cross)
            sample = 2**61
            assert cross[1] < sample < end[0]
            a = left_value(s,moment(s),sample)
            figures["sample_a"] = rounded((a/x[1],a/x[0]),2)
            factors = old_bounds(s,moment(s),x,(sample,sample))
            figures["sample_b"] = rounded(factors,2)
            figures["sample_base"] = ceiling_text((2*sample+1)**2*x[1],8)
    figures["other"] = ceiling_text(max(all_bounds[3:]),5)
    figures["ref"] = ceiling_text(all_bounds[0],3)
    figures["prec"] = str(BITS)
    figures["cut"] = str(LIMIT)
    figures["capnorm"] = str(max(norms))
    figures["tailbits"] = "150"
    figures["transposebits"] = "155"
    figures["width"] = "320"
    assert all_bounds[1] < F(185,100) and all_bounds[2] < F(109,100)
    assert max(all_bounds[3:]) < F(100012,100000)
    assert all_bounds[0] < F(1012,1000)
    rec = ["CHECKED  Exact arithmetic for the uniform interleaved game", *data,
           "Real games, probabilities rounded to nearest and raw bounds rounded up",
           *tables["games"], "Exact wins and ratios to (13), assignment, replacement", *records,
           "Input shapes and internal size identities", *tables["inputs"],
           "Old factors, rounded to nearest", *tables["old"],
           "Adjacent budgets and outward peak intervals", *switches,
           "Original grid and all other original columns reproduced", *old,
           "X enclosures from the finite expansion, in units of 2^-768", *enclosures,
           "Overlap with independent visit sum, both relative widths below 2^-320",
           "New factors, rounded up", *tables["new"], *tables["direct"], *tables["uncapped"],
           "Independent nested polynomial with separated choices", *checks,
           "At the listed splits the matrix row sums are at most 2.",
           "The omitted matrix tail divided by X is below 2^-150.",
           "Transposed signed expansion of each rounded matrix within 2^-155 of the upper sum, relatively.",
           "Derived page values  "+"  ".join(k+"="+v for k,v in sorted(figures.items()))]
    return "\n".join(rec)+"\n", tables, figures


def differences(result):
    from parameter_checks import PAGES
    from page_checks import PLACEHOLDER
    record, tables, figures = result
    errors = []
    saved = (HERE/"parameters.out").read_text(encoding="utf-8")
    errors.extend(unified_diff(saved.splitlines(True),record.splitlines(True),
                               "parameters.out","recomputed parameters"))
    used = set()
    def fill(m):
        used.add(m[1])
        return figures[m[1]]
    for name,spec in PAGES.items():
        expected = []
        for entry in spec:
            if entry.startswith("TABLE "):
                expected.extend(tables[entry[6:]])
            else:
                expected.append(PLACEHOLDER.sub(fill,entry))
        actual = page_text((HERE/name).read_text(encoding="utf-8")).splitlines()
        errors.extend(unified_diff([s+"\n" for s in expected],[s+"\n" for s in actual],
                                   "Expected statements and rows",name,n=1))
    assert used == set(figures), (set(figures)-used,used-set(figures))
    return errors


def main():
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verify",action="store_true")
    args = cli.parse_args()
    result = certificate()
    if args.verify:
        problems = differences(result)
        if problems:
            sys.stderr.writelines(problems)
            return 1
        print("OK. The record and the page match the run.")
    else:
        sys.stdout.write(result[0])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
