"""Regenerate one long count or check its record against independent probes."""
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

from contraction import collapse, compute, four_coordinates, integrate, projective_count
from curves import independent_curves
from octopus import accepted, sizes, split
from orbits import two_tensor, three_tensor, triple_pair
from parameters import PUBLISHED
from selection import local_terms

HERE = Path(__file__).resolve().parent
SAVED = ("256-24", "128f", "192s", "192f", "256s", "256f", "128-24")


def saved_block(name):
    if name == "intro":
        return (HERE / "four.out").read_bytes().decode("utf-8")
    data = (HERE / "counts.out").read_bytes().decode("utf-8")
    lines = data.splitlines(keepends=True)
    assert len(lines) == 3 * len(SAVED) and all(line.endswith("\n") for line in lines)
    start = 3 * SAVED.index(name)
    return "".join(lines[start:start+3])


def least_cell(p,r):
    """Minimum cost in every signature. Use only minimum-cost child splits."""
    @lru_cache(None)
    def cost(t,k):
        return next(i for i,x in enumerate(sizes(t,k)[k]) if x)
    @lru_cache(None)
    def options(t,k):
        a,b = split(t)
        return [(i,k-i) for i in range(max(0,k-b), min(a,k)+1)
                if cost(a,i)+cost(b,k-i)+int(k>0 and i in (0,k))==cost(t,k)]
    @lru_cache(None)
    def visit(t,counts):
        if counts[-1] > sum(counts[:-1]):
            return 0
        if t == 1:
            return 1
        a,b = split(t)
        total = 0
        for choices in product(*(options(t,k) for k in counts)):
            left,right = zip(*choices)
            total += visit(a,left)*visit(b,right)
        return total
    x = (p.D-1)*sizes(p.t,p.k)[p.k][cost(p.t,p.k)]
    return sum(comb(r,m)*x**(r-m)*visit(p.t,(p.k,)*(m+1)) for m in range(1,r+1))


def load(name,p,r,raw,upper):
    text = saved_block(name)
    assert text == "\n".join(text.splitlines())+"\n", f"{name} has changed line endings"
    probe, first, second = text.splitlines()
    total = int(probe.split()[3])
    c,h = (F(x.split()[-1]) for x in (first,second))
    assert probe == f"{name} r={r} tensor {total} {least_cell(p,r)}"
    assert first == f"{name} r={r} exact {c}"
    assert second == f"{name} r={r} ignoring target acceptance {h}"
    assert F(total, p.n*(p.D*p.n)**r)**p.K == raw[r]
    den = p.n**p.K*(accepted(p)*p.D**p.K)**r
    assert den%c.denominator == den%h.denominator == 0
    assert 0 < c <= h <= upper[r]
    return (c,h), ["CHECKED saved "+line for line in text.splitlines()]


POINT = (-1, 2, -3, 4, 5)


def probe(data, width):
    """An entire tensor sum, its lowest cell and a mixed polynomial evaluation."""
    sample = data
    for x in POINT:
        sample = collapse(sample, width, x)
    assert len(sample) == 1
    return f"intro r=4 tensor {sum(data)} {data[0]} {sample[0]}"


def read_saved(text, raw, bound):
    """Recompute the saved probes by contracting before summation over leaf sets."""
    p = PUBLISHED["intro"][0]
    P = sizes(p.t, p.k)[p.k]
    low = next(i for i, x in enumerate(P) if x)
    def value(v, x):
        return sum(y*x**j for j, y in enumerate(v[low:]))
    smallest = sample = 0
    for m, target, history in local_terms(p.t, p.k, p.D):
        smallest += m * target[low] * history[low]**4
        sample += m * value(target, POINT[-1]) * prod(value(history, x) for x in POINT[:-1])
    # Raw coverage is the fourth power of the normalized one-coordinate count.
    line, joint, ambient = text.splitlines()
    total = int(line.split()[3])
    assert line == f"intro r=4 tensor {total} {smallest} {sample}"
    assert F(total, p.n * (p.D*p.n)**4)**p.K == raw
    a, b = F(joint.split()[-1]), F(ambient.split()[-1])
    assert joint == f"intro r=4 exact {a}"
    assert ambient == f"intro r=4 ignoring target acceptance {b}"
    den = p.n**p.K * (accepted(p)*p.D**p.K)**4
    assert den % a.denominator == den % b.denominator == 0 and 0 < a <= b <= bound
    return a, b


def record(name):
    p = PUBLISHED[name][0]
    if name == "intro":
        r = 4
        header = []
        c, h = four_coordinates(p, r, lambda a, n: header.append(probe(a, n)))
        first = header[0]
    elif name in ("256-24", "128-24"):
        r = 2 if name == "256-24" else 3
        data = two_tensor(p) if r == 2 else three_tensor(p)
        c, h = integrate(p, r, data) if r == 2 else triple_pair(p, data)
        first = f"{name} r={r} tensor {sum(data)} {data[0]}"
        raw, upper = independent_curves(*p[:4], r+1)
        assert F(sum(data), p.n*(p.D*p.n)**r)**p.K == raw[r]
        assert 0 < c <= h <= upper[r]
    else:
        r = 3
        count = compute if name == "192s" else projective_count
        total, cell, c, h = count(p, r)
        first = f"{name} r={r} tensor {total} {cell}"
    return (f"{first}\n{name} r={r} exact {c}\n"
            f"{name} r={r} ignoring target acceptance {h}\n")


if __name__ == "__main__":
    choices = ("intro",) + SAVED
    if len(sys.argv) != 2 or sys.argv[1] not in choices:
        sys.exit("usage: python3 -B counts.py " + "|".join(choices))
    name = sys.argv[1]
    run = record(name)
    sys.stdout.write(run)
    if run != saved_block(name):
        sys.exit(f"Saved count differs for {name}.")
