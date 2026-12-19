"""Finite routing, outward dyadic bounds. All arrays are scaled integers."""
from dataclasses import dataclass
from fractions import Fraction
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")

BITS = 624
S = 1 << BITS


def up(a, b):
    return -(-a // b)


def pair_mass(Q, h, b, c):
    groups, rem = divmod(Q, c)
    return Fraction(((1 << b)-1)*(groups*comb(c, 2)+comb(rem, 2)), 1 << (2*h))


def power(a, den, n, s):
    """Enclose (a/den)^n, including n=0."""
    u, v, x, y = s, s, a*s//den, up(a*s, den)
    while n:
        if n & 1:
            u, v = u*x//s, up(v*y, s)
        n //= 2
        if n:
            x, y = x*x//s, up(y*y, s)
    return u, v


def repeat(size, h, b, n, length, s):
    """Power of one group by A (A^n)' = n A' A^n."""
    if not n or not size:
        return [s]+[0]*(length-1), [s]+[0]*(length-1)
    # A_j / A_0 and A_0 have small factored forms even for nearly
    # deterministic suffixes. The zero-suffix case is a two-point law.
    d = (1 << (h-b))-1
    den = 1 << (b+(h-b)*size)
    a0 = den - (1 << ((h-b)*size)) + d**size
    assert a0 > 0
    ratios = []
    for j in range(1, min(size+1, length)):
        if d or j == size:
            a = comb(size, j)*d**(size-j)
            x, rem = divmod(s*a, a0)
            ratios.append((j, x, x+bool(rem)))
    x, y = power(a0, den, n, s)
    low, high = [x], [y]
    for m in range(1, length):
        v = u = 0
        if m <= size*n:
            for j, a, z in ratios:
                if j > m:
                    break
                factor = (n+1)*j-m
                l, t = low[m-j], high[m-j]
                if t:
                    if factor >= 0:
                        v += factor*a*l
                        u += factor*z*t
                    else:
                        v += factor*z*t
                        u += factor*a*l
        low.append(max(0, v//(s*m)))
        high.append(min(s, up(u, s*m)))
    return low, high


def times(rows, last, size, s):
    result = []
    for side, (a, b) in enumerate(zip(rows, last)):
        terms = [(j, x) for j, x in enumerate(b[:size+1]) if x]
        out = []
        for r in range(len(a)):
            v = sum(x*a[r-j] for j, x in terms if j <= r)
            out.append(up(v, s) if side else v//s)
        result.append(out)
    return result


@dataclass
class Laws:
    Q: int
    h: int
    b: int
    c: int
    scale: int
    i: list
    g: list
    w: list
    itail: int
    gtail: int
    wtail: int

    @property
    def tail(self):
        return max(self.itail, self.gtail, self.wtail)

    def take(self, length):
        """Shorten an existing enclosure and charge all omitted mass."""
        assert 2 <= length <= len(self.i)
        return assemble(self.Q, self.h, self.b, self.c, self.scale,
                        self.i[:length], self.g[:length], self.w[:length-2])


def assemble(Q, h, b, c, s, i, g, w):
    tl = [limit - sum(a for a, _ in row) for limit, row in (
        (s, i), (s, g), (up(pair_mass(Q, h, b, c)*s, 1), w))]
    if len(i) > Q:
        tl = [0, 0, 0]
    assert min(tl) >= 0
    return Laws(Q, h, b, c, s, i, g, w, *tl)


def laws(Q, h, b, c, length, scale=S, plain=None):
    """P_i, P_g through length-1, w through length-3, and certified tails."""
    assert Q >= 0 and h >= 0 and 0 <= b <= h and c >= 1 and length >= 2 and scale > 0
    if h == 0:
        v = [(scale, scale) if r == Q else (0, 0) for r in range(length)]
        return assemble(Q, h, b, c, scale, v, v, [(0, 0)]*(length-2))
    if plain is None:
        plain = list(zip(*repeat(1, h, 0, Q, length, scale)))
    assert len(plain) == length
    if b == 0 or c == 1 or Q <= 1:
        return assemble(Q, h, b, c, scale, plain, plain, [(0, 0)]*(length-2))
    n, rem = divmod(Q, c)
    groups = repeat(c, h, b, n, length, scale)
    if rem:
        groups = times(groups, repeat(rem, h, b, 1, length, scale), rem, scale)
    shared = list(zip(*groups))
    l = u = x = y = 0
    w = []
    for r, ((a, z), (e, f)) in enumerate(zip(plain[:-2], shared)):
        l += e-z
        u += f-a
        x += l
        y += u
        w.append((max(0, x), y) if r <= Q-2 else (0, 0))
    assert all(0 <= a <= z for row in (plain, shared, w) for a, z in row)
    return assemble(Q, h, b, c, scale, plain, shared, w)


def adaptive(Q, h, b, c, digits=125, minimum=7):
    """Double the series or working precision until all tails and widths fit."""
    assert digits >= 0
    s = S
    m = min(Q+1, max(32, minimum, 3*(Q >> h)))
    m = max(m, minimum, 2)
    while True:
        law = laws(Q, h, b, c, m, s)
        if sum(y-x for row in (law.i, law.g, law.w) for x, y in row)*10**digits > s:
            s *= s
        elif law.tail*10**digits <= s:
            return law
        else:
            m = min(Q+1, m*2)
