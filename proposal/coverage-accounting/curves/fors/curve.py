"""Uniform indices among t leaves per tree, including non-dyadic sizes."""
from fractions import Fraction


def coverage(t, k, r):
    assert t >= 2 and k >= 1 and r >= 0
    d = t**r
    return Fraction((d - (t-1)**r)**k, d**k)


def sign(t, k, r):
    """Enclose ((t-1)/t)**r by repeated squaring with directed rounding."""
    assert t >= 2 and k >= 1 and r >= 0
    bits = max(128, t.bit_length())
    while True:
        scale = 1 << bits
        lower = upper = scale
        x, y = scale - (scale+t-1)//t, scale - scale//t
        n = r
        while n:
            if n & 1:
                lower = lower*x >> bits
                upper = (upper*y + scale-1) >> bits
            x, y = x*x >> bits, (y*y + scale-1) >> bits
            n >>= 1

        def num(z, j):
            return (scale*t*t - z*(t-1)**j * t**(2-j))**k

        if num(upper, 2) + num(upper, 0) > 2*num(lower, 1):
            return 1
        if num(lower, 2) + num(lower, 0) < 2*num(upper, 1):
            return -1
        bits *= 2


def last_positive(t, k):
    if k == 1:
        return -1
    lo, hi = 0, 1
    while sign(t, k, hi) > 0:
        lo, hi = hi, 2*hi
    while lo+1 < hi:
        mid = (lo+hi)//2
        if sign(t, k, mid) > 0:
            lo = mid
        else:
            hi = mid
    assert sign(t, k, lo) == 1 and sign(t, k, lo+1) == -1
    return lo
