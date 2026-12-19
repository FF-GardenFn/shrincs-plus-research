"""Sign checks and sufficient (not sharp) indices for eventual concavity."""
from fractions import Fraction as F
from math import comb

from curves import example
from draft import routing
from parameters import PLAIN


def onset(s, grant):
    size = s.B * max(s.O, s.t) * s.t
    guards = s.K * s.layers
    if grant:
        error = 2 * comb(guards, 2) + 2 * guards * 4 ** s.cutoff
    else:
        size *= s.N
        error = 2 * comb(guards * (s.L + 1), 2)
    # Smallest h with 2^h > error * size^2.
    return 2 * size * (error * size ** 2).bit_length()


def signs(s, all_curves):
    for c in all_curves.values():
        dd = [routing.second(c, r) for r in range(len(c) - 2)]
        if s == PLAIN:
            assert c == [example(r) for r in range(len(c))]
            assert min(dd[:4]) > 0 and max(dd[4:]) < 0
            def term(z):
                return (1 - z) ** 2 * z ** 6
            assert sum(map(term, (F(11, 16), F(21, 32), F(5, 8)))) < term(F(7, 8)) + 2 * term(F(3, 4))
        else:
            assert min(dd) > 0
    if s != PLAIN:
        first = next(r for r, (a, b) in enumerate(zip(all_curves["exact"], all_curves["paper bound"]))
                     if b > a)
        assert first == s.cutoff + 1
        return first
