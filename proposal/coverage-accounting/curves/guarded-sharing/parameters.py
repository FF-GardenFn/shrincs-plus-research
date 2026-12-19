"""Inputs from Ren and Yu, ePrint 2026/2502. The layer count is named layers."""
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, lru_cache
from typing import Tuple


@lru_cache(None)
def coefficient(caps, total):
    """Coefficient in (11), including for restricted capacities in (21)."""
    if total == 0:
        return 1
    if not caps:
        return 0
    return sum(coefficient(caps[1:], total - i)
               for i in range(min(caps[0], total) + 1))


@dataclass(frozen=True)
class Setting:
    name: str
    K: int
    B: int
    O: int
    layers: int
    caps: Tuple[int, ...]   # root-to-leaf sibling edges, then guard
    E: int
    threshold: int = 1 << 32
    cutoff: int = 24       # local owner count, Section 6, PDF p. 27

    def __post_init__(self):
        assert self.K >= 1 and self.layers >= 2 and self.L >= 1
        assert all(x > 0 and x & (x - 1) == 0 for x in (self.B, self.O))
        assert min(self.caps) >= 0 and 0 <= self.E <= sum(self.caps)
        assert 0 < self.threshold <= 1 << 32 and self.cutoff >= 1

    @property
    def L(self):
        return len(self.caps) - 1

    @property
    def t(self):
        return 1 << self.L

    @cached_property
    def N(self):
        return coefficient(self.caps, self.E)

    @cached_property
    def child_space(self):
        return self.O * (self.t * self.N) ** self.layers

    @cached_property
    def U(self):
        return (self.B * self.child_space) ** self.K

    @property
    def width(self):
        return (self.U - 1).bit_length()

    @property
    def tau(self):
        return Fraction(self.threshold * self.U, 1 << (32 + self.width))


PAPER = "Ren and Yu, ePrint 2026/2502"
PLAIN = Setting("plain", 1, 1, 4, 3, (0, 0), 0)
COMPONENT = Setting("component", 1, 16, 32, 5, (3,) * 8, 12, 112)
APPLICATIONS = (
    Setting("128s", 1, 1, 8, 10, (3,) * 5 + (6,), 8, 19 << 14),
    Setting("192s", 1, 1, 64, 12, (3,) * 6 + (6,), 9, 13 << 14),
    Setting("256s", 1, 1, 8, 17, (1,) + (3,) * 6, 8, 273 << 8),
    Setting("128f", 7, 2, 4, 5, (1, 1, 2), 2, 7 << 21),
    Setting("192f", 1, 1, 16, 34, (2, 2, 2, 4), 4, 69 << 16),
    Setting("256f", 6, 2, 8, 6, (1, 3, 3, 3), 4, 41 << 15, 28),
    Setting("128-24", 1, 32, 8, 5, (4,) * 8, 12, 82),
    Setting("192-24", 1, 64, 128, 8, (4,) * 8, 12, 104),
    Setting("256-24", 1, 256, 512, 11, (4,) * 8, 12, 208),
)
SETTINGS = (PLAIN, COMPONENT) + APPLICATIONS


def source(s):
    if s == PLAIN:
        return PAPER + ", §3.5, PDF pp. 12–13, Eq. (7)"
    if s == COMPONENT:
        return PAPER + ", §1, Table 1, PDF p. 3 and §6, PDF p. 27"
    return PAPER + ", §6, Table 5, PDF p. 24"
