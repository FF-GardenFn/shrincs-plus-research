"""BPORS-C+BFP parameters. Only the bottom component and the address law enter here."""
from dataclasses import dataclass
from functools import lru_cache
from math import comb


@lru_cache(None)
def depth_count(k, c, E):
    """Number of ordered k-tuples in [0,c] with sum E, Eq. (1)."""
    if E < 0 or E > k * c:
        return 0
    if k == 0:
        return 1
    return sum(depth_count(k - 1, c, E - d) for d in range(min(E, c) + 1))


@dataclass(frozen=True)
class Child:
    b: int
    t: int
    k: int
    c: int
    E: int

    def __post_init__(self):
        assert self.b >= 0 and self.t >= 2 and 1 <= self.k <= self.t
        assert self.c >= 0 and 0 <= self.E <= self.k * self.c

    @property
    def B(self):
        return 1 << self.b

    @property
    def N(self):
        return depth_count(self.k, self.c, self.E)

    @property
    def D(self):
        """Raw choices with a fixed bucket."""
        return comb(self.t, self.k) * self.N


@dataclass(frozen=True)
class Setting:
    name: str
    child: Child
    blocks: tuple
    h: int
    logQ: int
    tau: str
    exponent: str

    @property
    def K(self):
        return sum(s for s, L in self.blocks)

    @property
    def source(self):
        if self.logQ == 64:
            return 'Wang et al., ePrint 2026/2374, §5.2, Table 1, PDF p. 28'
        return 'Wang et al., ePrint 2026/2374, §5.3, Table 3, PDF p. 30'


PUBLISHED = (
    Setting('128s', Child(7, 16, 4, 6, 7), ((3, 13), (3, 14)), 63, 64, '4.54e-5', '128.547'),
    Setting('128f', Child(2, 26, 3, 2, 2), ((3, 22), (4, 28), (4, 28)), 66, 64, '2.43e-3', '128.044'),
    Setting('192s', Child(9, 15, 4, 6, 8), ((2, 9),) * 4, 63, 64, '4.93e-6', '192.290'),
    Setting('192f', Child(4, 16, 3, 4, 4), ((4, 22), (5, 27), (5, 27)), 66, 64, '4.42e-3', '192.347'),
    Setting('256s', Child(9, 18, 4, 6, 9), ((2, 11),) * 4 + ((2, 12),), 64, 64, '4.65e-6', '256.765'),
    Setting('256f', Child(5, 12, 3, 5, 5), ((1, 5), (4, 17), (4, 18), (4, 18), (4, 18)),
            68, 64, '8.73e-4', '257.209'),
    Setting('128-24', Child(15, 152, 7, 16, 32), ((2, 27),), 22, 24, '2.52e-8', '128.019'),
    Setting('192-24', Child(16, 152, 7, 16, 32), ((3, 47),), 21, 24, '6.03e-9', '192.001'),
    Setting('256-24', Child(17, 50, 6, 14, 25), ((5, 45),), 21, 24, '1.78e-9', '256.125'),
)
