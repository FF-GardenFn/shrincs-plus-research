"""The BPORS+FP rows in Ren, Zhang and Yu, ePrint 2026/1328, and finite controls."""
from math import comb
from typing import NamedTuple


class Params(NamedTuple):
    K: int
    B: int
    t: int
    k: int
    m_max: int

    @property
    def D(self):
        return 1 << self.B

    @property
    def n(self):
        return comb(self.t, self.k)

    @property
    def budget(self):
        return self.m_max - self.K * self.B

    @property
    def omega(self):
        return (self.D * self.n) ** self.K


PAPER = "Ren, Zhang and Yu, ePrint 2026/1328"
TABLE1 = PAPER + ", §1.1, Table 1, PDF p. 4"
TABLE2 = PAPER + ", §5.1, Table 2, PDF p. 16"
TABLE4 = PAPER + ", §5.2, Table 4, PDF p. 18"
PUBLISHED = {
    # Parameters use the column order in the tables. Last column is the printed rate.
    "intro":  (Params(4, 7, 132, 5, 87), TABLE1, None),
    "128s":   (Params(5, 6, 33 * 2**2, 4, 96), TABLE2, "2.37e-5"),
    "128f":   (Params(8, 1, 2**7, 5, 151), TABLE2, "4.39e-3"),
    "192s":   (Params(6, 8, 2**7, 5, 141), TABLE2, "7.10e-6"),
    "192f":   (Params(9, 3, 7 * 2**4, 5, 178), TABLE2, "1.01e-3"),
    "256s":   (Params(7, 7, 35 * 2**3, 5, 194), TABLE2, "3.66e-6"),
    "256f":   (Params(9, 3, 29 * 2**3, 5, 218), TABLE2, "2.93e-4"),
    "128-24": (Params(2, 13, 23 * 2**5, 7, 77), TABLE4, "2.20e-8"),
    "192-24": (Params(2, 13, 17 * 2**9, 8, 134), TABLE4, "1.20e-8"),
    "256-24": (Params(3, 13, 27 * 2**7, 8, 185), TABLE4, "1.29e-8"),
}

TOY = Params(2, 1, 4, 2, 5)

# Same shape of child tree at different budgets, plus a left-filled example.
CONTROLS = {
    "loose": TOY._replace(m_max=6),
    "note": TOY,
    "tight": TOY._replace(m_max=4),
    "pair8": Params(2, 1, 8, 2, 6),
    "pair16": Params(2, 1, 16, 2, 8),
    "pair32": Params(2, 1, 32, 2, 10),
    "left18": Params(3, 2, 12, 3, 18),
    "left16": Params(3, 2, 12, 3, 16),
    "mid32": Params(3, 2, 32, 3, 32),
    "mid26": Params(3, 2, 32, 3, 26),
    "mid20": Params(3, 2, 32, 3, 20),
}
