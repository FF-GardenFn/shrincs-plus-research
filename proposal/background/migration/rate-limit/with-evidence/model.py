"""One original. Heights are offsets from T. Tuples are immutable branch snapshots.

At a block opening, lock means that the current return was born this period.
A release escrow is (remaining window, amount, optional interval start).
In one block those lifetimes are unique. The decreasing balance identifies
the successor on one branch. Cross-branch transactions must be rebuilt.
"""
from typing import NamedTuple


class Invalid(ValueError):
    pass


def require(ok):
    if not ok:
        raise Invalid("invalid transition")


class Rule(NamedTuple):
    kind: str                  # R0, Rb, G (gather), I (individual), C, H, L
    net: bool                  # coin fee permitted on a release
    V: int
    q: int
    P: int
    W: int
    v: int

    @property
    def escrow(self):
        return self.kind not in ("R0", "Rb")

    @property
    def name(self):
        return self.kind + (("-" if self.net else "+") if self.escrow else "")


class State(NamedTuple):
    x: int                     # V for U, 0 for no successor
    lock: bool = False
    link: bool = False         # successor authenticates U
    pieces: tuple = ()
    wait: int = 0              # H only, blocks until a notice pays out
    d: int = 0                 # evidence payments (C reads this counter)
    a: int = 0                 # released to key destinations
    f: int = 0                 # coin fees only


# Actions. R has (charge, coin part of fee), E has (life, amount).
# S and H have (balance,0). G binds the entire current input set.
DIRECT = ("D", 0, 0)


def funding(coin_in, coin_out, coin_fee, sponsor, sponsor_fee):
    """Fresh ordinary input, change, and one fee. Return the net coin debit."""
    require(0 <= sponsor_fee <= sponsor and coin_fee >= 0)
    change = sponsor - sponsor_fee
    fee = sponsor_fee + coin_fee
    require(coin_in + sponsor == coin_out + change + fee)
    return fee - sponsor + change


def positional(x, cap, locked, outputs):
    """Single protected input first. A zero return is represented by absence."""
    require(not locked and all(value > 0 for script, value in outputs))
    c = outputs[0][1] if outputs and outputs[0][0] == "S" else 0
    require(0 < x - c <= cap)
    return c


def release(r, s, amount, fee, sponsor=0, sponsor_fee=0):
    require(0 <= fee <= amount and (r.net or not fee))
    c = s.x - amount
    z = amount - fee
    outs = (("S", c),) if c else ()
    if z:
        outs += (("E" if r.escrow else "A", z),)
    require(positional(s.x, r.q, s.lock, outs) == c)
    funding(s.x, c + z, fee, sponsor, sponsor_fee)
    esc = s.pieces
    if r.escrow and z:
        # L keeps the start of [c,c+z). No global paid counter in L.
        esc += ((r.W, z, c if r.kind == "L" else 0),)
    return State(c, bool(c), bool(c and r.kind != "R0"), esc, 0, s.d,
                 s.a + (0 if r.escrow else z), s.f + fee)


def targets(r, s):
    """The public proof is fixed. Return the currently buildable spends."""
    if s.x == r.V:
        return (DIRECT,)
    if r.kind == "R0":
        return ()
    if r.kind == "G":
        total = s.x + sum(z for _, z, _ in s.pieces)
        if (s.x and not s.link) or total < r.v:
            return ()
        return (("G", s.x, s.pieces),)
    ans = [("E", life, z) for life, z, _ in s.pieces]
    if s.x and s.link and not s.wait:
        ans.append(("H" if r.kind == "H" else "S", s.x, 0))
    return tuple(ans)


def claim(r, s, tx, sponsor=0, sponsor_fee=0):
    """Excess over the signed payment in D/G/C/L is reserved as coin fee.
    The presenter's additional fee is always paid from the sponsor.
    """
    require(tx in targets(r, s))
    op, arg, _ = tx
    if op == "H":
        funding(0, 0, 0, sponsor, sponsor_fee)
        return s._replace(wait=r.W)
    base = 0
    if op == "E":
        item, = (e for e in s.pieces if e[0] == arg)
        _, amount, base = item
        out = s._replace(pieces=tuple(e for e in s.pieces if e != item))
    elif op == "G":
        amount = s.x + sum(z for _, z, _ in s.pieces)
        out = State(0, d=s.d, a=s.a, f=s.f)
    else:
        amount = s.x
        out = s._replace(x=0, lock=False, link=False)
    if op in ("D", "G"):
        pay = r.v
    elif r.kind == "C":
        pay = min(amount, r.v - s.d)
    elif r.kind == "L":
        pay = max(0, min(amount, r.v - base))
    else:
        pay = amount
    require(0 <= pay <= amount)
    funding(amount, pay, amount - pay, sponsor, sponsor_fee)
    return out._replace(d=s.d + pay, f=s.f + amount - pay)


def apply(r, s, tx, shown=True):
    if tx[0] == "R":
        return release(r, s, tx[1], tx[2])
    require(shown)
    return claim(r, s, tx)


def proposals(r, s, shown=True):
    if s.x and not s.lock:
        for amount in range(1, min(s.x, r.q) + 1):
            for fee in range(1 + (min(2, amount) if r.net else 0)):
                yield ("R", amount, fee)
    if shown:
        yield from targets(r, s)


def opening(r, s, phase):
    """Advance from the preceding close. Maturity is irreversible on this branch."""
    esc = s.pieces
    paid = 0
    if esc:
        if esc[0][0] == 1:
            paid = esc[0][1]
            esc = esc[1:]
        esc = tuple((life - 1, z, base) for life, z, base in esc)
    if s.wait == 1:
        return State(0, False, False, esc, 0, s.d + s.x, s.a + paid, s.f)
    return State(s.x, bool(phase and s.lock), s.link, esc, max(s.wait - 1, 0),
                 s.d, s.a + paid, s.f)


def audit(r, s):
    assert min(s.x, s.d, s.a, s.f, s.wait) >= 0
    assert s.x + s.d + s.a + s.f + sum(z for _, z, _ in s.pieces) == r.V
    assert s.d <= r.V and (s.d <= r.v or r.kind in ("I", "H"))
    assert s.link == (0 < s.x < r.V and r.kind != "R0"), "lost reference"
    assert not s.lock or 0 < s.x < r.V
    assert not s.wait or (r.kind == "H" and s.link and s.wait <= r.W)
    prev = 0
    for life, z, base in s.pieces:
        assert r.escrow and prev < life <= r.W and 0 < z <= r.q
        assert 0 <= base <= r.V - z
        prev = life


def loss(r, s):
    return s.a + max(0, s.f - (r.V - r.v))


def obligations(r, s):
    """One clock per outstanding transaction, in order, successor last."""
    if r.kind == "G":
        return int(bool(targets(r, s)))
    return len(s.pieces) + int(s.x == r.V or (s.link and not s.wait))


def clocks(r, k, start, end, nxt, ages):
    """Return next ages, or None when a continuously valid spend was censored.
    Conflict spends an input, destroying that particular transaction. A child
    can be included now but is first outstanding next opening. k=-1 additionally
    requires all possible claims, including children, before close.
    """
    if k == -1:
        return None if targets(r, end) else (0,) * obligations(r, nxt)
    if r.kind == "G":
        same = bool(ages and start.x == end.x and start.pieces == end.pieces)
        if same and ages[0] >= k:
            return None
        if not obligations(r, nxt):
            return ()
        return (ages[0] + 1 if same and len(nxt.pieces) == len(end.pieces) else 0,)
    # C pays min(z,v-d). With several live inputs a different claim can
    # change the required output of an unspent input. That transaction
    # then ceases to be valid even though its outpoint survives.
    def changed(z):
        return (r.kind == "C" and start.d != end.d and
                min(z, r.v - start.d) != min(z, r.v - end.d))

    out = []
    for life, z, base in end.pieces:
        if life == r.W or changed(z):
            age = 0
        else:
            age = ages[start.pieces.index((life, z, base))] + 1
            if age > k:
                return None
        if life > 1:
            out.append(age)
    if end.x == r.V or (end.link and not end.wait):
        age = ages[-1] + 1 if end.x == start.x and not changed(end.x) else 0
        if age > k:
            return None
        out.append(age)
    return tuple(out)


def connect(r, prev, h, block, shown=True):
    s = opening(r, prev, h % r.P)
    for tx in block:
        s = apply(r, s, tx, shown)
    return s


def restore(s, defect=""):
    if defect == "forget" and s.link:
        return s._replace(link=False)
    return s


class Chain:
    """Closes stored separately from opening settlements. Evidence stays public."""
    def __init__(self, r):
        self.r = r
        self.views = [State(r.V)]
        self.blocks = []

    def append(self, block):
        out = connect(self.r, self.views[-1], len(self.blocks), block)
        self.views.append(out)
        self.blocks.append(tuple(block))

    def replace(self, depth, blocks, defect=""):
        require(1 <= depth <= min(len(self.blocks), max(self.r.P, self.r.W) + 1))
        cut = len(self.blocks) - depth
        states = self.views[:cut + 1]
        states[-1] = restore(states[-1], defect)
        blocks = list(map(tuple, blocks))
        for h, block in enumerate(blocks, cut):
            states.append(connect(self.r, states[-1], h, block))
        self.views, self.blocks = states, self.blocks[:cut] + blocks
