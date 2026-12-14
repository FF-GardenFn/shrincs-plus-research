"""Unspent pools and block transitions for the first search."""

from typing import NamedTuple


class Rule(NamedTuple):
    name: str
    n: int
    p: int
    fees: bool = True


class Fields(NamedTuple):
    original: int
    first: int = -1
    used: int = 0


class Meter(NamedTuple):
    limit: int
    used: int = 0


class Once(NamedTuple):
    limit: int
    born: int = -1  # existing coin height, before activation


class Pool(NamedTuple):
    script: str
    values: tuple
    fields: tuple = ()  # B and C, one record per output
    meter: Meter | None = None  # D and E
    once: Once | None = None  # F
    free: bool = False


class Tx(NamedTuple):
    inputs: tuple  # (pool position, output position) pairs in the current view
    pay: int       # sum sent away, with destinations projected out
    fee: int
    change: tuple = ()
    script: str = "S"  # actual script of the proposed change
    signed: bool = True


class Deposit(NamedTuple):
    value: int
    script: str = "S"


class Invalid(ValueError):
    pass


def ceiling(value, n):
    return (value + n - 1) // n


def activate(rule, outputs):
    """Assign the pools from the existing (script, value) outputs in chain order."""
    if rule.name not in ("A", "B", "C", "D", "E", "F") or min(rule.n, rule.p) < 1:
        raise Invalid("policy")
    buckets = []
    for script, value in outputs:
        if type(value) is not int or value <= 0:
            raise Invalid("activation value")
        if rule.name in ("A", "D"):
            for s, values in buckets:
                if s == script:
                    values.append(value)
                    break
            else:
                buckets.append((script, [value]))
        else:
            buckets.append((script, [value]))
    pools = []
    for script, values in buckets:
        fields = (Fields(values[0]),) if rule.name in ("B", "C") else ()
        q = ceiling(sum(values), rule.n)
        meter = Meter(q) if rule.name in ("D", "E") else None
        once = Once(q) if rule.name == "F" else None
        pools.append(Pool(script, tuple(sorted(values)), fields, meter, once))
    return tuple(pools)


def deposit(rule, view, event):
    """Project a valid external payment into this view."""
    if type(event.value) is not int or event.value <= 0:
        raise Invalid("deposit")
    for i, pool in enumerate(view):
        if pool.script == event.script and (pool.free or rule.name == "D"):
            values = tuple(sorted(pool.values + (event.value,)))
            return view[:i] + (pool._replace(values=values),) + view[i + 1:]
    return view + (Pool(event.script, (event.value,), free=True),)


def reshape(pool, tx, single):
    """Check one pool's actual prevouts and conservation before testing the debit."""
    if tx.signed is not True or (tx.change and tx.script != pool.script):
        raise Invalid("authority")
    if any(type(x) is not int or x < 0 for x in (tx.pay, tx.fee) + tx.change):
        raise Invalid("amount")
    if 0 in tx.change or (single and len(tx.change) > 1):
        raise Invalid("successors")
    indices = {i for _, i in tx.inputs}
    if len(indices) != len(tx.inputs) or any(
        type(i) is not int or not 0 <= i < len(pool.values) for i in indices
    ):
        raise Invalid("prevouts")
    taken = tuple(pool.values[i] for i in indices)
    kept = tuple(x for i, x in enumerate(pool.values) if i not in indices)
    if sum(taken) != tx.pay + tx.fee + sum(tx.change):
        raise Invalid("conservation")
    return taken, tuple(sorted(kept + tx.change))


def allowance(rule, pool, taken, height):
    if pool.free:
        return sum(taken)
    if rule.name == "A":
        return sum(ceiling(v, rule.n) for v in taken)
    if pool.fields:
        f = pool.fields[0]
        return ceiling(f.original, rule.n) - f.used
    if pool.once:
        if pool.once.born // rule.p >= height // rule.p:
            raise Invalid("already spent this period")
        return pool.once.limit
    return pool.meter.limit - pool.meter.used


def debit(rule, tx):
    return tx.pay + (tx.fee if rule.fees else 0)


def install(pool, after, height, charge):
    """Write only consensus-derived records, including on unspent siblings."""
    if pool.fields:
        f = pool.fields[0]
        first = height if f.first == -1 else f.first
        records = (Fields(f.original, first, f.used + charge),) * len(after)
        return Pool(pool.script, after, records)
    if pool.meter:
        meter = Meter(pool.meter.limit, pool.meter.used + charge)
        return Pool(pool.script, after, meter=meter)
    if pool.once:
        return Pool(pool.script, after, once=Once(pool.once.limit, height))
    return pool._replace(values=after)


def apply(rule, view, height, tx):
    if isinstance(tx, Deposit):
        return deposit(rule, view, tx)
    if not isinstance(tx, Tx) or not tx.inputs:
        raise Invalid("missing inputs")
    key = tx.inputs[0][0]
    if type(key) is not int or not 0 <= key < len(view):
        raise Invalid("pool")
    if any(type(k) is not int or k != key for k, _ in tx.inputs):
        raise Invalid("mixed pools")
    pool = view[key]
    taken, after = reshape(pool, tx, rule.name in ("C", "F") and not pool.free)
    if pool.once and tx.pay + tx.fee == 0:
        raise Invalid("empty withdrawal")
    charge = debit(rule, tx)
    if charge > allowance(rule, pool, taken, height):
        raise Invalid("allowance")
    updated = install(pool, after, height, charge)
    return view[:key] + (updated,) + view[key + 1:]


def reset(pool):
    if pool.fields:
        f = pool.fields[0]
        return pool._replace(fields=(Fields(f.original, f.first),) * len(pool.values))
    if pool.meter:
        return pool._replace(meter=Meter(pool.meter.limit))
    return pool


def connect(rule, view, height, block):
    if height % rule.p == 0:
        view = tuple(map(reset, view))
    for tx in block:
        view = apply(rule, view, height, tx)
    return view


class Chain:
    def __init__(self, rule, outputs):
        self.rule = rule
        self.outputs = tuple(outputs)
        self.blocks = []
        self.views = [activate(rule, self.outputs)]

    @property
    def tip(self):
        return self.views[-1]

    def append(self, block):
        block = tuple(block)
        view = connect(self.rule, self.tip, len(self.blocks), block)
        self.blocks.append(block)
        self.views.append(view)

    def reorg(self, k, replacement):
        if not 1 <= k <= min(len(self.blocks), self.rule.p + 1):
            raise Invalid("depth")
        height = len(self.blocks) - k
        blocks, views = [], []
        view = self.views[height]
        for block in replacement:
            blocks.append(tuple(block))
            view = connect(self.rule, view, height + len(views), blocks[-1])
            views.append(view)
        self.blocks[height:] = blocks
        self.views[height + 1:] = views

    def replay(self):
        view = activate(self.rule, self.outputs)
        for h, block in enumerate(self.blocks):
            view = connect(self.rule, view, h, block)
        return view
