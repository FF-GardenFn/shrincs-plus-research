"""Ordered inputs and outputs, original balances and optional key limits."""

from typing import NamedTuple


class Invalid(ValueError):
    pass


class Rule(NamedTuple):
    name: str
    n: int
    p: int


class Line(NamedTuple):
    script: str
    key: str
    coins: tuple
    cap: int
    born: int = -1       # F family only
    used: int = 0        # E family only


class View(NamedTuple):
    lines: tuple         # stable original indices, including empty rows
    free: tuple = ()     # ordinary (script, value) coins
    meters: tuple = ()   # (key, cap, used) for Key and Both


class Tx(NamedTuple):
    inputs: tuple        # (line, index), with line -1 for ordinary coins
    outputs: tuple       # ordered (script, value), no supplied protection flags
    fee: int = 0
    signed: bool = True  # existing authorization for every input


SPLIT = {"A", "E", "Shared"}
STRICT = {"A", "E", "F", "F0"}
BATCH = {"Pair", "Ratio", "Paper", "Key", "Both"}
NAMES = STRICT | BATCH | {"One", "Shared", "Back", "Waive", "Funded"}


def cap(v, n):
    return (v + n - 1) // n


def require(ok):
    if not ok:
        raise Invalid()


def amounts(outputs):
    require(all(type(v) is int and v > 0 and type(s) is str and s for s, v in outputs))
    return sum(v for _, v in outputs)


def activate(rule, roots, free=()):
    require(rule.name in NAMES and all(type(x) is int and x > 0 for x in (rule.n, rule.p)))
    roots = tuple(roots)
    amounts(free)
    amounts([(s, v) for s, k, v in roots])
    lines = tuple(Line(s, k, (v,), cap(v, rule.n)) for s, k, v in roots)
    totals = {}
    if rule.name in {"Key", "Both"}:
        for _, key, v in roots:
            totals[key] = totals.get(key, 0) + v
    meters = tuple((k, cap(v, rule.n), 0) for k, v in totals.items())
    return View(lines, tuple(free), meters)


def collect(view, tx):
    require(tx.signed is True and tx.inputs and len(set(tx.inputs)) == len(tx.inputs))
    require(type(tx.fee) is int and tx.fee >= 0)
    grouped, spent = {}, set()
    total = ordinary = 0
    for i, j in tx.inputs:
        require(type(i) is int and type(j) is int and j >= 0)
        if i == -1:
            require(j < len(view.free))
            ordinary += view.free[j][1]
            spent.add(j)
        else:
            require(not spent and 0 <= i < len(view.lines) and j < len(view.lines[i].coins))
            grouped.setdefault(i, []).append(j)
            total += view.lines[i].coins[j]
    require(total + ordinary == amounts(tx.outputs) + tx.fee)
    left = tuple(o for j, o in enumerate(view.free) if j not in spent)
    return grouped, ordinary, left


def assign(name, lines, ids, ordinary, outputs):
    """Derive the protected outputs from the ordered scripts."""
    require(name in BATCH or len(ids) == 1)
    require(not ordinary or name not in STRICT)
    matched = {}
    if name not in BATCH and not ordinary:
        i, = ids
        matched = {j: i for j, (s, _) in enumerate(outputs) if s == lines[i].script}
    elif name == "Shared":
        i, = ids
        for j, (s, _) in enumerate(outputs):
            if s != lines[i].script:
                break
            matched[j] = i
    else:
        for j, i in enumerate(ids):
            if j < len(outputs) and outputs[j][0] == lines[i].script:
                matched[j] = i
    change = {i: [] for i in ids}
    outside = []
    for j, (s, v) in enumerate(outputs):
        if j in matched:
            change[matched[j]].append(v)
        else:
            outside.append((s, v))
    return change, tuple(outside)


def proportional(inputs, total):
    """Largest remainders, ties in input order."""
    den = sum(inputs)
    shares = [total * x // den for x in inputs]
    order = sorted(range(len(inputs)), key=lambda j: -(total * inputs[j] % den))
    for j in order[:total - sum(shares)]:
        shares[j] += 1
    return tuple(shares)


def charges(name, tx, ordinary, outside, script, inputs, losses):
    if name in {"Ratio", "Paper"}:
        shares = proportional(inputs, sum(losses))
        require(name == "Paper" or shares == losses)
        return shares
    if name == "Funded":
        require(ordinary == tx.fee)
        return (amounts(outside),)
    # Deliberately bad alternatives, kept separate from the balance calculation.
    if name == "Back":
        return (max(0, inputs[0] - sum(v for s, v in tx.outputs if s == script)),)
    if name == "F0" or (name == "Waive" and ordinary >= tx.fee):
        return (max(0, losses[0] - tx.fee),)
    return losses


def update(rule, line, indices, change, loss, charge, height):
    require(loss >= 0)
    coins = tuple(x for j, x in enumerate(line.coins) if j not in indices)
    values = tuple(sorted(coins + tuple(change)))
    if rule.name == "A":
        require(loss <= sum(cap(line.coins[j], rule.n) for j in indices))
        return line._replace(coins=values)
    if rule.name in SPLIT:
        require(line.used + charge <= line.cap)
        return line._replace(coins=values, used=line.used + charge)
    require(len(indices) == 1 and len(change) <= 1 and loss > 0)
    require(line.born // rule.p < height // rule.p)
    require(rule.name == "Key" or charge <= line.cap)
    return line._replace(coins=values, born=height)


def apply(rule, view, height, tx):
    grouped, ordinary, left = collect(view, tx)
    if not grouped:
        return view._replace(free=left + tx.outputs)
    lines = list(view.lines)
    ids = tuple(grouped)
    change, outside = assign(rule.name, lines, ids, ordinary, tx.outputs)
    inputs = tuple(sum(lines[i].coins[j] for j in grouped[i]) for i in ids)
    losses = tuple(x - sum(change[i]) for i, x in zip(ids, inputs))
    bills = charges(rule.name, tx, ordinary, outside, lines[ids[0]].script, inputs, losses)
    by_key = {}
    for i, loss, bill in zip(ids, losses, bills):
        line = lines[i]
        lines[i] = update(rule, line, grouped[i], change[i], loss, bill, height)
        by_key[line.key] = by_key.get(line.key, 0) + loss
    meters = tuple((k, q, u + by_key.get(k, 0)) for k, q, u in view.meters)
    require(all(u <= q for k, q, u in meters))
    return View(tuple(lines), left + outside, meters)


def begin(rule, view, height):
    if height % rule.p:
        return view
    lines = tuple(line._replace(used=0) for line in view.lines)
    return View(lines, view.free, tuple((k, q, 0) for k, q, _ in view.meters))


def connect(rule, view, height, block):
    view = begin(rule, view, height)
    for tx in block:
        view = apply(rule, view, height, tx)
    return view


class Chain:
    def __init__(self, rule, initial):
        self.rule = rule
        self.blocks = ()
        self.views = (initial,)

    @property
    def tip(self):
        return self.views[-1]

    def append(self, block):
        block = tuple(block)
        after = connect(self.rule, self.tip, len(self.blocks), block)
        self.blocks += (block,)
        self.views += (after,)

    def replace(self, depth, blocks):
        require(1 <= depth <= min(len(self.blocks), self.rule.p + 1))
        fork = Chain(self.rule, self.views[0])
        fork.blocks, fork.views = self.blocks[:-depth], self.views[:-depth]
        for block in blocks:
            fork.append(block)
        self.blocks, self.views = fork.blocks, fork.views
