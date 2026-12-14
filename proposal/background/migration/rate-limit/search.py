"""Search pools of descendants. See README.md for the grid and reductions."""

from collections import deque
from functools import cache
from itertools import combinations, product

from model import (Chain, Deposit, Fields, Invalid, Pool, Rule, Tx, activate,
                   allowance, apply, ceiling, connect, debit, install, reshape)

MAX = 12
NS = range(1, 5)
PS = (2, 3)
PROPERTIES = ("bound", "idle", "live", "authority", "reorg", "rounding")


def partitions(total, slots, low=1):
    if total == 0:
        yield ()
    elif slots:
        for x in range(low, total + 1):
            for tail in partitions(total - x, slots - 1, x):
                yield (x,) + tail


def proposals(values, skip=None):
    """One representative per multiset of inputs and multiset of successors."""
    positions = [i for i in range(len(values)) if i != skip]
    seen = set()
    for size in range(1, len(positions) + 1):
        for indices in combinations(positions, size):
            taken = tuple(values[i] for i in indices)
            if taken in seen:
                continue
            seen.add(taken)
            inputs = tuple((0, i) for i in indices)
            for gross in range(sum(taken) + 1):
                for change in partitions(sum(taken) - gross, 3):
                    for fee in range(min(2, gross) + 1):
                        yield Tx(inputs, gross - fee, fee, change)


def expect_invalid(function, *args):
    try:
        function(*args)
    except Invalid:
        return
    raise AssertionError(("accepted", args))


def catalogue(total):
    """Check the shape factor of every edge, before applying the budget test."""
    shapes = {(total,)}
    todo = [(total,)]
    count = 0
    for values in todo:
        plain = Pool("S", values)
        inherited = Pool("S", values, (Fields(total, 0),) * len(values))
        merged = False
        for tx in proposals(values):
            count += 1
            _, after = reshape(plain, tx, False)
            gross = tx.pay + tx.fee
            assert sum(after) + gross == total and all(x > 0 for x in after)
            assert debit(Rule("E", 1, 2, False), tx) == tx.pay
            assert debit(Rule("E", 1, 2), tx) == gross
            b = install(inherited, after, 1, gross)
            assert b.fields == (Fields(total, 0, gross),) * len(after)
            if len(values) == 1 and len(tx.change) > 1:
                expect_invalid(reshape, plain, tx, True)
            if gross == 0:
                merged |= after == (total,)
                if after not in shapes:
                    shapes.add(after)
                    todo.append(after)
        assert merged
        for n in NS:
            a = allowance(Rule("A", n, 2), plain, values, 0)
            assert a == sum(ceiling(x, n) for x in values) <= total
    assert shapes == set(partitions(total, total))
    return len(shapes), count


def representative(rule, initial, left, used, locked=False):
    """A can reach all ones at zero cost. Other rules can use one whole input."""
    pool, = activate(rule, (("S", initial),))
    values = (1,) * left if rule.name == "A" else (left,) if left else ()
    height = -1 if pool.once and not locked else 0
    return (install(pool, values, height, used),)


def observed(pool):
    if pool.fields:
        return pool.fields[0].used
    return pool.meter.used if pool.meter else 0


@cache
def actions(rule, initial, left, used, locked=False):
    """All distinct positive (gross, charge) pairs from the shape class."""
    view = representative(rule, initial, left, used, locked)
    inputs = tuple((0, i) for i in range(len(view[0].values)))
    result = set()
    for gross in range(1, left + 1):
        change = (left - gross,) if left > gross else ()
        for fee in range(min(2, gross) + 1):
            tx = Tx(inputs, gross - fee, fee, change)
            try:
                pool, = apply(rule, view, 1, tx)
            except Invalid:
                continue
            charge = gross if rule.fees else gross - fee
            assert sum(pool.values) == left - gross and pool.script == "S"
            assert not pool.free
            if pool.meter or pool.fields:
                assert observed(pool) == used + charge
            if pool.meter:
                assert pool.meter.limit == ceiling(initial, rule.n)
            if pool.once:
                assert pool.once.limit == ceiling(initial, rule.n) and pool.once.born == 1
            if pool.fields:
                assert pool.fields == (Fields(initial, 0, used + charge),)
            result.add((gross, charge))
    return tuple(sorted(result))


@cache
def check_boundary(rule, initial, left, used, locked):
    view = representative(rule, initial, left, used, locked)
    once = connect(rule, view, rule.p, ())
    idle = connect(rule, once, 2 * rule.p, ())
    assert once == idle and observed(once[0]) == 0
    assert once == representative(rule, initial, left, 0, locked)
    if left:
        now = allowance(rule, once[0], once[0].values, rule.p)
        later = allowance(rule, idle[0], idle[0].values, 2 * rule.p)
        assert now == later


def closure(rule, initial, seeds):
    """State = balance, charge, independently observed gross, fresh supply left."""
    reached = set(seeds)
    todo = list(seeds)
    for left, used, gross, fresh in todo:
        locked = rule.name == "F" and gross > 0
        check_boundary(rule, initial, left, used, locked)
        for loss, charge in actions(rule, initial, left, used, locked):
            state = (left - loss, used + charge, gross + loss, fresh)
            if state not in reached:
                reached.add(state)
                todo.append(state)
        if fresh:
            view = representative(rule, initial, left, used)
            for amount in range(1, fresh + 1):
                new, = apply(rule, view, 1, Deposit(amount))
                assert new.meter == view[0].meter and sum(new.values) == left + amount
                state = (left + amount, used, gross, fresh - amount)
                if state not in reached:
                    reached.add(state)
                    todo.append(state)
    return frozenset(reached)


def dust_peak(rule, initial, layers, peak):
    """With a single successor, a return of one leaves at most one further unit."""
    if rule.name not in ("C", "F"):
        return peak  # split off one, then merge at zero cost
    best = 0
    for layer in layers:
        for left, used, gross, _ in layer:
            if left == 1 and (gross or rule.name == "C"):
                last = actions(rule, initial, 1, used, rule.name == "F")
                best = max(best, gross + int(bool(last)))
    return best


def explore(rule, initial, limit=MAX):
    """A whole block is a reflexive transitive closure. Only boundaries reset it."""
    fresh = limit - initial if rule.name == "D" else 0
    start = frozenset({(initial, 0, 0, fresh)})
    layers = [start]
    memo = {}
    for h in range((rule.n + 2) * rule.p):
        if h % rule.p == 0:
            seeds = frozenset((b, 0, 0, f) for b, _, _, f in layers[-1])
            if seeds not in memo:
                memo[seeds] = closure(rule, initial, seeds)
            layer = memo[seeds]
        layers.append(layer)
    # Rollback discards a suffix. Expand every fork prefix through all replacements.
    for fork in range(len(layers) - 1):
        alternate = layers[fork]
        for k in range(1, min(rule.p + 2, len(layers) - fork)):
            if (fork + k - 1) % rule.p == 0:
                seeds = frozenset((b, 0, 0, f) for b, _, _, f in alternate)
                alternate = memo[seeds]
            assert alternate == layers[fork + k]
    peak = max(g for layer in memo.values() for _, _, g, _ in layer)
    counted = max(u for layer in memo.values() for _, u, _, _ in layer)
    dust = dust_peak(rule, initial, memo.values(), peak)
    return peak, counted, dust, sum(map(len, memo.values()))


def direct(rule, initial, limit):
    """Cross-check without merging shapes, dropping heights or skipping blocks."""
    fresh = limit - initial if rule.name == "D" else 0
    ends = {(activate(rule, (("S", initial),)), fresh)}
    peak = counted = dust = 0
    for h in range((rule.n + 2) * rule.p):
        if h % rule.p == 0:
            states = {(connect(rule, v, h, ()), f, 0, 0, False) for v, f in ends}
        todo = list(states)
        for view, f, gross, used, unit in todo:
            peak = max(peak, gross)
            counted = max(counted, used)
            if unit:
                dust = max(dust, gross)
            txs = list(proposals(view[0].values))
            txs.extend(Deposit(i) for i in range(1, f + 1))
            for tx in txs:
                try:
                    after = apply(rule, view, h, tx)
                except Invalid:
                    continue
                if isinstance(tx, Deposit):
                    new = after, f - tx.value, gross, used, unit
                else:
                    lost = sum(view[0].values) - sum(after[0].values)
                    charge = lost if rule.fees else lost - tx.fee
                    new = after, f, gross + lost, used + charge, unit or 1 in tx.change
                if new not in states:
                    states.add(new)
                    todo.append(new)
        ends = {(v, f) for v, f, *_ in states}
    return peak, counted, dust


def roots(v, other):
    return (("S", v),) + ((("S", other),) if other else ())


def probes(rule, v, other):
    """Try invalid authority, foreign inputs, mixed change and fresh payments."""
    view = activate(rule, roots(v, other))
    i = view[0].values.index(v)
    roll = Tx(((0, i),), 0, 0, (v,))
    spend = Tx(roll.inputs, 1, 0, (v - 1,) if v > 1 else ())
    spent = apply(rule, view, 0, spend)
    if v > 1:
        expect_invalid(apply, rule, view, 0, spend._replace(script="T"))
    for bad in (spend._replace(signed=False), roll._replace(script="T"),
                roll._replace(pay=1), roll._replace(fee=-1, pay=1),
                roll._replace(change=(Fields(v),)), roll._replace(inputs=((0, -1),)),
                roll._replace(inputs=roll.inputs * 2, change=(2 * v,))):
        expect_invalid(apply, rule, view, 0, bad)
    if rule.name == "F":
        expect_invalid(apply, rule, view, 0, roll)
    elif rule.name in ("B", "C"):
        assert apply(rule, view, 0, roll)[0].fields == (Fields(v, 0),)
    if other:
        second = (0, 1 - i) if len(view) == 1 else (1, 0)
        merge = Tx(((0, i), second), 1, 0, (v + other - 1,))
        if rule.name in ("A", "D"):
            joined, = apply(rule, view, 0, merge)
            assert joined.values == (v + other - 1,) and joined.meter == spent[0].meter
        else:
            expect_invalid(apply, rule, view, 0, merge)
    paid = apply(rule, spent, 0, Deposit(1))
    if rule.name == "D":
        assert paid[0].meter == spent[0].meter
    else:
        assert paid[:-1] == spent and paid[-1].free
        fresh = apply(rule, view, 0, Deposit(1))
        mix = Tx(((0, i), (len(view), 0)), 1, 0, (v,))
        expect_invalid(apply, rule, fresh, 0, mix)
    foreign = apply(rule, view, 0, Deposit(1, "T"))
    mix = Tx(((0, i), (len(view), 0)), 1, 0, (v,))
    expect_invalid(apply, rule, foreign, 0, mix)


def live(rule, v, other):
    """Construct and replay a zero-fee witness from the actual activation coins."""
    chain = Chain(rule, roots(v, other))
    left = v
    for period in range(rule.n):
        budget = min(left, ceiling(v, rule.n))
        block = []
        view = connect(rule, chain.tip, period * rule.p, ())
        while budget:
            give = min(budget, ceiling(left, rule.n)) if rule.name == "A" else budget
            i = view[0].values.index(left)
            left -= give
            budget -= give
            tx = Tx(((0, i),), give, 0, (left,) if left else ())
            view = apply(rule, view, period * rule.p, tx)
            block.append(tx)
        chain.append(block)
        for _ in range(rule.p - 1):
            chain.append(())
    assert sum(tx.pay for b in chain.blocks for tx in b) == v
    assert sum(sum(p.values) for p in chain.tip) == other and chain.tip == chain.replay()


def forks(rule, v):
    """Exercise the concrete snapshot code at every cut and permitted depth."""
    horizon = (rule.n + 2) * rule.p
    plan = [()] * horizon
    left = v
    for h in range(rule.p - 1, horizon, rule.p):
        if left:
            left -= 1
            plan[h] = (Tx(((0, 0),), 1, 0, (left,) if left else ()),)
    chain = Chain(rule, roots(v, 0))
    count = 0
    for h, block in enumerate(plan):
        prefix = chain.tip
        for k in range(1, min(rule.p + 1, horizon - h) + 1):
            chain.append((Deposit(1),))
            for _ in range(k - 1):
                chain.append(())
            chain.reorg(k, plan[h:h + k])
            assert chain.tip == chain.replay()
            chain.reorg(k, ())
            assert chain.tip == prefix == chain.replay()
            count += 1
        chain.append(block)
    return count


def shortest(rule, v, other, test):
    """Breadth first in one block, holding any other activation output untouched."""
    q = ceiling(v, rule.n)
    start = activate(rule, roots(v, other))
    todo = deque([(start, 0, False, ())])
    seen = set()
    while todo:
        view, counted, dust, path = todo.popleft()
        key = view, counted, dust
        if key in seen:
            continue
        seen.add(key)
        values = view[0].values
        skip = values.index(other) if other else None
        for tx in proposals(values, skip):
            try:
                new = apply(rule, view, 0, tx)
            except Invalid:
                continue
            gross = v + other - sum(new[0].values)
            used = counted + debit(rule, tx)
            unit = dust or 1 in tx.change
            trace = path + (tx,)
            bad = {"gross": gross > q, "rounding": used > q,
                   "dust": unit and gross > q, "split": gross > q and
                   any(len(t.change) > 1 for t in trace)}
            if bad[test]:
                chain = Chain(rule, roots(v, other))
                chain.append(())
                chain.reorg(1, (trace,))
                assert chain.tip == new == chain.replay()
                return trace
            todo.append((new, used, unit, trace))
    raise AssertionError(("no concrete witness", rule, v, other, test))


def describe(rule, v, other, trace):
    view = activate(rule, roots(v, other))
    actions = []
    for tx in trace:
        take = tuple(view[k].values[i] for k, i in tx.inputs)
        view = apply(rule, view, 0, tx)
        actions.append(f"{take} pay {tx.pay} fee {tx.fee} return {tx.change}")
    lost = v + other - sum(view[0].values)
    return (f"V={v} N={rule.n} P={rule.p} other={other} h=0 | "
            + " | ".join(actions) + f" | gross {lost} > {ceiling(v, rule.n)}")


def sweep(name, fees):
    cases = {}
    states = cuts = witnesses = 0
    for total, n, p in product(range(1, MAX + 1), NS, PS):
        rule = Rule(name, n, p, fees)
        gross, counted, dust, size = explore(rule, total)
        states += size
        cuts += forks(rule, total)
        for v in range(1, total + 1):
            other = total - v
            probes(rule, v, other)
            live(rule, v, other)
            witnesses += 1
            if other and name not in ("A", "D"):
                continue  # separate pools were already searched at initial = v
            case = v, n, p, other
            for test, peak in (("gross", gross), ("dust", dust), ("rounding", counted)):
                if min(v, peak) > ceiling(v, n):
                    cases[test] = min(case, cases.get(test, case))
    return cases, states, cuts, witnesses


def report(name, fees):
    cases, states, cuts, witnesses = sweep(name, fees)
    tag = name + ("+" if fees else "0")
    traces = {}
    for test, (v, n, p, other) in cases.items():
        rule = Rule(name, n, p, fees)
        path = shortest(rule, v, other, test)
        keys = ("bound", "authority", "reorg") if test == "gross" else (test,)
        traces.setdefault(describe(rule, v, other, path), []).extend(keys)
    ok = [x for x in (*PROPERTIES, "dust") if not any(x in t for t in traces.values())]
    print(f"PROVED {tag} {', '.join(ok)} | {states} states | {cuts} forks | {witnesses} live")
    for trace, tests in traces.items():
        print(f"COUNTEREXAMPLE {tag} {', '.join(tests)} | {trace}")
    return cases


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    sizes = [catalogue(v) for v in range(1, MAX + 1)]
    print("PROVED V=1..12 N=1..4 P=2,3 periods=N+2 fee=0..2 successors=0..3 depth=1..P+1")
    print("PROVED + counts fees, 0 omits fees. Each failing block also replaces one empty block.")
    print(f"PROVED {sum(s for s, _ in sizes)} shapes, {sum(c for _, c in sizes)} structural proposals")
    for r, n, p, f, v in product("ABCDEF", NS, PS, (True, False), range(1, 5)):
        rule = Rule(r, n, p, f)
        assert direct(rule, v, 4) == explore(rule, v, 4)[:3], (rule, v)
    print("PROVED direct search through 4 units agrees on all three peaks in 384 cases")
    defect = Rule("A", 2, 2)
    trace = shortest(defect, 2, 0, "split")
    print("COUNTEREXAMPLE planted A+ split |", describe(defect, 2, 0, trace))
    results = {(r, f): report(r, f) for r, f in product("ABCDEF", (True, False))}
    assert results["A", True] and not results["E", True] and not results["F", True]
    print("PROVED selfcheck detected A+ and passed E+ and F+ on this grid")


if __name__ == "__main__":
    main()
