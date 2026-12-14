"""Search mixed transactions. See README.md for the grid and reductions."""

from functools import cache
from itertools import combinations, permutations, product

from model2 import Chain, Invalid, Rule, Tx, activate, apply, begin, connect


LIMIT = 6
NS = (1, 2, 3, 4)
PS = (2, 3)
MODES = "F E A F0 One Shared Back Waive Funded Pair Paper Ratio Key Both".split()
FAULTS = {"A", "F0", "Back", "Waive", "Paper", "Key"}
BASE = {"A", "E", "F", "F0"}
MULTI = {"Pair", "Ratio", "Paper", "Key", "Both"}


def quota(v, n):
    return 1 + (v - 1) // n


def balances(view):
    return tuple(sum(line.coins) for line in view.lines)


def cases():
    for total in range(1, LIMIT + 1):
        for a in range(total // 2 + 1):
            values = (a, total - a) if a else (total,)
            for n in NS:
                yield values, n, tuple(("S", "K", v) for v in values)


def partitions(total, low=1):
    if not total:
        yield ()
    for x in range(low, total + 1):
        for rest in partitions(total - x, x):
            yield (x,) + rest


def selections(kind, parts):
    active = [i for i, row in enumerate(parts) if row]
    for i in active:
        if kind in {"split", "shared"}:
            for count in range(1, len(parts[i]) + 1):
                for js in combinations(range(len(parts[i])), count):
                    yield tuple((i, j) for j in js), (sum(parts[i][j] for j in js),)
        else:
            yield ((i, 0),), parts[i]
    if kind == "batch":
        for i, j in permutations(active, 2):
            yield ((i, 0), (j, 0)), (parts[i][0], parts[j][0])


def outputs(kind, change, pay, deposit):
    """Keep real slots. An interior full exit needs a nonmatching output."""
    if kind in {"split", "shared"}:
        if deposit and not pay:
            return None
        out = [("S", c) for c in change]
    else:
        last = len(change)
        while not deposit and last and not change[last - 1]:
            last -= 1
        holes = change[:last].count(0)
        if holes > pay:
            return None
        out = []
        for c in change[:last]:
            if c:
                out.append(("S", c))
            else:
                out.append(("W", pay - holes + 1))
                pay, holes = holes - 1, holes - 1
    if pay:
        out.append(("W", pay))
    if deposit:
        out.append(("S", deposit))
    return tuple(out)


def expected(parts, refs, change, split):
    rows = [[v for j, v in enumerate(row) if (i, j) not in refs]
            for i, row in enumerate(parts)]
    if split:
        rows[refs[0][0]].extend(change)
    else:
        for (i, _), v in zip(refs, change):
            if v:
                rows[i].append(v)
    return tuple(tuple(sorted(row)) for row in rows)


@cache
def proposals(kind, parts):
    result = []
    funds = (0,) if kind in {"strict", "split"} else range(3)
    for refs, xs in selections(kind, parts):
        high = sum(xs) + max(funds)
        if kind in {"split", "shared"}:
            changes = (c for t in range(high, -1, -1) for c in partitions(t))
        else:
            changes = product(range(high, -1, -1), repeat=len(xs))
        for change in changes:
            if sum(change) > high:
                continue
            coins = expected(parts, refs, change, kind in {"split", "shared"})
            loss = sum(xs) - sum(change)
            for b, fee in product(funds, range(3)):
                y = loss + b - fee
                if y < 0:
                    continue
                ins = refs + (((-1, 0),) if b else ())
                for d in range(y + 1 if b or kind == "batch" else 1):
                    out = outputs(kind, change, y - d, d)
                    if out is not None:
                        result.append((Tx(ins, out, fee), b, y, coins))
    return result


def shape(name):
    if name in {"A", "E"}:
        return "split"
    if name == "Shared":
        return "shared"
    if name in MULTI:
        return "batch"
    return "strict" if name in BASE else "one"


@cache
def edges(rule, view):
    parts = tuple(line.coins for line in view.lines)
    sources = [view, view._replace(free=(("O", 1),)), view._replace(free=(("O", 2),))]
    before = balances(view)
    distinct = {}
    for tx, b, y, coins in proposals(shape(rule.name), parts):
        try:
            after = apply(rule, sources[b], 0, tx)
        except Invalid:
            continue
        remaining = balances(after)
        assert tuple(row.coins for row in after.lines) == coins
        assert all(x >= z for x, z in zip(before, remaining))
        assert sum(v for _, v in after.free) == y == sum(before) - sum(remaining) + b - tx.fee
        for old, new in zip(view.lines, after.lines):
            assert (old.script, old.key, old.cap) == (new.script, new.key, new.cap)
        distinct.setdefault(after._replace(free=()), (tx, b))
    return tuple(distinct.items())


@cache
def ordered_outputs(total):
    if total == 0:
        return ((),)
    return tuple(((s, v),) + tail for v in range(1, total + 1)
                 for s in ("S", "W") for tail in ordered_outputs(total - v))


def crosscheck(rule, initial):
    """Try ungrouped ordered payments, including ordinary prevouts under S."""
    values = balances(initial)
    reached = set()
    count = 0
    for size in (1, 2):
        for ids in permutations(range(len(values)), size):
            protected = tuple((i, 0) for i in ids)
            for b, fee in product(range(3), repeat=2):
                view = initial._replace(free=(("S", b),) if b else ())
                refs = protected + (((-1, 0),) if b else ())
                total = sum(values[i] for i in ids) + b - fee
                if total < 0:
                    continue
                for out in ordered_outputs(total):
                    count += 1
                    try:
                        after = apply(rule, view, 0, Tx(refs, out, fee))
                    except Invalid:
                        continue
                    reached.add(after._replace(free=()))
    assert reached == {after for after, _ in edges(rule, initial)}
    return count


def boundary(rule, view):
    fresh = begin(rule, view, rule.p)
    assert all(not l.used for l in fresh.lines) and all(not u for _, _, u in fresh.meters)
    assert begin(rule, fresh, 2 * rule.p) == fresh
    return fresh._replace(lines=tuple(l._replace(born=-1) for l in fresh.lines))


def explore(rule, initial):
    """Close one block, then try every distinct next-period state to a fixed point."""
    values = balances(initial)
    limits = tuple(quota(v, rule.n) for v in values)
    key_limit = quota(sum(values), rule.n)
    found, seen = {}, set()
    todo = [(initial, values, ())]
    seen.add((initial, values))
    period = 0
    while todo:
        later = []
        for view, start, path in todo:
            fresh = boundary(rule, view)
            seed = fresh, balances(fresh)
            if seed not in seen:
                seen.add(seed)
                later.append((*seed, ()))
            for after, action in edges(rule, view):
                if (after, start) in seen:
                    continue
                seen.add((after, start))
                trail = path + (action,)
                todo.append((after, start, trail))
                lost = tuple(x - z for x, z in zip(start, balances(after)))
                if any(d > q for d, q in zip(lost, limits)):
                    found.setdefault("bound", (period, trail, lost))
                if sum(lost) > key_limit:
                    found.setdefault("aggregate", (period, trail, lost))
        period += 1
        todo = later
    return len(seen), found


def state_count(name, values, n):
    """Count possible pairs of opening balances and live remainders directly."""
    ways = [1] + [0] * LIMIT
    if name in {"A", "E", "Shared"}:
        for coin in range(1, LIMIT + 1):
            for v in range(coin, LIMIT + 1):
                ways[v] += ways[v - coin]
    else:
        ways = [1] * (LIMIT + 1)
    result = 1
    for v in values:
        limit = v if name == "A" else quota(v, n)
        result *= sum(ways[left] for start in range(v + 1)
                      for left in range(max(0, start - limit), start + 1))
    return result


def live(rule, roots, fee):
    """Distribute the extra units consecutively around the N periods."""
    plan = [[] for _ in range((rule.n + 1) * rule.p)]
    cursor = count = 0
    for i, (_, _, v) in enumerate(roots):
        base, extra = divmod(v, rule.n)
        left = v
        for t in range(rule.n):
            amount = base + int((t - cursor) % rule.n < extra)
            steps = (1,) * amount if rule.name == "A" else (amount,) if amount else ()
            for give in steps:
                left -= give
                ins = ((i, 0),) + (((-1, 0),) if fee else ())
                outs = ((("S", left),) if left else ()) + (("W", give),)
                plan[t * rule.p].append(Tx(ins, outs, fee))
                count += 1
        assert left == 0
        cursor += extra
    chain = Chain(rule, activate(rule, roots, (("O", 1),) * (count * fee)))
    for block in plan:
        chain.append(block)
    assert not any(balances(chain.views[rule.n * rule.p]))
    assert all(s == "W" for s, _ in chain.tip.free)
    assert sum(v for _, v in chain.tip.free) == sum(v for _, _, v in roots)
    return chain


def replay(chain):
    view = chain.views[0]
    for h, block in enumerate(chain.blocks):
        view = connect(chain.rule, view, h, block)
        assert view == chain.views[h + 1]


def forks(chain):
    count = 0
    branch = Chain(chain.rule, chain.views[0])
    for end, block in enumerate(chain.blocks, 1):
        branch.append(block)
        for k in range(1, min(end, chain.rule.p + 1) + 1):
            branch.replace(k, [()] * k)
            replay(branch)
            branch.replace(k, chain.blocks[end - k:end])
            assert branch.views == chain.views[:end + 1]
            count += 1
    return count


def reject(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return
    raise AssertionError(("accepted", args))


def probes(name):
    r = Rule(name, 2, 2)
    roots = (("S", "K", 2), ("T", "K", 3))
    v = activate(r, roots, (("O", 1),))
    one = Tx(((0, 0),), (("S", 1), ("W", 1)))
    for bad in (one._replace(signed=False), one._replace(fee=1), one._replace(fee=-1),
                Tx(((0, 0),) * 2, (("W", 4),)), Tx(((0, 0), (-1, 0)), (("S", 3),)),
                Tx(((0, 0),), (("S", 2), ("W", 0)))):
        reject(apply, r, v, 0, bad)
    if name != "Key":
        reject(apply, r, v, 0, one._replace(outputs=(("T", 1), ("W", 1))))
    deposit = Tx(((-1, 0),), (("S", 1),))
    paid = apply(r, v, 0, deposit)
    assert paid == v._replace(free=(("S", 1),))
    assert apply(r, paid, 0, deposit._replace(outputs=(("O", 1),))) == v
    pair = Tx(((0, 0), (1, 0), (-1, 0)), (("S", 1), ("T", 1), ("W", 3)), 1)
    if name in MULTI:
        assert balances(apply(r, v, 0, pair)) == (1, 1)
        reject(apply, r, v, 0, pair._replace(outputs=(("T", 1), ("S", 1), ("W", 3))))
        reject(apply, r, v, 0, pair._replace(signed=False))
        reject(apply, r, v, 0, pair._replace(outputs=(("S", 3), ("W", 2))))
    else:
        reject(apply, r, v, 0, pair)
        reject(apply, r, v, 0, pair._replace(inputs=pair.inputs[:2], fee=0))
    if name in BASE:
        reject(apply, r, v, 0, one._replace(inputs=((0, 0), (-1, 0)), fee=1))


def prefix_checks():
    one = Tx(((0, 0),), (("W", 1),))
    for name in ("E", "Shared", "Pair", "Both"):
        r = Rule(name, 2, 2)
        chain = Chain(r, activate(r, (("S", "K", 2),)))
        if name in {"E", "Shared"}:
            chain.append((Tx(one.inputs, (("S", 1), ("S", 1))), one))
        else:
            chain.append((one._replace(outputs=(("S", 1), ("W", 1))),))
        chain.append(())
        reject(chain.replace, 1, ((one,),))
        replay(chain)
        chain.append((one,))
        assert balances(chain.tip) == (0,)
    for name in ("Both", "Key"):
        r = Rule(name, 2, 2)
        roots = (("S", "K", 1), ("T", "K", 1))
        tx = Tx(((0, 0), (1, 0)), (("W", 2),))
        reject(apply, r, activate(r, roots), 0, tx)
        chain = Chain(r, activate(r, roots))
        chain.append((one,))
        chain.append(())
        reject(chain.replace, 1, ((one._replace(inputs=((1, 0),)),),))
        replay(chain)
        separate = activate(r, (roots[0], ("T", "J", 1)))
        assert balances(apply(r, separate, 0, tx)) == (0, 0)


def fee_checks():
    roots, free = (("S", "K", 2),), (("O", 2),)
    refs = ((0, 0), (-1, 0))
    mixed = Tx(refs, (("W", 2), ("S", 1)), 1)
    r = Rule("Back", 2, 2)
    after = apply(r, activate(r, roots, free), 0, mixed)
    assert balances(after) == (0,) and after.free == mixed.outputs
    for name in ("One", "Shared", "Pair", "Both"):
        r = Rule(name, 2, 2)
        v = activate(r, roots, free)
        reject(apply, r, v, 0, mixed)
        good = Tx(refs, (("S", 1), ("W", 1), ("S", 1)), 1)
        kept = apply(r, v, 0, good)
        assert balances(kept) == (1,) and kept.free == good.outputs[1:]
        spend = Tx(((-1, 1),), (("W", 1),))
        assert apply(r, kept, 0, spend).lines == kept.lines
        miner = Tx(refs, (("S", 1), ("W", 1)), 2)
        assert balances(apply(r, v, 0, miner)) == (1,)
        reject(apply, r, v, 0, Tx(refs, (("O", 2),), 2))


def exhibit(name, prop, witness):
    n, roots, (period, path, lost) = witness
    assert period == 0
    rule = Rule(name, n, 2)
    initial = activate(rule, roots, tuple(("O", b) for _, b in path if b))
    chain = Chain(rule, initial)
    chain.append(())
    chain.replace(1, (tuple(tx for tx, _ in path),))
    replay(chain)
    values = balances(initial)
    assert lost == tuple(x - z for x, z in zip(values, balances(chain.tip)))
    actions = [f"in={tx.inputs} ordinary={b} out={tx.outputs} fee={tx.fee}" for tx, b in path]
    print(f"COUNTEREXAMPLE {name} {prop} V={values} N={n} P=2 h=0 | "
          + " | ".join(actions) + f" | loss={lost}")


def sweep(name):
    probes(name)
    states = live_count = cuts = ordered = 0
    first = {}
    for values, n, roots in cases():
        rule = Rule(name, n, 2)
        initial = activate(rule, roots)
        if sum(values) <= 4:
            ordered += crosscheck(rule, initial)
        size, found = explore(rule, initial)
        if name in {"A", "F", "E", "One", "Shared", "Funded", "Pair", "Ratio"}:
            assert size == state_count(name, values, n), (name, values, n, size)
        states += size
        for prop, witness in found.items():
            first.setdefault(prop, (n, roots, witness))
        for p in PS:
            for fee in ((0,) if name in BASE else (0, 1)):
                chain = live(Rule(name, n, p), roots, fee)
                cuts += forks(chain)
                live_count += 1
    edges.cache_clear()
    assert ("bound" in first) == (name in FAULTS)
    assert ("aggregate" in first) == (name not in {"Key", "Both"})
    passed = "live, structural authority, replay"
    if "bound" not in first:
        passed += ", bound, no new authority, replacement bound"
    if "aggregate" not in first:
        passed += ", key ceiling"
    print(f"PROVED {name} {passed} | {states} states | {live_count} schedules | {cuts} forks")
    if "bound" in first:
        exhibit(name, "planted bound, authority, replacement", first["bound"])
    if name == "Pair":
        exhibit(name, "key ceiling", first["aggregate"])
    return ordered


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    print("PROVED grid covers 1 or 2 originals, total 1..6, N=1..4, P=2,3, ordinary and fee 0..2")
    print("PROVED fixed point with period-normalized heights. Every trace replaces an empty block.")
    prefix_checks()
    fee_checks()
    print("PROVED surviving prefix limits, ordinary deposit reuse and miner fee probes")
    ordered = sum(sweep(name) for name in MODES)
    print(f"PROVED initial protected outcomes agree on {ordered} ordered proposals through total 4")
    print("PROVED independent state counts agree for A, F, E, One, Shared, Funded, Pair and Ratio")
    print("PROVED detected Back (deposit), Waive (fee), Paper (two originals), Key (one key), A and F0")


if __name__ == "__main__":
    main()
