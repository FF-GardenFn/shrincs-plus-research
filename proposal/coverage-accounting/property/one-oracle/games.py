"""Exact transcript search on small random functions. All rewards are world counts."""
from fractions import Fraction
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Assertions must be enabled")

UNKNOWN = -1


def optimum(selector, keys, messages, leaves, queries, full=False, policy=False):
    """One tree. A signing reply is just the selected key. See PROOFS §7.

    In full mode enumerate all function tables at each stopping decision.
    Otherwise only complete signed rows, and quotient out leaf permutations.
    With policy=True, also return a function of (signed, known) giving a
    maximizing move. Cell index = message * keys + key, both zero-based.
    known contains UNKNOWN or a raw digest code for each cell. For prefixes
    use prefix * leaves + leaf. For pruning code the invalid result as leaves.
    signed is the tuple of selected cell indices, in order, with repeats.
    Moves are ("query", cell), ("sign", message) or ("output", cell).
    """
    actions = {} if policy else None
    assert selector in ("uniform", "prefix", "private", "counter")
    assert keys in (1, 2) and leaves >= 1
    prefix = selector == "prefix"
    prune = selector in ("private", "counter")
    alphabet = (2 if prefix else 1) * leaves + int(prune)
    slots = 2 if prefix else 1
    coins = 1 if selector == "counter" else keys
    cells = tuple(range(keys * messages))
    rows = tuple(tuple(range(m * keys, (m + 1) * keys)) for m in range(messages))
    total = alphabet ** len(cells) * coins ** slots
    empty = (UNKNOWN,) * len(cells)

    def valid(y):
        return not prune or y < leaves

    def normalize(known):
        if full:
            return known
        # Rename leaves in order of first appearance, separately in each prefix.
        names = [{} for _ in range(2 if prefix else 1)]
        out = []
        for y in known:
            if y == UNKNOWN or not valid(y):
                out.append(y)
            else:
                b = y // leaves
                out.append(b * leaves + names[b].setdefault(y, len(names[b])))
        return tuple(out)

    def multiplicity(table, signed):
        weight = coins ** (slots - len(signed))
        for pos, cell in enumerate(signed):
            row = rows[cell // keys]
            passing = [i for i in row if valid(table[i]) and (
                not prefix or not pos or table[i] // leaves == table[signed[0]] // leaves)]
            if not passing or cell not in passing:
                return 0
            if selector == "counter":
                if cell != passing[0]:
                    return 0
            else:
                # For one or two keys a uniform first choice and then the
                # other key gives exactly the first-hit distribution.
                weight *= coins // len(passing)
        return weight

    @lru_cache(None)
    def stopping(signed, known):
        if not signed:
            return 0, cells[0]
        active = {i for c in signed for i in rows[c // keys]}
        free = [i for i in cells if known[i] == UNKNOWN and (full or i in active)]
        outside = known.count(UNKNOWN) - len(free)
        copies = alphabet ** outside
        rewards = [0] * len(cells)
        table = list(known)
        for fill in product(range(alphabet), repeat=len(free)):
            for i, y in zip(free, fill):
                table[i] = y
            w = multiplicity(table, signed)
            if not w:
                continue
            seen = {table[c] for c in signed}
            for i in cells:
                if i in signed:
                    continue
                if table[i] == UNKNOWN:
                    rewards[i] += w * (copies // alphabet) * len(seen)
                elif table[i] in seen:
                    rewards[i] += w * copies
        best_output = max((i for i in cells if i not in signed),
                          key=rewards.__getitem__, default=0)
        return rewards[best_output], best_output

    @lru_cache(None)
    def best(signed, known):
        # No posterior normalization. The children of each action partition
        # the compatible worlds, apart from zero-payoff signing failures.
        result, output = stopping(signed, known)
        move = ("output", output)
        if len(signed) < slots:
            for message, row in enumerate(rows):
                candidate = sum(best(signed + (c,), known) for c in row)
                if candidate > result:
                    result, move = candidate, ("sign", message)
        if len(cells) - known.count(UNKNOWN) < queries:
            for c in cells:
                if known[c] == UNKNOWN:
                    candidate = sum(
                        best(signed, normalize(known[:c] + (y,) + known[c + 1:]))
                        for y in range(alphabet))
                    if candidate > result:
                        result, move = candidate, ("query", c)
        if actions is not None:
            actions[signed, known] = move
        return result

    good = best((), empty)
    states = best.cache_info().currsize
    best.cache_clear()
    stopping.cache_clear()
    assert 0 <= good <= total

    def choose(signed, known):
        return actions[tuple(signed), normalize(tuple(known))]

    answer = Fraction(good, total), states
    return answer + (choose,) if policy else answer
