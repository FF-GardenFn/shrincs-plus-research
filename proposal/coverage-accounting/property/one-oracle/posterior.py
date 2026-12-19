"""Independent key-only game solver, with options for testing stronger interfaces.

Sum over category vectors. Integrate unseen leaf labels without filling in
any table of hidden leaves. The same evaluator can replay a supplied policy.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def solve(kind, keys, messages, t, q, schedule=(0,), *, force=False, cap=None,
          relax=False, return_digest=False, policy=None):
    """A zero starts a group. A one follows its leader. See PROOFS sections 5, 7.

    force requires all slots. relax deletes the output pair from suppliers,
    allowing a previously selected output. return_digest adds free feedback.
    A policy is a callable in the format returned by games.optimum.
    """
    assert kind in ("uniform", "prefix", "private", "counter")
    assert not relax or kind == "uniform"
    assert schedule and schedule[0] == 0 and keys > 0 and t > 0
    assert cap is None or cap > 0
    categories = {"prefix": (0, 1), "uniform": (0,),
                  "private": (-1, 0), "counter": (-1, 0)}[kind]
    n = keys * messages
    slots = len(schedule)
    public = kind == "counter"
    # Each slot has an integer number of equally weighted outcomes, including
    # failures. Multiplication by scale clears all key lottery denominators.
    scale = 1 if public else (keys**cap if cap else lcm(*range(1, keys+1)))
    alphabet = sum(1 if c == -1 else t for c in categories)

    def likelihood(labels, selected):
        mass = scale**(slots - len(selected))
        for pos, cell in enumerate(selected):
            if not schedule[pos]:
                leader = labels[cell]
            start = cell // keys * keys
            eligible = [i for i in range(start, start+keys) if labels[i] != -1
                        and (not schedule[pos] or labels[i] == leader)]
            if cell not in eligible:
                return 0
            count = len(eligible)
            if public:
                if cell != eligible[0] or (cap and cell-start >= cap):
                    return 0
            elif cap is None:
                mass *= scale // count
            else:
                # All key strings of this length with at least one hit.
                mass *= (scale - (keys-count)**cap) // count
        return mass

    @lru_cache(None)
    def marginal(revealed, selected):
        # Group refinements by the possible output and supplying cells.
        weights = {}
        choices = [categories if c is None else (c,) for c in revealed]
        for labels in product(*choices):
            mass = likelihood(labels, selected)
            if not mass:
                continue
            unseen = sum(a is None and c != -1 for a, c in zip(revealed, labels))
            mass *= t**unseen
            for i in range(n):
                if labels[i] == -1 or (not relax and i in selected):
                    continue
                suppliers = tuple(j for j in sorted(set(selected))
                                  if j != i and labels[j] == labels[i])
                if suppliers:
                    index = i, suppliers
                    weights[index] = weights.get(index, 0) + mass
        return tuple(weights.items())

    def finish(obs, selected, output):
        scores = [0] * n
        revealed = tuple(None if e is None else e[0] for e in obs)
        for (i, suppliers), mass in marginal(revealed, selected):
            known = {obs[j] for j in suppliers if obs[j] is not None}
            blind = sum(obs[j] is None for j in suppliers)
            if obs[i] in known:
                scores[i] += mass
            else:
                den = t**(blind + (obs[i] is None))
                misses = (t-1)**blind * ((t-len(known)) if obs[i] is None else 1)
                assert mass % den == 0
                scores[i] += mass - mass // den * misses
        return max(scores) if output is None else scores[output]

    def branches(obs, x):
        # Leaf labels are named in order of observation, independently by
        # prefix. Every unused label gives the same continuation count.
        for c in categories:
            if c == -1:
                yield 1, obs[:x] + ((c, 0),) + obs[x+1:]
                continue
            used = {e[1] for e in obs if e is not None and e[0] == c}
            for leaf in sorted(used):
                yield 1, obs[:x] + ((c, leaf),) + obs[x+1:]
            if len(used) < t:
                yield t-len(used), obs[:x] + ((c, len(used)),) + obs[x+1:]

    def code(e):
        if e is None:
            return -1
        return t if e[0] == -1 else e[0]*t + e[1]

    @lru_cache(None)
    def value(obs, selected, left):
        move = policy(selected, tuple(map(code, obs))) if policy else None
        answer = 0
        if selected and (not force or len(selected) == slots):
            if move is None or move[0] == "output":
                answer = finish(obs, selected, move[1] if move else None)
        if move and move[0] == "output":
            return answer
        blank = False
        for row in range(messages):
            lo = keys * row
            if not move and not any(obs[lo:lo+keys]) and all(
                    j // keys != row for j in selected):
                if blank:
                    continue
                blank = True
            if left:
                for x in range(lo, lo+keys):
                    if obs[x] is None and (not move or move == ("query", x)):
                        count = sum(m * value(child, selected, left-1)
                                    for m, child in branches(obs, x))
                        answer = max(answer, count)
            if len(selected) < slots and (not move or move == ("sign", row)):
                count = 0
                for x in range(lo, lo+keys):
                    if return_digest and obs[x] is None:
                        count += sum(m * value(child, selected+(x,), left)
                                     for m, child in branches(obs, x))
                    else:
                        count += value(obs, selected+(x,), left)
                answer = max(answer, count)
        return answer

    result = Fraction(value((None,)*n, (), q), alphabet**n * scale**slots)
    marginal.cache_clear()
    value.cache_clear()
    return result
