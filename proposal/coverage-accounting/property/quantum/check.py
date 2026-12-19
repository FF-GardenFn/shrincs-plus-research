"""Recompute the finite checks and reference table. Use --verify for all pages
and both records. Add --papers DIR to match the page-marked source passages.
"""
import argparse
from collections import Counter, defaultdict
from decimal import Decimal as Dec, localcontext
from difflib import unified_diff
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled. Remove -O.")
sys.dont_write_bytecode = True
import parameters
from page_checks import EXCERPTS, FENCE, INVENTORY, PLACEHOLDER, numbered_lines

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

HERE = Path(__file__).resolve().parent
PARAMS = (2**40, 45, 9, 20)
K, A = 10, 13
PRECISIONS = (220, 280)
EXPONENTS = (None, 0, 32, 48, 60, 64, 65)
LIMIT = 60


def binomial(n, p):
    """First LIMIT masses. Handle endpoints including an empty group."""
    one = type(p)(1)
    def power(a, b):
        return a**b if b else one
    return [comb(n, r) * power(p, r) * power(one-p, n-r)
            for r in range(min(n+1, LIMIT))]


def convolution(left, right):
    out = [0]*min(LIMIT, len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right[:len(out)-i]):
            out[i+j] += a*b
    return out


def visit_laws(par, scalar):
    """Positive sums, independent of the alternating PGF evaluation below."""
    n, h, b, c = par
    p = scalar(1)/2**h
    prefix = scalar(1)/2**b

    def group(size):
        cells = [prefix * v for v in binomial(size, p/prefix)]
        cells[0] += 1-prefix
        return cells

    blocks, last = divmod(n, c)
    grouped, power = group(last), group(c)
    while blocks:
        if blocks % 2:
            grouped = convolution(grouped, power)
        blocks //= 2
        if blocks:
            power = convolution(power, power)
    return binomial(n, p), grouped


def subsets(items):
    items = tuple(items)
    return [s for size in range(len(items) + 1) for s in combinations(items, size)]


def sign(n):
    return (-1)**(bin(n).count("1") % 2)


def square_sum_bound(lhs, *terms):
    """Assert sqrt(lhs) <= sum sqrt(terms) using only rational arithmetic."""
    if any(t >= lhs for t in terms):
        return
    # Sufficient lower bounds. No tolerance is added to the right side.
    scale = 10**18
    root_sum = sum(isqrt(int(t * scale**2)) for t in terms)
    assert lhs * scale**2 <= root_sum**2, (lhs, terms)


def construction():
    # All winning sets on four digests. Enumerate BOTH auxiliary tables,
    # including their unused entries, on two eligible positions.
    alphabet = tuple(range(4))
    tables = list(product(alphabet, repeat=2))
    for win in subsets(alphabet):
        miss = tuple(y for y in alphabet if y not in win)
        mass = F(len(win), 4)
        aux = [list(product(side or (0,), repeat=2)) for side in (miss, win)]
        law = Counter()
        for marks in product(range(2), repeat=2):
            weight = mass**sum(marks) * (1-mass)**(2-sum(marks))
            if not weight:
                continue
            for pair in product(*aux):
                table = tuple(pair[b][i] for i, b in enumerate(marks))
                assert tuple(int(y in win) for y in table) == marks
                law[table] += weight / (len(aux[0]) * len(aux[1]))
        assert law == {h: F(1, 16) for h in tables}
    # Full matrix of response plus uncomputed bit ancilla. The factor 8
    # comes from the two pairs of Hadamard transforms on 2 bits and 1 bit.
    entries = 0
    for h0, h1, src, dst in product(alphabet, repeat=4):
        for bit, junk in product(range(2), repeat=2):
            value = 0
            for v, r in product(alphabet, range(2)):
                parity = int(sign(v & (h0 ^ h1)) < 0)
                value += (sign(v & (src ^ dst ^ h0)) * sign(r & parity)
                          * sign((r ^ bit) & (parity ^ junk)))
            assert value == 8 * (dst == src ^ (h0, h1)[bit] and junk == 0)
            entries += 1
    return len(tables), entries


def search():
    # Orthogonal transform after each public bit phase. Include unequal
    # means, unused cells, a final guess, and both deterministic endpoints.
    answers = []
    for means in [(F(1, 16),)*4, (F(0), F(1, 64), F(1, 32), F(1, 16)),
                  (F(0),)*4, (F(1),)*4]:
        top = max(means)
        wins, distances = [F(0)]*3, [F(0)]*3
        for marks in product(range(2), repeat=4):
            weight = prod(mu if b else 1-mu for b, mu in zip(marks, means))
            vec = zero = [F(1, 2)]*4
            for q in range(3):
                assert sum(x*x for x in vec) == sum(x*x for x in zero) == 1
                wins[q] += weight * sum(x*x*b for x, b in zip(vec, marks))
                distances[q] += weight * sum((x-y)**2 for x, y in zip(vec, zero))
                vec, zero = ([sum(sign(i & j)*sign(m[i])*v[i] for i in range(4))/2
                              for j in range(4)] for v, m in ((vec, marks), (zero, (0,)*4)))
        for q, win in enumerate(wins):
            assert distances[q] <= 4*q*q*top
            assert win <= (2*q+1)**2*top <= 4*(q+1)**2*top <= 8*(q+1)**2*top
        answers.append(tuple(wins))
    return answers[:2]


def covers(history, y):
    return all(any(((r ^ y) & mask) == 0 for r in history) for mask in (1, 2))


def curve(r, t, k):
    return (1-F(t-1, t)**r)**k


def pgf(arg, par):
    n, h, b, c = par
    g, rem = divmod(n, c)
    def group(size):
        return 1 + ((1+(arg-1)/2**(h-b))**size-1)/2**b
    return (1+(arg-1)/2**h)**n, group(c)**g * group(rem)


def routes():
    par = (3, 2, 1, 2)
    n, h, b, c = par
    t, k, p = 2, 2, F(1, 2**h)
    words = range(t**k)
    curves = []
    for accepted in (words, (0, 3)):
        row = []
        for r in range(n+1):
            total = good = classical = witnesses = 0
            for old in product(accepted, repeat=r):
                ok = [covers(old, y) and y in accepted for y in words]
                if accepted == words:
                    for y in words:
                        witnesses += sum(all(((old[i] ^ y) & (1 << j)) == 0
                                            for j, i in enumerate(choice))
                                         for choice in product(range(r), repeat=k))
                total += len(words)
                good += sum(ok)
                classical += sum(u or v for u, v in product(ok, repeat=2))
            if accepted == words:
                assert F(witnesses, total) == F(r**k, t**k)
                assert F(good, total) >= F(r, t+r-1)**k
            row.append(F(good, total))
            assert F(classical, total*len(words)) <= 2*row[-1]
        curves.append(row)
    assert curves[0] == [curve(r, t, k) for r in range(n+1)]
    laws = [Counter(), Counter()]
    for seq in product(range(2**h), repeat=n):
        same = seq[0] >> (h-b) == seq[1] >> (h-b)
        for address in range(2**h):
            r = seq.count(address)
            laws[0][r] += 1
            if same:
                laws[1][r] += 1
    answers = []
    with localcontext() as ctx:
        ctx.prec = 100
        numeric = visit_laws(par, F)
        for idx, counts in enumerate(laws):
            pr = [F(counts[r], sum(counts.values())) for r in range(n+1)]
            assert sum(pr) == 1 and sum(r*x for r, x in enumerate(pr)) == n*p
            for r, x in enumerate(pr):
                assert numeric[idx][r] == x
            for z in (F(0), F(1), F(512), F(1, 2), F(1, 4)):
                assert sum(x*z**r for r, x in enumerate(pr)) == pgf(z, par)[idx]
            assert sum(pr[2:]) <= pgf(F(512), par)[idx] / 512**2
            plain, filtered = (sum(x*y for x, y in zip(pr, col)) for col in curves)
            direct = sum((-1)**j*comb(k, j)*pgf(F(t-1, t)**j, par)[idx] for j in range(k+1))
            assert direct == plain
            answers.append((plain, filtered))
            if idx:
                continue
            assert pr == [comb(n, r)*p**r*(1-p)**(n-r) for r in range(n+1)]
            moment = sum(r**k*x for r, x in enumerate(pr))
            biased = sum(r**(k+1)*x for r, x in enumerate(pr))/moment
            assert moment == sum(p**len(set(w)) for w in product(range(n), repeat=k))
            assert biased <= k+n*p
            assert moment/t**k >= plain >= moment/t**k/(1+(k-1+n*p)/t)**k
            assert plain >= (1-n*p)*(n*p*curves[0][1]+comb(n, 2)*p**2*curves[0][2])
    return answers


def streams():
    # Two slots, three trials at most. Each value has an address bit and
    # an encoding bit. The second slot can require the first address.
    values = range(4)
    answers = []
    for grouped, prune in [(True, False), (False, True), (True, True)]:
        def passes(d, y):
            return (not prune or y % 2 == 0) and (not grouped or not d or y//2 == d[0]//2)
        def winning(d, y):
            return (not prune or y % 2 == 0) and y in d
        records = defaultdict(Counter)
        for seq in product(values, repeat=3):
            d, rejected, flags = (), (), ()
            for y in seq:
                flag = passes(d, y)
                flags += (flag,)
                if flag:
                    d += (y,)
                    if len(d) == 2:
                        records[d, flags][rejected] += 1
                        break
                else:
                    rejected += (y,)
        completed = mass = 0
        alpha = 2 if grouped else 1
        lists = Counter()
        for (d, flags), rejects in records.items():
            count = sum(rejects.values())
            lists[d] += count
            completed += count
            hit = F(sum(winning(d, y) for y in values), 4)
            mass += hit*count
            failures = []
            for j, ok in enumerate(flags):
                if not ok:
                    fail = [y for y in values if not passes(d[:sum(flags[:j])], y)]
                    failures.append(fail)
                    assert F(sum(winning(d, y) for y in fail), len(fail)) <= alpha*hit
            assert set(rejects) == set(product(*failures)) and len(set(rejects.values())) == 1
        accepted = [(x, y) for x, y in product(values, repeat=2)
                    if passes((), x) and passes((x,), y)]
        assert set(lists) == set(accepted) and len(set(lists.values())) == 1
        rho, sigma = F(completed, 4**3), mass/completed
        assert sigma == F(sum(winning(d, y) for d in accepted for y in values), len(accepted)*4)
        assert mass / 4**3 == rho*sigma <= rho*alpha*sigma
        answers.append((rho, sigma))
    repeats = sum(len(set(keys)) < 3 for keys in product(range(4), repeat=3))
    assert F(repeats, 4**3) <= F(comb(3, 2), 4)
    return answers


# In the next two experiments H is a four-bit table with two messages and
# two keys. Phase, Walsh transform, then read the two-bit outcome. Each
# integer amplitude has a common squared denominator, tracked separately.
FOUR = range(4)
MASKS = range(16)
WALSH = [[sum(sign(i & j)*sign((h >> i) & 1) for i in FOUR)
          for j in FOUR] for h in MASKS]


def next_cell(history, result, coin):
    # Pick a message after observing the public query and earlier disclosures.
    return 2*((result ^ sum(v for _, _, v in history)) % 2) + coin


def inner(v, w):
    return sum(val*w.get(key, 0) for key, val in v.items())


def swap_trial(state, replacement, step):
    result = {}
    for (h, spare, past, out), amp in state.items():
        for key in (0, 1):
            z = next_cell(past, out, key)
            move = replacement and z not in {a for _, a, _ in past}
            flip = int(move) & ((h >> z) ^ (spare >> step))
            table, env = h ^ (flip << z), spare ^ (flip << step)
            record = past + ((out, z, (table >> z) & 1),)
            dest = table, env, record
            assert dest not in result
            result[dest] = amp
    return result


def nonuniform(v, w, drawn):
    # Twice the unnormalized matrix element of I - |+><+|, summed over
    # unused cells or averaged (below) over the two possible signing keys.
    total = 0
    for item, amp in v.items():
        h, spare, past, out = item
        choices = [next_cell(past, out, key) for key in (0, 1)] if drawn else FOUR
        for z in choices:
            if z not in {a for _, a, _ in past}:
                total += amp*(w.get(item, 0)-w.get((h ^ (1 << z), spare, past, out), 0))
    return F(total, 4 if drawn else 2)


def renewal():
    real = ideal = {(h, spare, ()): 1 for h in MASKS for spare in FOUR}
    den = len(real)
    increases = []
    for step in range(2):
        old = F(inner(real, ideal), den)
        real, ideal = ({(h, spare, past, out): amp*WALSH[h][out]
                        for (h, spare, past), amp in v.items() for out in FOUR if WALSH[h][out]}
                       for v in (real, ideal))
        den *= 16
        assert F(inner(real, ideal), den) == old
        for v in real, ideal:
            assert inner(v, v) == den
            assert nonuniform(v, v, False) <= (step+1)*den
            assert nonuniform(v, v, True) <= F((step+1)*den, 2)
        cross = nonuniform(real, ideal, True)/den
        real = swap_trial(real, False, step)
        ideal = swap_trial(ideal, True, step)
        den *= 2
        assert inner(real, real) == inner(ideal, ideal) == den
        assert F(inner(real, ideal), den) == old-cross
        assert 2*cross <= step+1
        increases.append(2*cross)
    assert sum(increases) == 2-2*F(inner(real, ideal), den)
    def win(h, past):
        z = (past[0][0] ^ past[1][0]) % 4
        return z not in {a for _, a, _ in past} and ((h >> z) & 1) in {v for _, _, v in past}
    probs = [F(sum(a*a for (h, _, past), a in v.items() if win(h, past)), den)
             for v in (real, ideal)]
    assert any(history[0][1] == history[1][1] for _, _, history in real)
    square_sum_bound(probs[0], probs[1], sum(increases))
    # Independent list of two binary disclosures and one raw target.
    mean = F(sum(y in (i, j) for i, j, y in product((0, 1), repeat=3)), 8)
    assert probs[1] <= (2*2+1)**2*mean and sum(increases) <= F(2*2*2, 2)
    return increases, probs


def potential(branches, den, chosen, stage):
    # Each branch carries a vector on the 16 possible tables. Test j
    # requires the value j, of uniform mass 1/2. The numerator of B is
    # (amplitude - neighboring amplitude), with squared denominator 2.
    done = set(chosen).intersection(range(stage))
    result = {}
    for labels in subsets(chosen):
        acc = 0
        todo = sorted(set(labels)-done)
        if done.issubset(labels):
            for (past, _), vec in branches.items():
                retired = {a for _, a, _ in past}
                for cells in permutations(set(FOUR)-retired, len(todo)):
                    tmp = vec
                    for z, test in zip(cells, todo):
                        tmp = [(tmp[h]-tmp[h ^ (1 << z)]) if (h >> z) & 1 == test else 0
                               for h in MASKS]
                    acc += sum(x*x for x in tmp)
        result[labels] = F(acc*2**(stage+len(done)), den*2**len(todo))
    return result


def prescribed():
    # Expand both prescribed reads as FJ + FQ. Check all intermediate
    # estimates and reconstruct the full unsplit successful vector.
    terms = {}
    for chosen in [None] + subsets((0, 1)):
        branches = {((), None): [1]*16}
        den = 16
        if chosen is not None:
            before = potential(branches, den, chosen, 0)
            assert before[()] == 1 and sum(before.values()) == 1
        for step in range(2):
            query = {(past, out): [v[h]*WALSH[h][out] for h in MASKS]
                     for (past, _), v in branches.items() for out in FOUR}
            den *= 16
            if chosen is not None:
                after = potential(query, den, chosen, step)
                for labels, val in after.items():
                    rhs = [before[labels]] + [4*before[tuple(i for i in labels if i != j)] for j in labels]
                    square_sum_bound(val, *rhs)
                    size = len(labels)
                    assert val <= (2**size*factorial(size)*comb(step+1, size))**2
            branches = {}
            for (past, out), vec in query.items():
                for coin in (0, 1):
                    z = next_cell(past, out, coin)
                    if z in {a for _, a, _ in past}:
                        continue
                    branch = past+((out, z, step),), None
                    if chosen is None:
                        new = [2*vec[h] for h in MASKS]
                    else:
                        direction = -1 if step in chosen else 1
                        new = [vec[h]+direction*vec[h ^ (1 << z)] for h in MASKS]
                    branches[branch] = [new[h] if (h >> z) & 1 == step else 0 for h in MASKS]
            den *= 8
            if chosen is not None:
                before = potential(branches, den, chosen, step+1)
                assert all(val <= after[s] for s, val in before.items())
        terms[chosen] = branches
    total = 0
    for key, vec in terms[None].items():
        assert vec == [sum(terms[w][key][h] for w in subsets((0, 1))) for h in MASKS]
        total += sum(a*a for a in vec)
    direct = F(total, den)
    # Bound each squared norm and their amplitude sum as in (4).
    # Each test has mass 1/2, q=2, L=2, and there are two tests.
    norms = []
    for w in subsets((0, 1)):
        norm = F(sum(a*a for v in terms[w].values() for a in v), den)
        assert norm <= F(1, 4)*F(4**2, 2)**len(w)
        norms.append(norm)
    square_sum_bound(direct, *norms)
    return direct


def resampling():
    # One message, four keys, four digests (two binary leaves).
    # Two phase calls with a sign request in between and a second after.
    # Amplitude at output z has denominator 8. Read the signed digest
    # to control the intermediate phase. Check every telescoping term.
    squared = [0]*5
    changed = direct = known = 0
    for table in product(FOUR, repeat=4):
        first = [sign(y & 1) for y in table]
        transformed = [sum(sign(a & b)*first[a] for a in FOUR) for b in FOUR]
        for i, j in product(FOUR, repeat=2):
            old = table[i], table[j]
            second = [sign((y >> 1) ^ (b & old[0])) for b, y in enumerate(table)]
            for y in FOUR:
                known += covers(old, y)
            for z in set(FOUR)-{i, j}:
                phase = [sign(b & z) for b in FOUR]
                base = sum(phase[b]*second[b]*transformed[b] for b in FOUR)
                direct += base**2*covers(old, table[z])
                for y in FOUR:
                    h2 = table[:z]+(y,)+table[z+1:]
                    phi = [sign((v >> 1) ^ (b & old[0])) for b, v in enumerate(h2)]
                    amp = sum(phase[b]*phi[b]*sum(sign(a & b)*sign(h2[a] & 1)
                                                   for a in FOUR) for b in FOUR)
                    at_first = sum(phase[b]*phi[b]*sign(z & b) for b in FOUR)
                    at_second = phase[z]*transformed[z]
                    vector = (base, sign(y & 1)*at_first, -first[z]*at_first,
                              phi[z]*at_second, -second[z]*at_second)
                    assert sum(vector) == amp
                    if covers(old, y):
                        changed += amp**2
                        for pos, value in enumerate(vector):
                            squared[pos] += value**2
    den = 4**4*4**2*4*8**2
    assert direct*4 == changed
    assert max(squared) <= known*8**2
    assert changed <= (2*2+1)**2 * known*8**2
    return F(changed, den), F(known*8**2, den)


def selector():
    # Exhaust the local draw, challenge draw and coin at each position,
    # then every key transcript, witness set and possible output pair.
    length, cap, w = 3, 4, 2
    keys, theta = range(length), F(w, w+1)
    beta = 1-F(min(cap-1, length-1), length)
    eta = (1-theta)*(theta*beta)**w*(1-theta/length)**(min(cap, length)-1)
    transcripts = { ((), ()): F(1) }
    for step in range(cap):
        out = defaultdict(F)
        for (past, challenges), weight in transcripts.items():
            # Adapt the message using past simulated keys only.
            x = (sum(i for _, i in past) + step//2) % 2
            seen = {i for u, i in past if u == x}
            local = Counter()
            for u, v in product(keys, repeat=2):
                for coin, likelihood in ((0, 1-theta), (1, theta)):
                    ask = coin and u not in seen
                    result = v if ask and v not in seen else u
                    event = v if ask else None
                    local[result, event] += likelihood/length**2
            for u in keys:
                row = {v: a*length for (r, v), a in local.items() if r == u}
                assert sum(row.values()) == 1
                if u in seen:
                    assert row == {None: 1}
                else:
                    assert row == {None: 1-theta, u: theta*(1-F(len(seen), length)),
                                   **{v: theta/length for v in seen}}
            for (result, event), mass in local.items():
                calls = challenges + (((x, event),) if event is not None else ())
                out[past+((x, result),), calls] += mass*weight
        transcripts = out
    grouped = defaultdict(Counter)
    for (history, calls), prob in transcripts.items():
        assert len(calls) <= cap and set(calls) <= set(history)
        grouped[history][frozenset(calls)] += prob
    least = F(1)
    for history, law in grouped.items():
        assert sum(law.values()) == F(1, length**cap)
        for target in product(range(2), keys):
            available = set(history)-{target}
            for witnesses in subsets(available):
                if len(witnesses) > w:
                    continue
                success = sum(weight for seen, weight in law.items()
                              if target not in seen and set(witnesses).issubset(seen))
                least = min(least, success*length**cap)
    assert 0 < eta <= least
    return len(grouped), least, eta


def arithmetic():
    n, h, b, c = PARAMS
    p, t = F(1, 2**h), 2**A
    g, rem = divmod(n, c)
    assert rem == 16 and n*p == F(1, 32) and t == 8192
    # Section 6. Check both ranges with no rounded inputs.
    small = (1+F(2*2**53, 2**64))**(2*K)*(1+(K-1+n*p)/t)**K
    lower = (1-n*p)*(n*p*curve(1, t, K)+comb(n, 2)*p**2*curve(2, t, K))
    squared = F(n, 2*2**128*2**53) * 2**131
    constant = F(21, 20)
    assert small < constant and lower > F(1, 2**131)
    assert squared == F(1, 2**11) < F(1, 44**2)
    assert (1+F(1, 44))**2 < constant and 4*constant == F(21, 5)
    # Section 9. Sum the excess of each factor above 1 exactly.
    v = 1+F(511, 2**(h-b))
    assert max(511*n*p, (g*(v**c-1)+(v**rem-1))/2**b) < 16
    assert F(3**16, 512**LIMIT) < F(2, 10**155)
    return constant


def reference(precision):
    with localcontext() as ctx:
        ctx.prec = precision
        laws = visit_laws(PARAMS, Dec)
        exact = [curve(r, 2**A, K) for r in range(LIMIT)]
        vals = [Dec(x.numerator)/x.denominator for x in exact]
        means = tuple(sum(a*b for a, b in zip(row, vals)) for row in laws)

        # Independently use all visits via the binomial expansion.
        direct = [Dec(0), Dec(0)]
        for j in range(K+1):
            arg = (1-Dec(2)**(-A))**j
            for idx, value in enumerate(pgf(arg, PARAMS)):
                direct[idx] += (-1)**j * comb(K, j)*value
        assert all(abs(x-y) < Dec("1e-140") for x, y in zip(means, direct))
        assert means[1] > means[0] > 0
        def table(values):
            rows = []
            for exponent in EXPONENTS:
                q = 0 if exponent is None else 2**exponent
                label = str(q) if q < 2 else "2^{"+str(exponent)+"}"
                cells = [min(Dec(1), x*factor) for x in values
                         for factor in (q+1, (2*q+1)**2)]
                formatted = ["1" if v == 1 else f"{v:.11e}" for v in cells]
                rows.append("| $"+label+"$ | "+" | ".join(formatted)+" |")
            return rows
        rows = table(means)
        assert rows == table(direct)
        return means, rows


def table_check(data):
    results = [reference(prec) for prec in PRECISIONS]
    left, right = results
    assert left[1] == right[1]
    with localcontext() as ctx:
        ctx.prec = max(PRECISIONS)
        assert all(abs(a-b) < b*Dec("1e-100") for a, b in zip(left[0], right[0]))
    comparisons = [compare_multipliers(data, result[0][0], prec)
                   for result, prec in zip(results, PRECISIONS)]
    assert comparisons[0] == comparisons[1]
    return right[1], comparisons[0]


def early_records():
    # The second preliminary cell depends on the first answer. Keep only
    # histories completing a quota. Every completion on untouched cells occurs once.
    records = defaultdict(Counter)
    for table in product(range(3), repeat=5):
        second = 1+table[0]
        if table[second] != 2:
            fixed = table[0], second, table[second]
            rest = tuple(table[j] for j in range(1, 5) if j != second)
            records[fixed][rest] += 1
    assert len(records) == 6
    assert all(len(counts) == 27 and set(counts.values()) == {1}
               for counts in records.values())
    return len(records)


def override_check():
    # Compare one arbitrary XOR column with one base call surrounded by
    # controlled swaps. The spare has equal positive amplitudes on all strings.
    for old, new, response, flag in product(range(4), range(4), range(4), (0, 1)):
        result = Counter()
        for spare in range(4):
            r, s = (spare, response) if flag else (response, spare)
            r ^= old
            if flag:
                r, s = s ^ new, r
            result[r, s] += 1
        assert result == Counter((response ^ (new if flag else old), i) for i in range(4))

    # One phase query puts a binary cell in the negative character.
    # Sum the squared change over its bit, the fresh bit and the random key.
    for length in range(1, 9):
        change = sum((sign(x)-sign(y if key == 0 else x))**2
                     for key in range(length) for x, y in product(range(2), repeat=2))
        assert F(change, 4*length) == F(2, length)


def rejected_outputs():
    # Prefix then singleton. Condition only on completed flags and selected
    # values. Check the rejected-cell alphabet and count eligible targets.
    classes = defaultdict(Counter)
    for raw in product(range(4), repeat=4):
        i = next((j for j in (1, 2) if raw[j]//2 == raw[0]//2), None)
        if i is not None:
            d = raw[0], raw[i], raw[i+1]
            classes[i, d][raw[1] if i == 2 else None] += 1
    complete = rejects = hit = 0
    for (i, d), weights in classes.items():
        count = sum(weights.values())
        complete += count
        if i == 2:
            rejects += count
            assert set(weights) == {v for v in range(4) if v//2 != d[0]//2}
            assert len(set(weights.values())) == 1
            good = sum(freq for y, freq in weights.items() if y in d)
            assert F(good, count) <= 2*F(len(set(d)), 4)
            hit += good
    example = (0, 3, 1, 3)
    assert classes[2, (example[0], example[2], example[3])][example[1]] == 1
    assert example[1] == example[3]
    return complete, 4**4, rejects, hit


def passing_stream():
    # Three raw values. Two pass, one fails. On one message and three
    # possible trial keys, compare the entire distribution of stopped histories.
    length, slots, cap = 3, 2, 4
    for keys in product(range(length), repeat=cap):
        def play(draw):
            cells, accepted, record = {}, [], []
            for key in keys:
                if key not in cells:
                    cells[key] = draw(key, len(cells), len(accepted))
                val = cells[key]
                record.append((key, val))
                if val < 2:
                    accepted.append(val)
                    if len(accepted) == slots:
                        break
            return tuple(record), tuple(accepted)
        direct, split = Counter(), Counter()
        for table in product(range(3), repeat=length):
            direct[play(lambda key, i, j: table[key])] += F(1, 3**length)
        for flags in product(range(2), repeat=cap):
            for passes in product(range(2), repeat=slots):
                history = play(lambda key, i, j: passes[j] if flags[i] else 2)
                assert set(history[1]) <= set(passes)
                split[history] += F(2**sum(flags), 3**cap * 2**slots)
        assert direct == split


def partitions(k):
    # Stirling numbers of the second kind, indexed starting at zero.
    row = [1]
    for _ in range(k):
        row = [0] + [m*v + row[m-1] for m, v in enumerate(row[1:]+[0], 1)]
    return row[1:]


def visit_moment(n, p, k, t):
    return sum(count * comb(n, m) * factorial(m) * p**m
               for m, count in enumerate(partitions(k), 1)) / t**k


def coverage_interval(n, p, k, t, stop=32, even=16):
    """Two alternating truncations for the binomial failure factors."""
    assert even % 2 == 0 and n*p < 1
    lo = hi = F(0)
    for r in range(min(stop, n+1)):
        scale = comb(n, r)*p**r*curve(r, t, k)
        upper = sum(comb(n-r, j)*(-p)**j for j in range(even+1))
        lower = upper - comb(n-r, even+1)*p**(even+1)
        lo += scale * lower
        hi += scale * upper
    return lo, hi + comb(n, stop)*p**stop


def exceeds(q, x, n, length, k, moment):
    """Compare (6) with (2) at a specified independent mass."""
    root = isqrt(length)
    assert root*root == length
    gamma = (1+F(2*q, root))**(2*k)*moment
    noise = F(2*n*q, length*(2*q+1)**2)
    diff = gamma-x-noise
    return diff > 0 and diff*diff > 4*x*noise


def small_arithmetic():
    for n in range(1, 5):
        p, t = F(1, 8), 2
        hist = Counter(row.count(0) for row in product(range(8), repeat=n))
        for k in range(1, 5):
            by_slots = Counter(len(set(seq)) for seq in product(range(k), repeat=k))
            assert partitions(k) == [by_slots[m]//(comb(k, m)*factorial(m))
                                      for m in range(1, k+1)]
            moment = visit_moment(n, p, k, t)
            assert moment == sum(F(w, 8**n) * F(r, t)**k for r, w in hist.items())
            assert moment <= sum(c*(n*p)**m for m, c in enumerate(partitions(k), 1))/t**k
            exact = sum(F(w, 8**n)*curve(r, t, k) for r, w in hist.items())
            lo, hi = coverage_interval(n, p, k, t, 3, 2)
            assert lo <= exact <= hi
            assert coverage_interval(n, p, k, t) == (exact, exact)
            assert exact >= (1-n*p)*sum(comb(n, r)*p**r*curve(r, t, k)
                                         for r in range(1, 6))
            for q in range(5):
                # Compare against rational, outward enclosures of both square roots.
                noise = F(2*n*q, 16*(2*q+1)**2)
                gamma = (1+F(2*q, 4))**(2*k)*moment
                scale = 10**18
                roots = sum(isqrt(int(u*scale**2)) for u in (noise, exact))
                if exceeds(q, exact, n, 16, k, moment):
                    assert gamma*scale**2 > (roots+2)**2
                else:
                    assert gamma*scale**2 <= roots**2 or (q == 0 and gamma == exact)


def tighter():
    small_arithmetic()
    n, h, _, _ = PARAMS
    t, p, length = 2**A, F(1, 2**h), 2**128
    row = partitions(K)
    moment = visit_moment(n, p, K, t)
    coarse = sum(c*(n*p)**m for m, c in enumerate(row, 1))/t**K
    five = (1-n*p)*sum(comb(n, r)*p**r*curve(r, t, K) for r in range(1, 6))
    scale = 10**43
    low = int(five*scale)
    high = int(coarse*scale)+1
    assert F(low, scale) < five <= moment <= coarse < F(high, scale)
    split = 125*10**14
    tighter_bound = F(103, 100)
    assert (1+F(split, 2**63))**(2*K)*F(high, low) < tighter_bound
    assert F(n*scale, 2*length*split*low) < F(1, 68**2)
    assert F(69, 68)**2 < tighter_bound < F(21, 20)
    lo, hi = coverage_interval(n, p, K, t)
    assert five < lo < hi < moment
    left, right = 1, 2**60
    while right-left > 1:
        mid = (left+right)//2
        if exceeds(mid, lo, n, length, K, moment):
            right = mid
        else:
            left = mid
    assert not exceeds(left, lo, n, length, K, moment)
    assert exceeds(right, hi, n, length, K, moment)
    return row, low, high, split, tighter_bound, left, right, moment, lo, hi


def compare_multipliers(data, mean, precision):
    _, _, _, split, bound, left, right, moment, lo, hi = data
    with localcontext() as ctx:
        ctx.prec = precision
        def number(f):
            return Dec(f.numerator)/f.denominator
        assert number(lo) < mean < number(hi)
        n, length = PARAMS[0], 2**128
        lines = []
        for q in (0, 1, 2**53, split, left, right, 2**64, 2**100):
            forest = (1+Dec(2*q)/2**64)**(2*K)*number(moment)/mean
            replace = (1+(Dec(2*n*q)/length/mean).sqrt()/(2*q+1))**2
            assert min(forest, replace) < number(bound)
            assert (forest < replace) == (1 <= q <= left)
            lines.append(f"  {q}  {forest:.19e}  {replace:.19e}")
        return lines


def selected_game():
    """The prefix example with a quantum call and fresh trials without replacement.

    Four keys on one message. Trial order is a private uniform permutation.
    The caller uses its phase-query outcome as its final output. The signer
    uses groups of size two and one. An eligible output can be a rejection.
    """
    keys = tuple(range(4))
    orders = list(permutations(keys))
    tables = list(product(keys, repeat=4))
    real = new = rejected = 0
    complete_mass = 0
    outcomes = Counter()
    for base in tables:
        for z in keys:
            amp = sum(sign(i & z)*sign(base[i] >> 1) for i in keys)
            outcomes[z] += amp**2
    assert sum(outcomes.values()) == len(tables)*16
    for table in tables:
        for order in orders:
            starter = table[order[0]]
            index = next((i for i in (1, 2) if table[order[i]]//2 == starter//2), None)
            if index is None:
                continue
            selected = order[0], order[index], order[index+1]
            available = {table[z] for z in selected}
            complete_mass += F(len(available), 4)
            for z in set(keys)-set(selected):
                if table[z] in available:
                    amp = sum(sign(i & z)*sign(table[i] >> 1) for i in keys)
                    real += amp**2
                    # In the replaced game the forced-fresh permutation visits
                    # cells independently of the earlier phase. If z is left
                    # untouched, its base digest is correlated with the outcome
                    # in general. For this circuit the conditional law is uniform
                    # (checked below), so the same count applies.
                    new += outcomes[z]
                    rejected += int(index == 2)
    for z, y in product(keys, repeat=2):
        weight = sum(sum(sign(i & z)*sign(H[i] >> 1) for i in keys)**2
                     for H in tables if H[z] == y)
        assert weight*4 == outcomes[z]
    mass = complete_mass / (len(tables)*len(orders))
    assert mass == F(51, 128) and rejected == 16*len(orders)
    real = F(real, 16*len(tables)*len(orders))
    new = F(new, 16*len(tables)**2*len(orders))
    assert new <= (2*1+1)**2*2*mass
    square_sum_bound(real, new, F(2*4*1, 4-4+1))
    square_sum_bound(real, (2*1+1)**2*2*mass, F(2*4*1, 4-4+1))
    return real, new, mass


def check_papers(folder):
    marker = re.compile(r"^=== PDF page (\d+) of (\d+) \(ePrint ([\d-]+)\) ===$", re.M)
    for paper in sorted({p for p, _, _ in EXCERPTS}):
        data = (folder / (paper+".txt")).read_text(encoding="utf-8")
        starts = list(marker.finditer(data))
        if not starts or any(m[3] != paper for m in starts):
            raise ValueError(f"Missing or incorrect page markers in {paper}.txt")
        pages = {}
        for i, m in enumerate(starts):
            end = starts[i+1].start() if i+1 < len(starts) else len(data)
            if int(m[1]) in pages:
                raise ValueError(f"Repeated page {m[1]} of {paper}")
            pages[int(m[1])] = " ".join(data[m.end():end].split())
        for name, page, passage in EXCERPTS:
            if name == paper and " ".join(passage.split()) not in pages.get(page, ""):
                raise ValueError(f"Missing quotation in {name}, PDF page {page}\n{passage}")


def fmt(values):
    return "  ".join(str(s) for s in values)


def compute():
    histories = early_records()
    tables, entries = construction()
    override_check()
    uniform, varying = search()
    plain, grouped = routes()
    trials = streams()
    counts = rejected_outputs()
    selection = selected_game()
    passing_stream()
    increases, probs = renewal()
    event = prescribed()
    fresh, known = resampling()
    size, least, eta = selector()
    constant = arithmetic()
    data = tighter()
    row, low, high, split, tighter_bound, left, right, _, _, _ = data
    rows, comparisons = table_check(data)
    lines = [
        "CHECKED  exact finite experiments",
        f"Adaptive preliminary records  {histories}  uniform untouched completions",
        f"Digest alphabet 4, two inputs, {2**4} winning sets, {tables} functions of mass 1/{tables} each",
        f"XOR matrix including the workspace bit  {entries} entries",
        "One-call override columns and tight first-swap cost for 1 to 8 keys",
        "Two-bit query input, phase and Walsh transform, success at q = 0, 1, 2",
        "  means 1/16 throughout  " + fmt(uniform),
        "  means 0, 1/64, 1/32, 1/16  " + fmt(varying),
        "Three slots, four addresses, two binary trees. Plain and equal-leaf test",
        "  independent  " + fmt(plain),
        "  groups of two then one, one prefix bit  " + fmt(grouped),
        "Two slots, three trials. Completion and conditional mean coverage",
        *[f"  {label}  {fmt(pair)}" for label, pair in zip(("prefix", "encoding", "both"), trials)],
        "Two groups. Complete, total, complete with rejection, covered rejection  " + fmt(counts),
        "  one phase query, real and replacement wins, completion times mean  " + fmt(selection),
        "  repeated keys and separate flag and value streams give the same stopped histories",
        "Two messages, two keys, two adaptive calls. Squared distance changes  "+fmt(increases),
        "  real and replacement wins  "+fmt(probs),
        f"Two prescribed binary values. Split and unsplit success  {event}",
        f"Four keys, two binary leaves. Chosen output and resampling  {fresh}  example target cover  {known}",
        f"Three keys, four trials, at most two witnesses. Transcripts  {size}  minimum  {least}  eta  {eta}",
        "CHECKED  independent reference FORS, L >= 2^128, split at q = 2^53",
        f"  X > 2^-131  multiplier on (2q+1)^2 X <= {constant}  on (q+1)^2 X <= {4*constant}",
        "  partition counts  "+fmt(row),
        f"  10^43 X > {low}  10^43 V < {high}  split {split}  tighter multiplier {tighter_bound}",
        f"  L = 2^128, positive-budget switch between {left} and {right}",
        "CHECKED  both PGFs at 512, sum of factor excesses < 16, unscaled tail < 2e-155",
        "NUMERICAL  visit sum and binomial expansion of FORS at "+fmt(PRECISIONS)+" decimal digits",
        f"  N h b c  {fmt(PARAMS)}  k a  {K}  {A}  visits 0 through {LIMIT-1}",
        "  q  independent classical and quantum  grouped classical and quantum",
        *rows,
        "NUMERICAL  ratios to (2q+1)^2 X at both precisions, L = 2^128",
        "  q  (6)  (2) squared",
        *comparisons,
        "Source passages",
    ]
    for name, page, passage in EXCERPTS:
        lines.extend([f"ePrint {name}, PDF page {page}", passage])

    # The page inventory labels derived claims with the following names.
    n, h, b, c = PARAMS
    assert n == 1 << (n.bit_length()-1)
    assert split % 10**14 == 0
    figures = dict(
        nbits=n.bit_length()-1, h=h, b=b, c=c, rem=n%c, k=K, a=A, leaves=2**A,
        mean=F(n, 2**h), twice_k=2*K, km1=K-1, limit=LIMIT, last=LIMIT-1,
        first=PRECISIONS[0], second=PRECISIONS[1],
        constant=constant, scaled=4*constant, tighter=tighter_bound,
        numerator=tighter_bound.numerator, denominator=tighter_bound.denominator,
        stirling=",".join(map(str, row)), low=low, high=high, split=split//10**14,
        left=left, right=right, wins=2**4, tables=tables, entries=entries,
        delta1=increases[0], delta2=increases[1], fresh=fresh, size=size,
        complete=counts[0], total=counts[1], rejects=counts[2], hits=counts[3],
    )
    params = parameters.certificate()
    for key in ("128s_all","128f_all","other","ref"):
        figures[key] = params[2][key]
    lines.extend(["CHECKED  uniform interleaving across parameter sets",params[0].rstrip()])
    return "\n".join(lines)+"\n", (figures, rows, params)


def compare_pages(run):
    figures, rows, params = run
    errors = parameters.differences(params)
    used = set()
    def fill(match):
        key = match.group(1)
        used.add(key)
        return str(figures[key])
    for name, expected in INVENTORY.items():
        page = page_text((HERE / name).read_text(encoding="utf-8"))
        actual_quotes = FENCE.findall(page)
        wanted_quotes = [passage for _, _, passage in
                         (EXCERPTS[:1] if name == "README.md" else EXCERPTS[1:])]
        if actual_quotes != wanted_quotes:
            errors.extend(unified_diff([s+"\n" for s in wanted_quotes],
                                       [s+"\n" for s in actual_quotes], "Expected excerpts", name))
        wanted = []
        for line in expected:
            if line == "@@reference_rows@@":
                wanted.extend(rows)
            else:
                wanted.append(PLACEHOLDER.sub(fill, line))
        actual = list(numbered_lines(FENCE.sub("", page)))
        errors.extend(unified_diff([s+"\n" for s in wanted], [s+"\n" for s in actual],
                                   "Expected statements and rows", name, n=1))
    assert used == set(figures), sorted(set(figures)-used)
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare both records and all pages")
    parser.add_argument("--papers", type=Path, metavar="DIR", help="also check page-marked texts")
    args = parser.parse_args()
    if args.papers is not None:
        check_papers(args.papers)
    record, figures = compute()
    if args.verify or args.papers is not None:
        errors = compare_pages(figures)
        if args.verify:
            saved = (HERE / "selfcheck.out").read_text(encoding="utf-8")
            errors.extend(unified_diff(saved.splitlines(True), record.splitlines(True),
                                       "selfcheck.out", "recomputed record"))
        if errors:
            sys.stderr.writelines(errors)
            return 1
    if args.verify:
        print("OK. The record and the page match the run.")
    else:
        sys.stdout.write(record)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
