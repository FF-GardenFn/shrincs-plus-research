"""Independent finite security-game and coverage checks. No random sampling."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from intervals import law, UNIT, binary_digits

BIT = (0, 1)


def choices(table, leaders, b, cap, stop):
    """Compute the selected-key response kernel, with a failure symbol.
    The third request repeats the first. The second depends on its answer.
    """
    def request(hist):
        return hist[0][0] if len(hist) == 1 else 0

    def digest(u, x):
        return table[2*x+u]

    def successors(hist, mass):
        i = len(hist)
        if i == 3 or (stop and i == 2 and hist[1][0]):
            result[hist, True] += mass
            return
        x = request(hist)
        if i in leaders or b == 0:
            ok = BIT
        else:
            j = max(v for v in leaders if v < i)
            w = digest(*hist[j])//2
            ok = [u for u in BIT if digest(u, x)//2 == w]
        prob = Fr(2-len(ok), 2)**cap
        if prob:
            result[hist, False] += mass*prob
        for u in ok:
            successors(hist+((u, x),), mass*(1-prob)/len(ok))

    result = Counter()
    successors((), Fr(1))
    return result


def execute(tab, leaders, b, cap, stop, oracle):
    hist, tried, labels = [], [], []
    for slot in range(3):
        if stop and slot == 2 and hist[-1][0]:
            break
        x = hist[0][0] if slot == 1 else 0
        for trial in range(1 if slot in leaders else cap):
            label = (slot, trial, x)
            assert label not in labels
            u = oracle(label, len(labels))
            labels.append(label)
            y = tab[2*x+u]
            tried.append((u, x, y))
            if slot in leaders:
                prefix = y >> (2-b)
            if y >> (2-b) == prefix:
                hist.append((u, x))
                break
        else:
            return (tuple(hist), False), tried
    return (tuple(hist), True), tried


def loops():
    total = maxcost = tight = reuse = differences = 0
    for leaders in [(0,), (0, 1), (0, 2), (0, 1, 2)]:
        for cap, b, stop in product((1, 2), BIT, BIT):
            budget = len(leaders)+(3-len(leaders))*cap
            blocks = [(i, d) for i in range(3) for d in range(1 if i in leaders else cap)]
            for tab in product(range(4), repeat=4):
                observed, costs, indexed, streamed = (Counter() for _ in range(4))
                # The first response is an honest signature that also
                # verifies on an unqueried message with the same digest.
                for tape in product(BIT, repeat=budget):
                    total += 1
                    out, tried = execute(tab, leaders, b, cap, stop,
                                         lambda label, n: tape[blocks.index(label[:2])])
                    observed[out] += 1
                    # A chronological key-returning oracle can use that same
                    # sequence in encounter order. Count its views separately.
                    alt, trail = execute(tab, leaders, b, cap, stop, lambda label, n: tape[n])
                    streamed[alt, len(trail)] += 1
                    indexed[out, len(tried)] += 1
                    hist, done = out
                    costs[len(tried), done] += 1
                    maxcost = max(maxcost, len(tried))
                    assert len(tried) <= budget
                    if not done:
                        # An exhausted per-trial simulation returns its last pair.
                        queried = {(u, x) for u, x, _ in tried}
                        assert tried[-1][:2] in queried and len(hist) < 3
                        continue
                    shown = {tab[2*x+u] for u, x in hist}
                    all_pairs = {(u, x) for u, x, y in tried}
                    assert set(hist) <= all_pairs
                    assert shown <= {y for _, _, y in tried}
                    # Fresh message 2 has the same two images as message 0.
                    assert tab[hist[0][0]] in shown and (hist[0][0], 2) not in all_pairs
                    for u, x in all_pairs-set(hist):
                        reuse += int(tab[2*x+u] in shown)
                assert indexed == streamed
                exact = choices(tab, leaders, b, cap, stop)
                assert observed == Counter({out: mass*2**budget for out, mass in exact.items()})
                if b == 0 or cap == 1 or len(leaders) == 3:
                    assert all(n <= 3 for n, _ in costs)
                # A small keyed family with dependence across trials.
                real = Counter()
                for key in BIT:
                    out, tried = execute(tab, leaders, b, cap, stop,
                                         lambda label, n: key ^ (sum(label) % 2))
                    real[len(tried), out[1]] += 1
                def evaluate(c, bound):
                    return Fr(sum(v for (n, done), v in c.items() if done and n <= bound),
                              sum(c.values()))
                full = evaluate(costs, budget)
                for limit in range(budget+1):
                    r, f = evaluate(real, limit), evaluate(costs, limit)
                    differences += int(r != f)
                    # Replay of the first reply wins exactly on completed runs.
                    assert r <= abs(r-f)+full and f <= full
                    tight += int(f == full and 0 < f < 1 and limit < budget)
    assert maxcost == 5 and tight and reuse and differences
    return (f'loops: {total} tapes, maximum {maxcost}, {tight} nontrivial equalities at '
            f'smaller budgets, {reuse} covered rejected pairs, {differences} unequal win rates')


def followers():
    cases = 0
    for size in range(1, 5):
        for cap in range(1, 5):
            for image in product(BIT, repeat=size):
                runs = size**cap
                first = Counter()
                for path in product(range(size), repeat=cap):
                    index = next((j for j in range(cap) if image[path[j]]), None)
                    first[(cap, None) if index is None else (index+1, path[index])] += 1
                failed = first[cap, None]
                miss = Fr(image.count(0), size)
                assert failed == runs*miss**cap
                cost = sum(d*v for (d, _), v in first.items())
                assert cost == runs*sum(miss**d for d in range(cap))
                for d in range(1, cap+1):
                    for u in range(size):
                        assert first[d, u] == runs*image[u]*miss**(d-1)/size
                if miss != 1:
                    assert Fr(cost, runs-failed) == 1/(1-miss)
                cases += 1
    return f'followers: {cases} key-set, cap and predicate combinations'


def singleton():
    tests = 0
    # All depth-three adaptive request trees on two messages and two replies.
    for policy in product(BIT, repeat=7):
        def run(answer):
            replies = []
            i = 0
            for _ in range(3):
                x = policy[i]
                u = answer(x)
                replies.append((u, x))
                i = 2*i+1+u
            return tuple(replies)
        rf = Counter(run(f.__getitem__) for f in product(BIT, repeat=2))
        simulated = Counter()
        for keys in product(BIT, repeat=3):
            cache = {}
            def ask(x):
                if x not in cache:
                    cache[x] = keys[len(cache)]
                return cache[x]
            hist = run(ask)
            assert set(hist) == {(u, x) for x, u in cache.items()}
            simulated[hist] += 1
        assert simulated == rf+rf
        tests += 1
    return f'singleton: {tests} adaptive request policies'


def depth_two():
    """One height-two tree per instance, bit strings and two instances.
    Exhaust the bottom arrays, seeds, targets, signatures and one earlier
    position. The outer layer is a deterministic indexed test fixture.
    """
    cases = Counter()
    merge = Counter()
    upper = reused = changed_elsewhere = covered_upper = 0
    for seed, secrets in product(BIT, product(BIT, repeat=8)):
        def leaf(z, x):
            return x ^ (z & 1) ^ seed

        def node(i, level, loc, x, y):
            return x ^ y ^ i ^ level % 2 ^ loc ^ seed

        def compress(i, r):
            return (r & seed) ^ i

        levels = [[leaf(z, x) for z, x in enumerate(secrets)]]
        inputs = {}
        for level in (1, 2):
            old, new = levels[-1], []
            for v in range(len(old)//2):
                tw = (v >> (2-level), level, v % (4 >> level))
                inputs[tw] = old[2*v:2*v+2]
                new.append(node(*tw, *inputs[tw]))
            levels.append(new)
        roots = levels[-1]
        public = [compress(i, roots[i]) for i in BIT]
        assert (len(levels[0]), len(inputs), len(public)) == (8, 6, 2)
        # A fixed deterministic upper signature on a one-bit message.
        for inner in BIT:
            pk = seed ^ inner
            signed = [pk ^ i ^ public[i] for i in BIT]
            for z in range(8):
                i = z//4
                canonical = secrets[z], levels[0][z^1], levels[1][(z//2)^1]
                for sig in product(BIT, repeat=3):
                    candidate = leaf(z, sig[0])
                    equal = (candidate == levels[0][z])
                    first = None
                    for level in (1, 2):
                        pos = z >> level
                        tw = (i, level, pos % (4 >> level))
                        xy = [candidate, sig[level]]
                        if z & (1 << (level-1)):
                            xy.reverse()
                        candidate = node(*tw, *xy)
                        if not equal and first is None and candidate == levels[level][pos]:
                            assert xy != inputs[tw] and node(*tw, *inputs[tw]) == candidate
                            first = level
                    value = compress(i, candidate)
                    if sig == canonical:
                        assert candidate == roots[i] and value == public[i]
                    for token in BIT:
                        if token ^ pk ^ i != value:
                            continue
                        if value != public[i]:
                            assert token != signed[i]
                            changed_elsewhere += int(value == public[1-i])
                            # Let the prior position be z for message 0.
                            # Message 1 requests z as well. A changed-key
                            # upper win then passes the selected pair test,
                            # even though the bottom validity test fails.
                            history = {(z, 0)}
                            fresh = (z, 1)
                            assert fresh not in history
                            disclosed = {key for key, msg in history}
                            assert fresh[0] in disclosed and value != public[i]
                            covered_upper += 1
                            upper += 1
                            continue
                        assert token == signed[i]
                        for old in range(8):
                            if old == z:
                                case = 'covered'
                            elif equal:
                                assert leaf(z, sig[0]) == levels[0][z] and z != old
                                reused += int(sig[0] == secrets[old])
                                case = 'leaf'
                            elif candidate == roots[i]:
                                case = 'tree'
                                assert first in (1, 2)
                                merge[first] += 1
                            else:
                                case = 'compression'
                                assert candidate != roots[i] and compress(i, roots[i]) == value
                            cases[case] += 1
    assert covered_upper == upper
    assert len(cases) == 4 and upper and changed_elsewhere and all(merge[d] for d in (1, 2))
    assert sum(cases.values()) + 8*upper == 2*256*2*8*8*8
    return (f'height two: {dict(sorted(cases.items()))}, merges {dict(sorted(merge.items()))}, '
            f'{reused} equal strings at other indices, {upper} changed keys '
            f'({changed_elsewhere} equal to the other listed key)')


def visits():
    # Every raw digest consists of a one-bit index and two leaf bits.
    # Enumerate the actual rejected stream as well as the selected history.
    words = list(product(BIT, repeat=3))
    report = []
    for b in BIT:
        for count, size in [(2, 2), (3, 2), (3, 3)]:
            if b == 0 and size != 2:
                continue
            groups = (count+size-1)//size
            draws = groups + (count-groups)*2
            wins = Counter()
            totals = Counter()
            unseen = Counter()
            selected_by_cost = Counter()
            fail = 0
            for tape in product(words, repeat=draws):
                stream = iter(tape)
                used = count
                kept = []
                for i in range(count):
                    if i % size == 0:
                        first = next(stream)
                        kept.append(first)
                    else:
                        one = next(stream)
                        if b and one[0] != first[0]:
                            used += 1
                            one = next(stream)
                            if one[0] != first[0]:
                                break
                        kept.append(one)
                if len(kept) < count:
                    fail += 1
                    continue
                selected_by_cost[used, tuple(kept)] += 1
                for addr, x, y in words:
                    local = [word for word in kept if word[0] == addr]
                    need = (int(all(w[1] != x for w in local)) +
                            int(all(w[2] != y for w in local)))
                    r = len(local)
                    unseen[need] += 1
                    totals[r] += 1
                    wins[r] += (need == 0)
            # Given any possible count on completion, every allowed
            # selected history occurs equally often. Check full support.
            for cost in {v for v, _ in selected_by_cost}:
                masses = [v for (c, _), v in selected_by_cost.items() if c == cost]
                assert len(masses) == 8**count // 2**(b*(count-groups))
                assert len(set(masses)) == 1
            n = sum(totals.values())
            failure = (1-Fr(1, 2**b))**2
            assert Fr(fail, len(words)**draws) == 1-(1-failure)**(count-groups)
            assert Fr(fail, len(words)**draws) <= failure*(count-groups)
            for r in totals:
                assert Fr(wins[r], totals[r]) == (1-Fr(1, 2)**r)**2
            row = law(2, 1, 1, b, size, count)[2]
            assert all(Fr(unseen[j], n) == Fr(row[j], UNIT) for j in range(3))
            for z in (0, 1, 2, 11):
                s = Fr(1, 2**b)
                pgf = 1
                for start in range(0, count, size):
                    pgf *= 1-s+s*(1+(z-1)/(2*s))**min(size, count-start)
                assert pgf == sum(Fr(v, n)*z**r for r, v in totals.items())
                if z == 11:
                    assert sum(v for r, v in totals.items() if r >= 2) <= n*pgf/121
            # Check six binary digits by taking exact 64th powers.
            low, high = binary_digits(row[0], row[0], 6)
            pr = Fr(unseen[0], n)
            assert 2**int(64*low)*pr**64 <= 1 <= 2**int(64*high)*pr**64
            report.append(f'{b}/{size}/{count}={pr}')
    return 'raw streams, b/size/slots: '+', '.join(report)


def examples():
    # The two-key example in section 2. The hash returns the key as its
    # address, and always asks for leaf zero.
    raw = list(product(BIT, repeat=3))
    times = Counter(1 if a == x else 2 if a == y else 0 for a, x, y in raw)
    assert times == {1: 4, 2: 2, 0: 2}
    assert Fr(times[1], len(raw)) == Fr(1, 2)
    # The section 7 example, in chronological order.
    tape = (1, 0, 1, 0)
    (hist, ok), tried = execute((0, 2, 0, 2), (0, 2), 1, 2, False,
                                lambda label, n: tape[n])
    all_pairs = [e[:2] for e in tried]
    assert ok and all_pairs == [(1, 0), (0, 1), (1, 1), (0, 0)]
    assert (0, 1) not in hist and (0, 0) in hist and (1, 1) in hist
    # Two trees can require the union of multiple replies.
    words = list(product(BIT, repeat=2))
    joined = sum(z not in (a, b) and all(z[j] in (a[j], b[j]) for j in BIT)
                 for z, a, b in product(words, repeat=3))
    assert joined == 8
    return f'first/last/failure: {times[1]}/{times[2]}/{times[0]}, union-only targets: {joined}/64'


def registrations():
    # List every tweak, including collisions of input lengths for k=1,2.
    # Use three instances as well to exercise the general singleton case.
    tests = 0
    for n, k, a in product((1, 2, 3), (1, 2, 3), (1, 2, 3)):
        t = 2**a
        leaves = [(i, j, 0, z) for i, j, z in product(range(n), range(k), range(t))]
        nodes = [(i, j, y, z) for i, j, y in product(range(n), range(k), range(1, a+1))
                 for z in range(t >> y)]
        roots = [(i, 'compress') for i in range(n)]
        assert (len(leaves), len(nodes), len(roots)) == (n*k*t, n*k*(t-1), n)
        assert len(set(leaves+nodes+roots)) == n*(k*(2*t-1)+1)
        for targets, collection in ((nodes, leaves+roots), (roots, leaves+nodes)):
            assert not set(targets).intersection(collection)
        tests += 1
    for past in product(product(BIT, repeat=3), repeat=3):
        cache = set()
        asked = []
        for i, x, y in past:
            for index in ((i, 0, x), (i, 1, y)):
                if index not in cache:
                    asked.append(index)
                    cache.add(index)
        assert len(asked) == len(set(asked)) <= min(3*2, 8)
        assert cache == {(i, j, (x, y)[j]) for i, x, y in past for j in BIT}
    return f'registrations: {tests} parameter sets and {8**3} opening histories'


def atom(seed, secrets, keys, limit, mode):
    # Each of two indices has two one-bit leaves and a one-bit root.
    # The final two secret bits belong to two indexed upper locations.
    # This toy is a test of the interfaces, with no hardness assumption.
    def digest(key, msg):
        return (seed ^ pk ^ key ^ (msg & 1), key ^ ((msg >> 1) & 1))

    def leaf(i, j, value):
        return value ^ seed ^ j ^ i

    def public(i, pair):
        return pair[0] ^ (seed & pair[1]) ^ i

    def build():
        all_leaves, vector = [], []
        for i in BIT:
            xs = [leaf(i, j, secrets[2*i+j]) for j in BIT]
            all_leaves.extend(xs)
            vector.append(public(i, xs))
        return all_leaves, vector
    leaves, vector = build()
    pk = seed ^ secrets[4] ^ secrets[5]

    def sign_above(i, value):
        return value ^ secrets[4+i] ^ secrets[5-i] ^ i

    indexed = [sign_above(i, vector[i]) for i in BIT]
    # Register each forest location in the hidden-seed stage. The list
    # can be built without pk, the upper keys or any external message.
    def query(tweak, arg):
        kind, index = tweak
        if kind == 'F':
            return leaf(index//2, index % 2, arg)
        if kind == 'TRH':
            return arg[0] ^ (seed & arg[1])
        assert kind == 'TRCO'
        return arg ^ index
    if mode == 'upper':
        hidden_leaves = [query(('F', z), secrets[z]) for z in range(4)]
        listed = [query(('TRCO', i), query(('TRH', i), hidden_leaves[2*i:2*i+2]))
                  for i in BIT]
        assert listed == vector
        indexed = [sign_above(i, listed[i]) for i in BIT]
    used, selected, requests = 0, [], []
    # The only two calls may repeat. The domain includes the public context.
    for slot in BIT:
        x = 0 if not selected else selected[0][1]
        requests.append((seed, pk, x))
        for _ in range(1+slot):
            if used == limit:
                return ('cut', tuple(selected), used)
            u = keys[used]
            used += 1
            i, j = digest(u, x)
            if slot == 0:
                leader = i
            if i == leader:
                break
        else:
            return ('cut', tuple(selected), used)
        if mode == 'bottom':
            # A forwarding reduction recovers the index from the key
            # and the submitted context rather than from the trial tape.
            external = requests[-1][2]
            returned, _ = digest(u, external)
            token = sign_above(returned, vector[returned])
        elif mode == 'upper':
            token = indexed[i]
        else:
            token = sign_above(i, vector[i])
        selected.append((u, secrets[2*i+j], leaves[(2*i+j)^1], token))
    # A fixed test output depends on the public view and has fresh message 2.
    u, z, sibling, token = selected[0]
    final = 2
    i, j = digest(u, final)
    assert (seed, pk, final) not in requests
    pair = [leaf(i, j, z), sibling]
    if j:
        pair.reverse()
    candidate = public(i, pair)
    token ^= selected[1][0]
    valid = (token ^ pk ^ seed ^ i) == candidate
    if valid and candidate != vector[i]:
        assert candidate != vector[i] and token != indexed[i]
        event = 'upper'
    elif valid:
        assert candidate == vector[i]
        event = 'bottom'
    else:
        event = 'loss'
    return event, tuple(selected), used


def hybrids():
    def keyed(n):
        return [tuple(k ^ (i & 1) for i in range(n)) for k in BIT]
    def distribution(sk, mk, limit, mode='full'):
        outcomes = Counter(atom(seed, arr, tape, limit, mode)
                           for seed, arr, tape in product(BIT, sk, mk))
        total = sum(outcomes.values())
        result = Counter()
        for (event, hist, used), mass in outcomes.items():
            assert used <= limit
            result[event] += Fr(mass, total)
        return result, outcomes
    arrays = list(product(BIT, repeat=6))
    draws = list(product(BIT, repeat=3))
    def win(law):
        return law['upper']+law['bottom']
    summary = []
    for limit in range(4):
        first = distribution(keyed(6), keyed(3), limit)[0]
        middle = distribution(arrays, keyed(3), limit)[0]
        last, views = distribution(arrays, draws, limit)
        for mode in ('upper', 'bottom'):
            assert views == distribution(arrays, draws, limit, mode)[1]
        assert win(first) == ((win(first)-win(middle)) + (win(middle)-win(last))
                              + last['upper'] + last['bottom'])
        # Treat a global cutoff as a win for the two distinguishers.
        def enlarged(law):
            return win(law)+law['cut']
        assert win(distribution(keyed(6), keyed(3), 3)[0]) <= enlarged(first)
        assert enlarged(first) == (enlarged(first)-enlarged(middle)
                                    + enlarged(middle)-enlarged(last)
                                    + win(last)+last['cut'])
        summary.append((win(first),win(middle),win(last),last['cut'],last['bottom'],last['upper']))
    assert last['cut'] and last['bottom'] and last['upper'] and last['loss']
    assert summary[-1] == (Fr(1, 2), Fr(1, 2), Fr(3, 8), Fr(1, 4), Fr(3, 32), Fr(9, 32))
    return ('hybrids (real, secret switch, both switches, cutoff, bottom, upper): '
            + ' '.join('(' + ', '.join(map(str, row)) + ')' for row in summary))
