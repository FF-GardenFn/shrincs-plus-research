"""Independent finite checks for the joint expansion and the backward calculation."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import comb, factorial


if not __debug__:
    raise SystemExit("Enable assertions.")


def sign(i, j):
    return (-1)**bin(i & j).count("1")


def mix(v):
    return tuple(sum(sign(i,j)*x for j,x in enumerate(v)) for i in range(4))


def phase(v, table, mask):
    return tuple(a*sign(y,mask) for a,y in zip(v,table))


def split_amplitude(base, actual, labels):
    # The three labels are output, first draw, second draw. The first sign
    # comes after query two. The second comes after query three.
    vectors = {0: (1,)*4}
    for step, mask in enumerate((1,3,2)):
        after = defaultdict(lambda:[0]*4)
        owners = {}
        for made,v in vectors.items():
            live = list(base)
            for j,z in enumerate(labels):
                if made >> j & 1:
                    live[z] = actual[z]
            for i,value in enumerate(phase(v,live,mask)):
                after[made][i] += value
            for j,z in enumerate(labels):
                if made >> j & 1:
                    continue
                now = made | (1<<j)
                change = v[z]*(sign(actual[z],mask)-sign(base[z],mask))
                # Terms arriving by different last insertions have disjoint support.
                assert (now,z) not in owners or owners[now,z] == j
                owners[now,z] = j
                after[now][z] += change
        vectors = {made:mix(v) for made,v in after.items()}
        if step == 1:
            merged = defaultdict(lambda:[0]*4)
            for made,v in vectors.items():
                for i,x in enumerate(v):
                    merged[made | 2][i] += x
            vectors = merged
    return sum(v[labels[0]] for v in vectors.values())


def history_check():
    # Scalar histories of three public inputs, evaluating both the full
    # product and every order of installation, with the final output fixed.
    cells = range(4)
    hits = components = cancel = reinforce = nontrivial = 0
    support_tests = 0
    for T in product(cells,repeat=4):
        for u,v in product(range(2),repeat=2):
            g = 2*(u^(T[u]//2))+v
            for z in cells:
                if len({z,u,g})!=3 or T[z]^T[u]!=2 or T[z]//2!=T[g]//2:
                    continue
                idx = z,u,g
                direct = 0
                paths = []
                for a,b,c in product(cells,repeat=3):
                    mix = sign(a,b)*sign(b,c)*sign(c,z)
                    direct += mix*sign(T[a],1)*sign(T[b],3)*sign(T[c],2)
                    paths.append(((a,b,c),mix))
                hits += direct*direct
                for hidden in product(cells,repeat=3):
                    base = dict(zip(idx,hidden))
                    parts = Counter()
                    supports = defaultdict(lambda:defaultdict(set))
                    # A label gets a natural deadline or one earlier query
                    # on its own cell. Expand scalar paths independently.
                    for ins,mix in paths:
                        times = [[i for i in range(d) if ins[i]==w]+[d]
                                 for w,d in zip(idx,(3,2,3))]
                        for starts in product(*times):
                            weight = mix
                            tag = []
                            for i,(x,mask) in enumerate(zip(ins,(1,3,2))):
                                final = sign(T[x],mask)
                                if x not in base or i>starts[idx.index(x)]:
                                    weight *= final
                                elif i==starts[idx.index(x)]:
                                    if x==u and i==2:
                                        weight *= final
                                    else:
                                        tag.append((i,x))
                                        weight *= final-sign(base[x],mask)
                                else:
                                    weight *= sign(base[x],mask)
                            if weight and tag:
                                key = tuple(i for i,x in tag),tuple(sorted(x for i,x in tag))
                                label = tag[-1][1]
                                supports[key][label].add(ins[tag[-1][0]])
                            parts[tuple(tag)] += weight
                    for groups in supports.values():
                        if len(groups)>1:
                            assert sum(map(len,groups.values()))==len(set.union(*groups.values()))
                            support_tests += 1
                    assert sum(parts.values())==direct
                    # Group final amplitudes with equal slot and label sets.
                    grouped = defaultdict(list)
                    for tag,value in parts.items():
                        if value:
                            grouped[tuple(i for i,x in tag),tuple(sorted(x for i,x in tag))].append(value)
                    for block in grouped.values():
                        if len(block)>1:
                            nontrivial += 1
                            diff = sum(block)**2 - sum(a*a for a in block)
                            cancel += diff<0
                            reinforce += diff>0
                    components += 1
    assert cancel and reinforce and nontrivial == cancel + reinforce
    return F(hits,256*4*256), components, support_tests, cancel, reinforce


def quantum():
    # All real tables, keys and outputs. The second message depends on the
    # measured first reply. A two-bit digest is a pair of addressed leaves
    # for a single address. Count advancements {0}, then {1}.
    cells = range(4)
    trials = hits = 0
    for table in product(cells,repeat=4):
        v = (1,)*4
        for mask in (1,3,2):
            v = mix(phase(v,table,mask))
        assert sum(x*x for x in v) == 4**4
        for first,key in product(range(2), repeat=2):
            second = 2*((table[first] >> 1) ^ first)+key
            for z in cells:
                if z in (first,second) or first == second:
                    continue
                if table[z]^table[first] != 2 or (table[z]^table[second]) & 2:
                    continue
                hits += v[z]**2
                labels = (z,first,second)
                for hidden in product(cells,repeat=3):
                    base = list(table)
                    for i,x in zip(labels,hidden):
                        base[i] = x
                    assert split_amplitude(base,table,labels) == v[z]
                    trials += 1
    # Each ordered triple is tested again with target, conditioned
    # prescribed values and unrestricted base table sampled separately.
    alt = 0
    for base in product(cells,repeat=4):
        for z,f,g in permutations(cells,3):
            if f >= 2:
                continue
            for target in cells:
                first = target^2
                if g//2 != ((first >> 1)^f):
                    continue
                for last in (target, target^1):
                    actual = list(base)
                    actual[z],actual[f],actual[g] = target,first,last
                    v = (1,)*4
                    for mask in (1,3,2):
                        v = mix(phase(v,actual,mask))
                    alt += v[z]**2
    direct = F(hits,4**4*4*4**4)
    # Prescribe the exact first mask (mass 1/4), then the second bit (1/2).
    changed = F(alt,4**4*4*4**4*4*2*4*2)
    assert 0 < direct == changed <= 1
    for q in range(6):
        for m in range(6):
            for s in range(m+1):
                # Count assignments to distinct insertion slots, with or
                # without the output. Check the squared coefficient inequality.
                for extra in (0,1):
                    j = s+extra
                    assert sum(1 for _ in permutations(range(q),j)) == comb(q,j)*factorial(j)
                if s <= q:
                    assert s+1 <= (2*s+1)**2
                    assert factorial(s+1) >= 2**s
                    assert factorial(s)*comb(q,s) <= q**s
                    a = factorial(s)*comb(q,s)**2
                    b = 4*factorial(s+1)*comb(q,s+1)**2
                    gap = F((2*q+1)**2*q**(2*s),2**s)-a-b
                    assert gap >= 0 and gap*gap >= 4*a*b
    return trials, direct


def rows(p):
    s = p.Shape("row", 1,1,2,1,2,(),3,1)
    # All raw digests on an address bit and two leaves, target zero.
    matches = [frozenset(i for i in range(2) if d < 4 and not (d >> i & 1))
               for d in range(8)]
    subsets = sorted(set(matches), key=lambda c:(len(c),sorted(c)))
    universe = list(product(matches, repeat=s.L))
    bad = set()
    count = 0
    for unseen in subsets:
        d = len(unseen)
        for allowed in subsets:
            if not allowed <= unseen:
                continue
            r = len(allowed)
            for j in range(1,r+1):
                def hit(m):
                    return (m & unseen) <= allowed and len(m & unseen) == j
                mu = s.L*s.p*comb(r,j)*F(1,2**d)
                assert mu == F(s.L*sum(map(hit,matches)),len(matches))
                cap = p.upper_count(mu,s.tail)
                freq = Counter(sum(map(hit,row)) for row in universe)
                for c in range(s.L+1):
                    v = mu/s.L
                    assert F(freq[c],len(universe)) == comb(s.L,c)*v**c*(1-v)**(s.L-c)
                tail = {i for i,row in enumerate(universe) if sum(map(hit,row)) > cap}
                assert F(len(tail),len(universe)) <= F(1,2**(10*s.tail//7))
                bad.update(tail)
                count += 1
        mean = s.L*s.p*(1-F(1,2**d))
        floor = mean-p.roots(2*s.tail*s.L*s.p)[1]
        counts = [sum(bool(m & unseen) for m in row) for row in universe]
        freq = Counter(counts)
        v = mean/s.L
        for c in range(s.L+1):
            assert F(freq[c],len(universe)) == comb(s.L,c)*v**c*(1-v)**(s.L-c)
        low = {i for i,c in enumerate(counts) if c < floor}
        assert F(len(low),len(universe)) <= F(1,2**(10*s.tail//7))
        bad.update(low)
    assert F(len(bad),len(universe)) <= p.bad_row(s)
    # A nonempty upper and lower tail at a larger number of keys.
    for length in (32,64):
        weights = [comb(length,i) for i in range(length+1)]
        c = F(length,2)
        cap = p.upper_count(c,3)
        floor = c-p.roots(6*c)[1]
        for test in (lambda i:i>cap,lambda i:i<floor):
            bad_mass = sum(w for i,w in enumerate(weights) if test(i))
            assert 0 < F(bad_mass,2**length) <= F(1,16)
    return len(universe),count


def paths(p):
    s = p.Shape("paths",2,1,3,1,2,(),1,0)
    u = F(1,2)
    # Raw disclosures. The low three bits indicate matches on a visit.
    outcomes = range(16)
    hist = Counter()
    moments = winners = 0
    for raw in product(outcomes,repeat=s.N):
        opened = 0
        seq = []
        for digest in raw:
            mask = digest if digest < 8 else 0
            seq.append(bin(mask & ~opened).count("1"))
            opened |= mask
        moments += sum(d < 8 for d in raw)**s.k
        if opened == 7:
            winners += 1
            hist[tuple(seq)] += 1
    denom = len(outcomes)**s.N
    x = F(winners,denom)
    assert p.coverage(s) == p.by_visits(s) == (x,x)
    assert p.moment(s) == F(moments,denom*2**s.k)
    assert p.iterate(s,p.build(s,3,ideal=True))[0] == x
    assert sum(hist.values()) == winners
    missing_stays = F()
    for seq, weight in hist.items():
        d = s.k
        moving = holds = F(1)
        for j in seq:
            if j:
                moving *= s.p*comb(d,j)*u**d
            else:
                holds *= 1-s.p+s.p*u**d
            d -= j
        assert moving*holds == F(weight,denom)
        missing_stays += moving
    assert x <= missing_stays <= x/(1-s.p+s.p*u**s.k)**s.N

    q = 3
    arcs = p.build(s,q)
    # Compare matrix power and binomial mixture with a sum over all
    # progress paths and actual choices of labels at prescribed steps.
    vec = {(0,0):F(1)}
    for _ in range(s.N):
        following = defaultdict(F)
        for start,v in vec.items():
            following[start] += (1-s.p)*v
            for end,w in arcs[start]:
                following[end] += s.p*w*v
        vec = following
    value = sum(v for (d,b),v in vec.items() if d == s.k)
    total = F()
    mixed = 0
    for seq in hist:
        d = b = 0
        fixed = []
        coeff = F(1)
        for j in reversed(seq):
            if not j:
                coeff *= min(1,1-s.p+s.p*u**d +
                             (p.roots(2*s.tail*s.L*s.p)[1]+2*s.k+2)/s.L)
                continue
            d += j
            mu = s.L*s.p*comb(d-b,j)*u**d
            bulk = (p.upper_count(mu,s.tail)+s.k+2)/s.L
            forced = s.p*u**j*(1+q*p.roots(F(2,s.L))[1])**2
            if forced*comb(d-b,j) < bulk:
                fixed.append(j)
                b += j
                coeff *= forced
            else:
                coeff *= bulk
                mixed += b > 0
        def choices(left, sizes):
            if not sizes:
                return 1
            return sum(choices(left-set(supplied),sizes[1:]) for supplied in
                       combinations(sorted(left),sizes[0]))
        total += coeff*choices(set(range(s.k)),fixed)
    assert mixed > 0 and total == value
    result = p.iterate(s,arcs)[0]
    assert value <= result < value + F(1,2**700)
    assert result >= x
    import crosscheck
    y,_,_,_ = crosscheck.horner(s.N,2**s.h,s.k,s.t,s.L,s.tail,q)
    # The two grids give upper estimates for the same exact policy.
    assert y[0] <= value <= y[1] + F(1,2**185)
    assert crosscheck.covered(s.N,2**s.h,s.k,s.t)==(x,x)
    assert crosscheck.moment(s.N,2**s.h,s.k,s.t)==p.moment(s)
    # Finite arithmetic and switch tests on a literal integer sweep.
    toy = p.Shape("tiny",2,5,1,3,6,(),3,1)
    v = p.moment(toy)
    x1 = p.coverage(toy)
    assert x1[0] == x1[1] and x1 == p.by_visits(toy)
    for q in range(1,33):
        left = p.left_value(toy,v,q)
        right = p.roots(p.beta(toy,q)*x1[0])
        lo,hi = [x1[0]+p.beta(toy,q)+2*r for r in right]
        assert (left > hi) == (left > lo) == p.after_crossing(toy,v,x1[0],q)
    for q in range(1,65):
        low,high = p.log_bounds(F(q))
        assert low <= high and high-low <= F(1,2**59)
        assert (1 << int(low)) <= q < (1 << (int(high)+1))
    return len(hist),x,mixed


def check(p):
    # Bound ln(2) using the first three terms at 1/3 and a geometric tail.
    a = sum(F(2,(2*j+1)*3**(2*j+1)) for j in range(3))
    assert F(693,1000) < a < a + F(2,7*3**7)*F(9,8) < F(7,10)
    trials, direct = quantum()
    actual,components,support,destructive,constructive = history_check()
    assert actual == direct and components == trials
    tables, tests = rows(p)
    size, x, mixed = paths(p)
    records = [f"Joint query expansion  {trials} component checks  event probability {direct}",
            f"Disjoint supports {support}  destructive groups {destructive}  constructive groups {constructive}",
            f"Row counts  {tables} rows  {tests} positive tests",
            f"First matches  {size} size paths  independent X {x}  mixed steps {mixed}"]
    figures = dict(trials=str(trials), direct=str(direct), tables=str(tables),
                   tests=["zero","one","two","three","four","five","six"][tests],
                   paths=str(size), exact=str(x))
    figures.update(support=str(support),destructive=str(destructive),
                   constructive=str(constructive))
    return records, figures
