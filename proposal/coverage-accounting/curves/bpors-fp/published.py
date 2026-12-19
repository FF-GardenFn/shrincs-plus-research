"""Per-parameter coverage, comparisons and reference-routing enclosures."""
from fractions import Fraction as F
from functools import lru_cache

from contraction import compute, geometry
from curves import independent_curves
from baseline import LENGTH, decimal
from enclose import boxes, route, visit_boxes, difference_boxes
from octopus import rate
from parameters import PUBLISHED
from partial import active
from results import delta, endpoints, number
from counts import SAVED, load
from patterns import distinct, singletons, stars
from shape import active_prefix
from projection import additions as two_child_additions



@lru_cache(None)
def networks_for_intro():
    from networks import network
    return network(PUBLISHED["intro"][0],(5,6))


def checks_for_sizes():
    from contraction import integrate, power_sum
    from enumerate_small import by_union
    from enclose import small_check
    from contraction import tensor
    from octopus import mass, sizes
    from orbits import two_tensor
    from projection import marked, positional
    from networks import exhaustive
    from projection import exhaustive as check_children
    from projection import partial_overlap
    from contraction import contract
    from enumerate_small import oct_size
    from itertools import accumulate, combinations
    from collections import Counter
    from parameters import Params, TOY
    from counts import least_cell
    from orbits import pair
    from itertools import product
    from enumerate_small import candidates
    for poly in ((2,3,1),(-1,0,2,7)):
        for k in range(1,10):
            for cap in range(k*(len(poly)-1)+1):
                assert power_sum(list(poly),k,cap)==mass([poly]*k,cap)
    for p in (TOY, Params(2,1,5,2,6), Params(3,1,3,1,8)):
        low,width,_ = geometry(p)
        joint,ambient = by_union(p,3,True)
        if p.K==2:
            sums=partial_overlap(p,p.k)
            assert all(v<=ambient[2] if i%2 else v>=ambient[2] for i,v in enumerate(sums))
        for r in (1,2,3):
            data = tensor(p,r,low,width)
            assert least_cell(p,r) == data[0]
            assert integrate(p,r,data)==(joint[r],ambient[r])
            assert contract(p,r,data)==(joint[r],ambient[r])
            if r == 3 and p.K == 2:
                import orbits
                assert data == orbits.three_tensor(p)
                assert orbits.triple_pair(p,data) == (joint[3],ambient[3])
            if r==2:
                assert data == two_tensor(p)
                if p.K==2:
                    assert pair(p,data)==(joint[2],ambient[2])
                least,most,y,u = positional(p)
                assert least<=joint[2]<=most and y==ambient[2]
                assert u==independent_curves(*p[:4],3)[1][2]
    # The perfect-subtree cut of this left-filled tree is at depth five.
    uneven = Params(2,1,33,2,12)
    lo,hi,h,_ = positional(uneven)
    joint,uncapped = pair(uneven, two_tensor(uneven))
    assert lo <= joint <= hi and uncapped == h
    for t,k in ((7,3),(8,4),(11,4)):
        for a in range(k+1):
            expected=Counter()
            masks=Counter()
            height = (t-1).bit_length()
            extra = t - (1 << (height-1))
            def branch(i):
                if i < 2*extra:
                    return i >> (height-2)
                return (i-extra) >> (height-3)
            for S in combinations(range(t),a):
                costs=Counter(oct_size(t,B) for B in combinations(range(t),k) if set(S)<=set(B))
                key = oct_size(t,S),tuple(sorted(costs.items()))
                expected[key] += 1
                mask = sum(1 << pos for pos in {branch(i) for i in S}) if a < k else 0
                masks[key,mask] += 1
            actual=Counter()
            for w,c,v in marked(t,k,a):
                actual[c,tuple((i,x) for i,x in enumerate(v) if x)]+=w
            assert actual==expected
            observed = Counter()
            for w,c,v,mask in marked(t,k,a,2):
                key = c,tuple((i,x) for i,x in enumerate(v) if x)
                observed[key,mask] += w
            assert observed == masks
        p=Params(2,1,t,k,2+len(sizes(t,k)[k]))
        low,width,_=geometry(p)
        reference=tensor(p,2,low,width)
        def check_histograms(cheap,dear):
            for i in range(0,len(reference),width):
                rows=[tuple(accumulate(v[i:i+width])) for v in (dear,reference,cheap)]
                assert all(a<=b<=c for a,b,c in zip(*rows))
                assert len({v[-1] for v in rows})==1
        for depth in (1,2):
            positional(p,check_histograms,depth)
    exhaustive()
    check_children()
    check_children(Params(2,1,5,2,6))
    # Explicit ordered tuples of histories using both target buckets once.
    raw = list(candidates(TOY))
    hist = [s for s,ok in raw if ok]
    targets = [(s,ok) for s,ok in raw if s&0xf0f0==0]
    for r,(a,b) in distinct(TOY).items():
        hits = passes = 0
        for histories in product(hist,repeat=r):
            masks = [sum(1<<i for i in range(2) if h & (15<<(8*i))) for h in histories]
            if 0 in masks or sum(masks)!=3 or (r==2 and set(masks)!={1,2}):
                continue
            union = 0
            for h in histories:
                union |= h
            for s,ok in targets:
                if union&s==s:
                    hits += 1
                    passes += ok
        den = len(targets)*len(hist)**r
        assert (a,b)==(F(passes,den),F(hits,den))
    for special, cases in enumerate((singletons(TOY,3),stars(TOY,3))):
      for r,(a,b,u) in cases.items():
        at = {s:[0,0] for s,_ in targets}
        permitted = [h for h in hist if h&0xf0f]
        cap = 0
        for hs in product(permitted, repeat=r):
            if sum(bool(h&15) and bool(h&0xf00) for h in hs)!=special:
                continue
            union = 0
            for h in hs:
                union |= h
            for s,ok in targets:
                if union&s==s:
                    at[s][0] += ok
                    at[s][1] += 1
            from curves import capacity_count
            m = sum(bool(h&15) for h in hs)
            cap += capacity_count(4,2,m)*capacity_count(4,2,r+special-m)
        den = len(targets)*len(hist)**r
        assert (a,b,u) == (F(sum(x for x,y in at.values()),den),
                           F(sum(y for x,y in at.values()),den),F(cap,den))
    small_check()


def series(p, known, upper, diagnostic=False, extra=None):
    q = F(p.D-1,p.D)**p.K
    limits = active(upper,q)
    additions = {}
    for j,(c,h) in distinct(p).items():
        if diagnostic:
            c = h
        if j>=len(known):
            additions[j] = c, limits[j]-h+c
    if p.k <= 5:
        for j,(c,h,u) in singletons(p,max(p.K+1,8)).items():
            if j>=len(known):
                x = h if diagnostic else c
                if j == p.K:
                    assert additions[j]==(x,limits[j]-u+x)
                additions[j] = x, limits[j]-u+x
    if p==PUBLISHED["intro"][0]:
        for j,(c,h,u) in stars(p,7).items():
            if j>=len(known):
                assert j>p.K
                a,b = additions.get(j,(F(0),limits[j]))
                x = h if diagnostic else c
                additions[j] = a+x, b-u+x
        for j,(c,h,u) in networks_for_intro().items():
            if j>=len(known):
                a,b = additions[j]
                x = h if diagnostic else c
                additions[j] = a+x, b-u+x
    if extra:
        for j,entry in extra.items():
            if len(entry) == 3:
                x,part_upper,capacity = entry
                assert j > p.K and j not in additions
                y = limits[j] - capacity + part_upper
                if j < len(known):
                    assert x <= active(known,q)[j] <= y
                    continue
            else:
                x,y = entry
            a,b = additions.get(j,(F(0),limits[j]))
            additions[j] = max(a,x),min(b,y)
    q, bounds = boxes(p,known,upper,additions)
    visits = visit_boxes(q,bounds)
    assert all(a==b==x for (a,b),x in zip(visits,known))
    routing = route(q,bounds)
    return visits, routing, difference_boxes(q,bounds), active_prefix(q,bounds)


def fraction_pair(x):
    return [str(a) for a in x]


def extend(name, p, existing, lines):
    raw, upper = independent_curves(*p[:4],LENGTH)
    extras = dropped_extras = None
    if name=="intro":
        exact = existing["exact"].copy()
        h = existing["h"].copy()
        from contraction import tensor
        from orbits import two_tensor
        total, first, x, y = compute(p,2)
        low,width,_ = geometry(p)
        assert tensor(p,2,low,width) == two_tensor(p)
        assert (x,y)==(exact[2],h[2])
        lines.append(f"CHECKED {name} general contraction r=2 tensor {total} {first} exact {x} H {y}")
        for j,entries in networks_for_intro().items():
            lines.append(f"CHECKED {name} networks r={j} " + " ".join(map(str,entries)))
    else:
        exact,h = [F(0),F(1,p.omega)], [F(0),F(1,p.omega)]
        if name == "128-24":
            from projection import positional
            from orbits import two_tensor
            from orbits import pair
            from counts import least_cell
            data = two_tensor(p)
            assert data[0] == least_cell(p,2)
            assert F(sum(data), p.n*(p.D*p.n)**2)**p.K == raw[2]
            x,y = pair(p,data)
            extras,dropped_extras = two_child_additions(p,data,data)
            lo,hi,exact_h,bound = positional(p)
            assert lo <= x <= hi and y==exact_h and bound==upper[2]
            lines.append(f"CHECKED {name} positional bounds {lo} through {hi} H {exact_h}")
            lines += [f"CHECKED {name} r=2 tensor {sum(data)} {data[0]}",
                      f"CHECKED {name} r=2 exact {x}",
                      f"CHECKED {name} r=2 ignoring target acceptance {y}"]
        elif name == "256-24":
            from projection import overlap_coverage
            (x,y),record = load(name,p,2,raw,upper)
            assert y == overlap_coverage(p)
            lines += record
            lines.append(f"CHECKED {name} independent overlap count for H(2) agrees")
        else:
            from orbits import two_tensor
            from contraction import contract
            data = two_tensor(p)
            total, first = sum(data), data[0]
            x,y = contract(p,2,data)
            assert F(total,p.n*(p.D*p.n)**2)**p.K == raw[2]
            lines += [f"CHECKED {name} r=2 tensor {total} {first}",
                      f"CHECKED {name} r=2 exact {x}",f"CHECKED {name} r=2 ignoring target acceptance {y}"]
        exact.append(x)
        h.append(y)
        if name == "128s":
            from contraction import projective_count
            from counts import least_cell
            total, cell, x, y = projective_count(p,3)
            assert cell == least_cell(p,3)
            assert F(total,p.n*(p.D*p.n)**3)**p.K == raw[3]
            lines += [f"CHECKED {name} r=3 tensor {total} {cell}",
                      f"CHECKED {name} r=3 exact {x}", f"CHECKED {name} r=3 ignoring target acceptance {y}"]
            exact.append(x)
            h.append(y)
        elif name in SAVED and name != "256-24":
            (x,y),record = load(name,p,3,raw,upper)
            lines += record
            exact.append(x)
            h.append(y)
    tau = rate(p)
    for r in range(1,len(exact)):
        assert 0<exact[r]<=h[r]<=upper[r] and tau*h[r]<exact[r]
        if r>=2:
            assert exact[r]<raw[r]
    visits, routed, dc, through_c = series(p,exact,upper,False,extras)
    hv, hr, dh, through_h = series(p,h,upper,True,dropped_extras)
    assert all(l <= x and u <= y for (l,u),(x,y) in zip(visits,hv))
    assert all(x>0 for x in delta(exact))
    for label,values in (("C",routed),("H",hr)):
        lines.append(f"CHECKED {name} {label} reference intervals " + " ".join(
            x for z in values for x in endpoints(z)))
    if name=="intro":
        old = existing.get("original_bounds")
        if old:
            assert decimal(routed[2][0]) > old[4] and decimal(routed[2][1]) < old[5]
    compare = []
    for r in range(1,len(exact)):
        c,y,v,u = exact[r],h[r],raw[r],upper[r]
        compare.append([str(x) for x in (c,y,v,u,c/v,y/v,c/u,c/y,tau*y,c/(tau*y))])
    return {
        "through": len(exact)-1, "tau": str(tau), "comparison": compare,
        "columns": ["C","H","raw","U","C/raw","H/raw","C/U","C/H","tau*H","C/(tau*H)"],
        "positive_C": through_c, "positive_H": through_h,
        "second_C_bounds": list(map(fraction_pair,dc)), "second_H_bounds": list(map(fraction_pair,dh)),
        "C_bounds": list(map(fraction_pair,visits)), "H_bounds": list(map(fraction_pair,hv)),
        "routing": {label:{field:endpoints(pair) for field,pair in
                    zip(("sigma_i","change","log2_ratio"),values)}
                    for label,values in (("C",routed),("H",hr))},
        "status": "CHECKED"}


def partial_wide(name,p,lines):
    """Use exact target-dropped coverage and positional bounds for C(2)."""
    from projection import positional
    raw,upper=independent_curves(*p[:4],LENGTH)
    from projection import partial_overlap
    extra = []
    lo,hi,h,u=positional(p, lambda x,y: extra.extend(two_child_additions(p,x,y)))
    # A second derivation of the sign. Truncate the overlap sum after
    # one and two exclusions using the original tree recursion.
    uncut,minus,plus = partial_overlap(p,2)
    assert uncut == u and minus <= h <= plus < raw[2]
    lines.append(f"CHECKED {name} Bonferroni bounds for H(2) {minus} to {plus} below raw {raw[2]}")
    assert u==upper[2] and 0 < h <= u
    q = F(p.D-1,p.D)**p.K
    inactive = 2*q*raw[1]
    hv,hr,dh,through_h=series(p,[F(0),raw[1],h],upper,True,extra[1])
    extra[0][2] = (lo-inactive,hi-inactive)
    visits,routed,dc,through_c=series(p,[F(0),raw[1]],upper,False,extra[0])
    lo,hi=visits[2]
    tau=rate(p)
    assert 2*raw[1]<lo<=hi<=h and hi<raw[2] and lo>tau*h
    lines.append(f"CHECKED {name} r=2 C lower {lo} upper {hi} exact H {h}")
    for label,values in (("C",routed),("H",hr)):
        lines.append(f"CHECKED {name} {label} reference intervals " + " ".join(
            x for z in values for x in endpoints(z)))
    return {
        "through":1, "tau":str(tau),"through_H":2,
        "overlap_check": fraction_pair((minus/raw[2],plus/raw[2])),
        "columns":["C","H","raw","U","C/raw","H/raw","C/U","C/H","tau*H","C/(tau*H)"],
        "comparison":[list(map(str,(raw[1],raw[1],raw[1],raw[1],1,1,1,1,tau*raw[1],1/tau)))],
        "bounded_pair":[fraction_pair((a,b)) for a,b in
                        ((lo,hi),(h,h),(raw[2],raw[2]),(u,u),(lo/raw[2],hi/raw[2]),
                         (h/raw[2],h/raw[2]),(lo/u,hi/u),(lo/h,hi/h),(tau*h,tau*h),(lo/(tau*h),hi/(tau*h)))],
        "positive_C": through_c, "positive_H": through_h,
        "second_C_bounds": list(map(fraction_pair,dc)), "second_H_bounds": list(map(fraction_pair,dh)),
        "C_bounds":list(map(fraction_pair,visits)), "H_bounds":list(map(fraction_pair,hv)),
        "routing": {label:{field:endpoints(pair) for field,pair in
                    zip(("sigma_i","change","log2_ratio"),values)}
                    for label,values in (("C",routed),("H",hr))},
        "status":"CHECKED"}


def at_two(data):
    if "bounded_pair" in data:
        return [tuple(map(F,z)) for z in data["bounded_pair"]]
    return [(F(x),F(x)) for x in data["comparison"][1]]


def further_ratios(p,data):
    """All remaining comparisons through six visits, with interval division."""
    raw,upper=independent_curves(*p[:4],LENGTH)
    tau=rate(p)
    rows={}
    for r in range(max(3,data["through"]+1),7):
        a,b=map(F,data["C_bounds"][r])
        e,f=map(F,data["H_bounds"][r])
        v,u=raw[r],upper[r]
        assert 0 < a <= b <= f <= u and a <= e <= f
        low,high=a/f,min(F(1),b/e)
        rows[str(r)] = [fraction_pair(pair) for pair in (
            (a,b),(e,f),(v,v),(u,u),(a/v,b/v),(e/v,f/v),(a/u,b/u),
            (low,high),(tau*e,tau*f),(low/tau,high/tau))]
    return rows


def show(bounds, digits=7):
    a,b = map(F,bounds)
    return number(a,digits) if a==b else "–".join(endpoints((a,b),digits))


def fixed(bounds, places=5, scale=1):
    """Decimal ratios with outward rounding on intervals."""
    from decimal import localcontext, ROUND_CEILING, ROUND_FLOOR
    a,b = map(F,bounds)
    if a == b:
        return f"{decimal(scale*a):.{places}f}"
    with localcontext() as ctx:
        ctx.rounding = ROUND_FLOOR
        lo = f"{decimal(scale*a):.{places}f}"
        ctx.rounding = ROUND_CEILING
        hi = f"{decimal(scale*b):.{places}f}"
    return lo+"–"+hi


def headlines(published):
    rows = []
    for name,data in published.items():
        z = at_two(data)
        cells = [name, number(F(data["tau"]),5), show(z[0],7),
                 fixed(z[4]), fixed(z[5],7), fixed(z[6],6), show(z[9],5),
                 show(data["routing"]["C"]["log2_ratio"],6)]
        rows.append("| "+" | ".join(cells)+" |")
    return rows


def methods(published):
    """Inventory of exact prefixes. Identify each use of a long count."""
    for name, data in published.items():
        c = data["through"]
        h = data.get("through_H", c)
        if name == "intro":
            method = "Direct leaves and interpolation"
            saved = "Fourth visit"
        elif name == "192-24":
            method = "Positional bounds and exact overlap"
            saved = "None"
        elif name == "128-24":
            method = "Orbits and complementary boxes"
            saved = "Third visit"
        elif name == "256-24":
            method = "Orbits and exact overlap"
            saved = "Second visit for $C$"
        else:
            method = "Orbits and interpolation"
            saved = "Third visit" if name in SAVED else "None"
        yield (f"| {name} | {c} | {h} | {show(data['C_bounds'][3],8)} | "
               f"{data['positive_C']} | {data['positive_H']} | "
               f"{method} | {saved} |")


def comparison_tables(data):
    # Each column is a rational interval. Exact entries are point intervals.
    values = [[(v,v) for v in row] for row in data["comparison"]]
    if "bounded_pair" in data:
        values.append(data["bounded_pair"])
    for r,fields in data["further_comparisons"].items():
        assert int(r) == len(values)+1
        values.append(fields)
    assert len(values) == 6
    lines = ["**CHECKED** These rows use accepted histories for $C$ and $H$.", ""]
    for columns,heading in (
        ((0,1,2,3,8), r"| Visits | $C$ | $H$ | Raw | $U$ | $\tau_{\rm glob}H$ |"),
        ((4,5,6,7,9), r"| Visits | $C/C_{\rm raw}$ | $H/C_{\rm raw}$ | $C/U$ | $C/H$ | $C/(\tau_{\rm glob}H)$ |"),
    ):
        lines += [heading, "|---:|"+"---:|"*5]
        for r,row in enumerate(values,1):
            cells = [str(r)]
            for j in columns:
                ends = tuple(map(F,row[j]))
                if j in (4,5,6,7) and F(1,10000) <= ends[0] <= ends[1] < 10:
                    cells.append(fixed(ends,8 if r<=3 else 6))
                else:
                    cells.append(show(ends,8 if r<=3 else 6))
            lines.append("| "+" | ".join(cells)+" |")
        lines.append("")
    lines.extend([f'The exact pass rate rounds to {number(F(data["tau"]),10)}. '
                  'The next table gives the second differences.',"",
                  "| Visits | $C$ | $\\Delta^2 C$ | $H$ | $\\Delta^2 H$ |","|---:|---:|---:|---:|---:|"])
    for r in range(7):
        cells=[str(r)]
        for key in ("C_bounds","H_bounds"):
            entries=[tuple(map(F,v)) for v in data[key]]
            cells.append(show(entries[r]))
            if r<5:
                x,y,z=entries[r:r+3]
                a,b = map(F,data["second_"+key][r])
                assert z[0]-2*y[1]+x[0] <= a <= b <= z[1]-2*y[0]+x[1]
                cells.append(show((a,b)))
            else:
                cells.append("")
        lines.append("| "+" | ".join(cells)+" |")
    lines.extend(["","**CHECKED** [Reference routing](DETAILS.md#14-tighter-bounds-for-an-incomplete-curve) "
                  "uses the paper’s ceiling for uncounted cases.", "",
                  "| Curve | Independent mean | Change | Log ratio in bits | Relative width at most |","|---|---:|---:|---:|---:|"])
    from decimal import ROUND_CEILING
    for label,values in data["routing"].items():
        lo,hi = map(F,endpoints(tuple(map(F,values["log2_ratio"])),10))
        width = number((hi-lo)/lo,5,ROUND_CEILING)
        lines.append("| "+label+" | "+" | ".join(show(v,10) for v in values.values())+" | "+width+" |")
    return lines+[""]


def claims(facts):
    """The statements in README.md which depend on arithmetic results."""
    published = facts["published"]
    two = {name:at_two(z) for name,z in published.items()}

    def pct(name,j):
        a,b = two[name][j]
        assert a == b
        return f"{decimal(100*a):.1f}%"

    def copies(name):
        p = PUBLISHED[name][0]
        total = F(published[name]["tau"])*p.omega
        assert total.denominator == 1
        exact, upper = two[name][0]
        assert exact == upper
        part = (2-1/total)/(p.omega*exact)
        assert 0 < part <= 1
        return f"{decimal(100*part):.1f}%"

    def factor(name,j,places):
        a,b = two[name][j]
        assert a == b
        return f"{decimal(a):,.{places}f}"

    assert all(v[4][1] < 1 and v[9][0] > 1 for v in two.values())
    assert all(F(99,100) < v[5][0] and v[5][1] < F(101,100) for v in two.values())
    assert {k for k,v in two.items() if v[5][0] < 1} == {"192-24","256-24"}
    assert all(v[5][0] != 1 for v in two.values())
    # Compare both effects to the same unselected denominator.
    assert all(abs(v[5][0]-1) < 1-v[4][1] for v in two.values())
    assert all(v[9][0] >= two["128f"][9][0] for v in two.values())
    assert two["128-24"][4][0] > F(1,2)
    assert F(published["128s"]["tau"]) > F(published["intro"]["tau"]) > F(published["192s"]["tau"])
    assert two["128s"][4][0] > two["intro"][4][0] < two["192s"][4][0]
    assert min(v[9][0] for k,v in two.items() if k.endswith("-24")) > 10**6
    assert max(v[9][1] for k,v in two.items() if k.endswith("f")) < 200
    assert all(F(z["routing"]["C"]["change"][0]) > 0 for z in published.values())
    inside = published["intro"]
    exact_names = [k for k,v in published.items() if v["through"] >= 2]
    third = [k for k,v in published.items() if v["through"] >= 3]
    assert all(two[k][9][0] > F(published[k]["comparison"][2][-1]) > 1 for k in third)
    assert all(two[k][6][1] < 1 for k in published)
    limited = ("128-24","256-24","192-24")
    t1,t2,t3 = (F(published[key]["tau"]) for key in limited)
    assert t1 > t2 > t3
    assert two["128-24"][9][0] > two["256-24"][9][0] < two["192-24"][9][0]
    comparison_at_three = []
    for key,d in published.items():
        if key in third:
            comparison_at_three.append((F(d["comparison"][2][4]), F(d["comparison"][2][9])))
        else:
            bounds = d["further_comparisons"]["3"]
            comparison_at_three.append((F(bounds[4][1]), F(bounds[9][0])))
    all_three = all(ratio < 1 < factor_low for ratio,factor_low in comparison_at_three)
    third_sentence = (" At three visits every joint probability is still below unrestricted coverage "
                      "and above the product, even allowing for the two intervals." if all_three else "")
    old = "–".join(endpoints(facts["original_bounds"][4:6],5))
    single = decimal(1/F(inside["tau"]))
    left = [decimal(facts["control_ratios"][k][0]) for k in ("left18","left16")]
    assert F(published["128-24"]["tau"]) < F(1, 40_000_000)
    assert all_three
    assert all(F(d["routing"]["H"]["change"][0]) > 0 for d in published.values())
    reverse_bound = decimal(1/two["intro"][6][0])
    covered_pass = decimal(100*two["intro"][7][0])
    return [
        f"**CHECKED** Both tests are counted exactly through two visits in {len(exact_names)} rows and through three in {len(third)} rows ({', '.join(third)}). The introductory row also has an exact fourth value. At 192-24 we have an interval for $C(2)$ and an exact $H(2)$. The [inventory](DETAILS.md#18-counts-and-reproduction) identifies which values use saved counts.",
        f"At 256f joint coverage retains {pct('256f',4)} of unrestricted coverage. At 128-24 it retains {pct('128-24',4)}, even though the pass rate is only {number(F(published['128-24']['tau']),5)}.",
        f"In decreasing order of pass rate, 128s, intro and 192s retain {pct('128s',4)}, {pct('intro',4)} and {pct('192s',4)}. Several parameters change between rows, so this comparison cannot isolate the effect of changing a budget.",
        f"**CHECKED** Selecting histories alone changes two-visit coverage by less than one percent in each row. At the introductory parameters $H$ is {pct('intro',5)} of unrestricted coverage. Only two rows show a decrease. The ratio is {factor('192-24',5,8)} at 192-24 and {factor('256-24',5,8)} at 256-24. A [separate count](DETAILS.md#151-an-independent-check-on-the-history-effect) using just the first two overlap corrections confirms the sign at 192-24.",
        f"In the [small controls](DETAILS.md#5-selection-in-small-experiments) the same tree gives ratios of {left[0]:.6f} and {left[1]:.6f} as the budget tightens. This comparison holds the tree and raw distribution fixed.",
        f"At the introductory tuple $(K,B,t,k,m_{{\\max}})={tuple(PUBLISHED['intro'][0])}$ the joint probability is {show(two['intro'][0])}, or {pct('intro',4)} of unrestricted coverage. It is {factor('intro',6,6)} of the paper’s bound, so the bound is about {reverse_bound:.1f} times the joint value. A raw target passes about once in {single:,.0f} draws. Among covered targets about {covered_pass:.0f}% pass. This makes the joint probability about {factor('intro',9,0)} times the product of the marginals. With one visit the factor is the reciprocal pass rate, {single:.2f}.",
        f"At two visits the smallest factor is {factor('128f',9,2)} at 128f. The factors are below 200 on the fast-signing rows and above one million on the limited-use rows. In decreasing order of pass rate, 128-24, 256-24 and 192-24 give {factor('128-24',9,0)}, {factor('256-24',9,0)} and at least {int(two['192-24'][9][0]):,} times the product.",
        f"Wherever the three-visit value is exact, the factor falls from the second visit to the third and remains above one.{third_sentence}",
        f"An exact copy of either earlier encoding already passes. [Counting those copies](DETAILS.md#112-an-initial-convex-range) explains {copies('128-24')} of joint two-visit coverage at 128-24 and {copies('intro')} at intro. These shares use joint coverage as the denominator.",
        f"**CHECKED** Grouping raises joint coverage in all {len(published)} rows. The introductory log ratio lies in {show(inside['routing']['C']['log2_ratio'],8)} bits. The [tables](tables.md) also bound the independent mean and the change separately.",
        f"**NUMERICAL** The earlier introductory range of {old} bits uses the same first four joint counts with a coarser treatment of the missing terms. The [baseline comparison](DETAILS.md#16-the-original-introductory-comparison) retains that calculation.",
        f"**CHECKED** At the introductory parameters the five-visit and six-visit joint probabilities lie in {show(inside['C_bounds'][5],7)} and {show(inside['C_bounds'][6],7)}, respectively. These bounds include histories that miss every target bucket.",
    ]
