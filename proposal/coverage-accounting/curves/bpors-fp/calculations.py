"""Run the finite experiments and build all rows from the computed values."""
from decimal import Decimal as D, ROUND_CEILING
from fractions import Fraction as F
from math import comb

import baseline
import counts
import published as published_rows
from curves import independent_curves
from direct_two import direct_two
from enumerate_small import first_check, small_checks
from contraction import four_coordinates, grid_weights
from octopus import rate, sizes
from parameters import CONTROLS, PUBLISHED
from partial import envelope
from results import BOUND, EXACT, RAW, caption, delta, endpoints, full, number, partial_row, record_lines
from selection import evaluate, local_terms, spectrum
from shape import exact_shape, last_positive, negative_from, positive_through


def row(*cells):
    return "| " + " | ".join(map(str, cells)) + " |"


def params(p):
    return "(" + ", ".join(map(str, p)) + ")"


def short(x):
    return number(x, 6)


def factor(x):
    return f"{baseline.decimal(x):.6f}"


def selection_line(name, p, exact, ambient, raw, upper):
    cells = [name, params(p), short(rate(p))]
    for r in (2, 3):
        cells.extend((short(exact[r]), factor(exact[r]/raw[r]), factor(ambient[r]/raw[r]), factor(exact[r]/upper[r])))
    return row(*cells)


def logarithm_range(pair):
    return "–".join(endpoints(pair, 5))


def share_range(limits):
    # One common numerator uses just the three known second differences.
    bounds = endpoints((limits[16]/limits[3], limits[16]/limits[2]), 5)
    return "–".join(format(D(x), "f") for x in bounds)


def leading_rows(p, joint, dropped, raw, upper, signs, limits):
    """Combine the four experiments and their ratios in the short page's table."""
    names = (r"Exact $C$", r"Target test dropped $H$", r"Raw $C_{\rm raw}$", r"Paper bound $U$")
    for index, (name, curve, last) in enumerate(zip(names, (joint, dropped, raw, upper), signs)):
        if index < 2:
            bound = limits[index]
            log, share = logarithm_range(bound[4:6]), share_range(bound)
        else:
            result = baseline.compare(baseline.point, curve)
            log, share = number(result[2], 6), f"{sum(result[3:6]):.6f}"
        yield row(name, *(number(x, 7) for x in curve[1:5]), number(delta(curve)[0], 7), last, log, share)

    for name, numerators, denominators in (
            (r"$C/C_{\rm raw}$", joint, raw), (r"$H/C_{\rm raw}$", dropped, raw),
            (r"$C/U$", joint, upper), (r"$C/H$", joint, dropped)):
        yield row(name, *(factor(x/y) for x, y in zip(numerators[1:5], denominators[1:5])), "", "", "", "")
    marginals = [rate(p)*y for y in dropped[1:5]]
    yield row(r"$\tau_{\rm glob}H$", *(number(x, 7) for x in marginals), "", "", "", "")
    yield row(r"$C/(\tau_{\rm glob}H)$", *(f"{baseline.decimal(x/y):.2f}" for x, y in zip(joint[1:], marginals)),
              "", "", "", "")


def cell(pair):
    a, b = pair
    return number(a, 9) if a == b else " to ".join(endpoints(pair, 7))


def prefix_bounds(p, known, longer):
    c, d = envelope(p, known, longer)
    positive = next(i for i, (lo, hi) in enumerate(d) if lo <= 0) - 1
    return (c[:baseline.LENGTH], d[:baseline.LENGTH - 2]), positive


def introduction(p, source, raw, upper, ri, bi, groups, lines, facts):
    tau = rate(p)
    exact, h = [F(0), F(1, p.omega)], [F(0), F(1, p.omega)]
    from contraction import projective_count as rational_grid
    for r in (2, 3):
        if r == 2:
            x, y = four_coordinates(p, r)
        else:
            _, _, x, y = rational_grid(p,r)
        exact.append(x)
        h.append(y)
        lines += [f"CHECKED intro r={r} exact {x}",
                  f"CHECKED intro r={r} ignoring target acceptance {y}"]
    saved = counts.saved_block("intro")
    assert saved.endswith("\n") and "\r" not in saved
    x, y = counts.read_saved(saved, raw[4], upper[4])
    exact.append(x)
    h.append(y)
    lines.extend("CHECKED saved " + line for line in saved.splitlines())
    assert direct_two(p) == (tau, exact[2], h[2], raw[2])
    lines.append("CHECKED intro positive leaf counts agree on tau, C(2), H(2) and raw coverage at two visits")
    assert exact[1] == raw[1] == h[1] == upper[1]
    assert all(exact[r] < raw[r] < h[r] <= upper[r] for r in range(2, 5))
    assert all(a < b for v in (exact, h) for a, b in zip(v, v[1:]))
    assert all(tau*y < x for x, y in zip(exact[1:], h[1:]))
    groups["selection"].append(selection_line("intro", p, exact, h, raw, upper))
    groups["intro"] = []
    for r in range(1, 5):
        groups["intro"].append(row(r, *(number(v, 15) for v in
            (exact[r], h[r], raw[r], upper[r], tau*h[r], exact[r]/(tau*h[r])))))
        lines.append(f"CHECKED intro r={r} raw {raw[r]} paper bound {upper[r]} product of marginals {tau*h[r]}")
    longer = independent_curves(*p[:4], 80)[1]
    interval, positive = prefix_bounds(p, exact, longer)
    other, h_positive = prefix_bounds(p, h, longer)
    rec, limits = partial_row("intro", p, source, interval)
    h_limits = baseline.compare(baseline.ranges, other)
    groups["headline"] = list(leading_rows(p, exact, h, raw, upper, (positive, h_positive, ri, bi),
                                           (limits, h_limits)))
    c, d = interval
    hc, hd = other
    for r in range(7):
        groups["partial"].append(row(r, cell(c[r]), cell(d[r]) if r < 5 else "",
                                     cell(hc[r]), cell(hd[r]) if r < 5 else ""))

    # First use just the exact terms, with U as a ceiling on all missing values.
    ceiling = baseline.compare(baseline.ceiling, (exact, upper))
    sigma, ei, hi, change, ed, dl, du, loglo, logmid, loghi = ceiling
    for a, b in ((sigma, limits[14]), (change, limits[16])):
        assert abs(a-b) < abs(a)*D("1e-200")
    assert sigma <= limits[0] <= limits[1] <= hi
    assert dl <= limits[2] <= limits[3] <= du
    assert loglo <= limits[4] <= limits[5] <= loghi
    groups["ceiling"] = [
        row("Independent coverage", number(sigma), number(ei, 15, ROUND_CEILING), *endpoints((sigma, hi))),
        row("Change", number(change), number(ed, 15, ROUND_CEILING), *endpoints((dl, du))),
        row("Log ratio", number(logmid), "via endpoints", *endpoints((loglo, loghi)))]
    groups["retained"] = [
        row("Independent coverage", number(sigma), number(limits[15], 15, ROUND_CEILING)),
        row("Change", number(change), number(limits[17], 15, ROUND_CEILING))]
    groups["diagnostic"] = []
    for index, title in enumerate(("Independent coverage", "Change", "Log ratio", "Share 0", "Share 1",
                                   "Share 2", "Share 3")):
        j = 2*index
        partial = (rec["sigma_i"], rec["change"], rec["log2_ratio"], *rec["shares"])[index]
        groups["uncertainty"].append(row(title, partial, *endpoints(limits[j:j+2])))
        groups["diagnostic"].append(row(title, *endpoints(h_limits[j:j+2])))
    lines.append(f"NUMERICAL intro exact partial sigma_i error at most {rec['remainder_bound']} "
                 f"change error at most {rec['change_remainder_bound']}")
    lines.append(f"NUMERICAL intro through r=4 sigma_i {number(sigma)} omitted up to "
                 f"{number(limits[15], 15, ROUND_CEILING)} through r=2 change {number(change)} omitted up to {number(limits[17], 15, ROUND_CEILING)}")
    lines.append(f"NUMERICAL intro U ceiling sigma_i {number(sigma)} omitted up to {number(ei,15,ROUND_CEILING)} "
                 f"change {number(change)} absolute remainder at most {number(ed,15,ROUND_CEILING)}")
    lines.append(f"NUMERICAL intro U ceiling log2_ratio {' to '.join(endpoints((loglo,loghi)))}")
    count = len(local_terms(p.t, p.k, p.D))
    poly = sizes(p.t, p.k)[p.k]
    low = next(i for i, x in enumerate(poly) if x)
    width = len(poly) - low
    degree = p.K*(width - 1)
    assert len(grid_weights(degree, p.budget - p.K*low)) == degree+1
    lines += [f"CHECKED intro child costs {low} through {len(poly)-1}, degree {degree}, profiles {count}",
              f"CHECKED intro at five histories dense cells {width**6} grid multisets {comb(degree+5,5)}"]
    facts.update(p=p, exact=exact, h=h, raw=raw, tau=tau, ceiling=ceiling, original_bounds=limits,
                 positive=positive, h_positive=h_positive)
    return rec, positive


def experiment():
    # Reproduce the note before invoking any of the larger cases.
    space, good, n, both, covered, product, bound = first_check()
    lines = [f"CHECKED note raw {space} accepted {good} ordered experiments {n}",
             f"CHECKED note accepted and covered {both}/{n}, accepted histories with target test dropped {covered}/{n}",
             f"CHECKED note product of marginals {product} paper bound {bound}"]
    toy = small_checks()
    published_rows.checks_for_sizes()
    baseline.check_laws()
    lines.append("CHECKED exhaustive unions and bucket capacities agree through six visits")
    groups = {"toy": [row(i, *(values[i] for values in toy)) for i in range(7)],
              "publication": [], "selection": [], "routing": [], "partial": [], "uncertainty": []}
    records = []
    facts = {"toy": toy, "small": (space, good, n, both, covered, product, bound)}
    selection_ratios = {}
    for name, p in CONTROLS.items():
        source = ("Second-difference note, §4, finite BPORS+FP example" if name == "note" else
                  "Design in this folder, Selection table, " + name)
        raw, upper = independent_curves(*p[:4], baseline.LENGTH)
        joint, ambient = spectrum(p)
        exact = [evaluate(p, joint, r) for r in range(baseline.LENGTH)]
        h = [evaluate(p, ambient, r) for r in range(4)]
        assert all(x <= y for x, y in zip(exact, upper))
        assert all(x <= y <= u for x, y, u in zip(exact, h, upper))
        if name == "note":
            assert [v[:7] for v in (exact, raw, upper)] == [toy[i] for i in (0, 2, 3)]
            assert h == toy[1][:4]
        if name == "loose":
            assert rate(p) == 1 and exact == raw
        else:
            assert all(exact[r] < raw[r] for r in (2, 3))
            assert all((h[r] < raw[r] if name == "left16" else h[r] > raw[r]) for r in (2, 3))
        groups["selection"].append(selection_line(name, p, exact, h, raw, upper))
        selection_ratios[name] = [h[r]/raw[r] for r in (2, 3)]
        cut, tail = exact_shape(p, joint)
        lines.append(f"CHECKED {name} tau {rate(p)} exact last positive {cut} dominant from {tail}")
        for r in (2, 3):
            lines.append(f"CHECKED {name} r={r} exact {exact[r]} ignoring target acceptance {h[r]} "
                         f"raw histories {raw[r]} paper bound {upper[r]}")
        for label, v, last in ((EXACT, exact, cut), (RAW, raw, last_positive(p, False)),
                               (BOUND, upper, last_positive(p, True))):
            records.append(full(name, p, source, label, v, last))

    facts["control_ratios"] = selection_ratios
    for r in range(2):
        excess = [selection_ratios[name][r] for name in ("tight", "pair8", "pair16", "pair32")]
        assert all(x > y > 1 for x, y in zip(excess, excess[1:]))
    for name, (p, source, printed) in PUBLISHED.items():
        tau = rate(p)
        if printed:
            # Fraction comparison to half a unit in the last printed place.
            assert abs(tau - F(printed)) < F(10)**D(printed).as_tuple().exponent / 2
        raw, upper = independent_curves(*p[:4], baseline.LENGTH)
        ri, bi = last_positive(p, False), last_positive(p, True)
        positive, negative = positive_through(p), negative_from(p)
        lines.append(f"CHECKED {name} tau {tau} C(1) {F(1,p.omega)} raw last positive {ri} "
                     f"paper bound last positive {bi}")
        if name == "intro":
            rec, positive = introduction(p, source, raw, upper, ri, bi, groups, lines, facts)
            rec["positive_through"] = positive
            rec["negative_from"] = negative
            records.append(rec)
        assert 0 <= positive < negative
        groups["publication"].append(row(name, params(p), printed or "none", number(tau, 10),
                                         ri, bi, positive, negative))
        lines.append(f"CHECKED {name} exact positive through {positive} negative from {negative}")
        records += [full(name, p, source, RAW, raw, ri), full(name, p, source, BOUND, upper, bi)]

    for rec in records:
        if rec["name"] in ("intro", "note") and not rec.get("partial"):
            groups["routing"].append(row(rec["name"], caption(rec), *(
                short(D(value)) for value in (rec["sigma_i"], rec["change"], rec["log2_ratio"], *rec["shares"]))))
        lines.extend(record_lines(rec))
    from orbits import orbit_source
    for name in ("128-24","192-24","256-24"):
        p = PUBLISHED[name][0]
        _,_,count = orbit_source(p.t,p.k)
        lines.append(f"CHECKED {name} orbit counts by number of marks " +
                     " ".join(str(count(p.t,m)) for m in range(p.k+1)))
    published = {}
    for name, (p, source, _) in PUBLISHED.items():
        if name == "192-24":
            data = published_rows.partial_wide(name,p,lines)
        else:
            data = published_rows.extend(name,p,facts,lines)
        data["further_comparisons"] = published_rows.further_ratios(p,data)
        # Keep exact joint counts visible to the repository's workload reader.
        # Tensor probes and target-dropped values use their own record lines.
        for r in range(2, data["through"] + 1):
            lo, hi = data["C_bounds"][r]
            assert lo == hi
            expected = f"{name} r={r} exact {lo}"
            assert any(line == prefix + expected for prefix in
                       ("CHECKED ", "CHECKED saved ") for line in lines), expected
        published[name] = data
        records.append(dict(scheme="BPORS+FP",name=name,source=source,parameters=p._asdict(),
                            curve="accepted comparisons",**data))
        for key in ("C_bounds","H_bounds"):
            values = " ".join(published_rows.show(v,10) for v in data[key])
            lines.append(f"CHECKED {name} {key} at visits 0 through 6 {values}")
    facts["published"] = published
    groups["overview"] = published_rows.headlines(published)
    groups["methods"] = list(published_rows.methods(published))
    for title, key in (("two-visit comparisons and reference routing","overview"),
                       ("exact prefixes and methods","methods")):
        lines.append("CHECKED " + title)
        lines.extend(groups[key])
    lines.append(f"NUMERICAL routing decimal digits {baseline.PRECISIONS[0]} and {baseline.PRECISIONS[1]}, "
                 f"absolute truncation bound {baseline.TAIL} for each complete sum")
    lines.append("OK")
    return lines, records, groups, facts
