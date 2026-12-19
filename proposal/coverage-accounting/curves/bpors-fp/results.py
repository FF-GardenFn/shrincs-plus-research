"""Represent coverage curves and write compact numerical and exact tables."""
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F

import baseline
from baseline import decimal
from octopus import rate

RAW, BOUND, EXACT = "raw histories", "paper bound", "exact"


def number(x, digits=15, direction=None):
    if not x:
        return "0"
    with localcontext() as ctx:
        ctx.prec = digits + 20
        if direction:
            ctx.rounding = direction
        return f"{decimal(x):.{digits-1}e}"


def rounded(x):
    if isinstance(x, F) and x.denominator < 10**9:
        return str(x) if x.denominator != 1 else f"{x.numerator}/1"
    return number(x)


def endpoints(pair, digits=15):
    a, b = pair
    return [number(a, digits, ROUND_FLOOR), number(b, digits, ROUND_CEILING)]


def delta(row):
    return [z - 2*y + x for x, y, z in zip(row, row[1:], row[2:])]


def full(name, p, source, label, row, last):
    """The exact entries precede any conversion to decimal for routing."""
    assert len(row) == baseline.LENGTH and row[0] == 0 and row[1] == F(1, p.omega)
    assert all(x <= y for x, y in zip(row, row[1:])) and row[-1] <= 1
    differences = delta(row)
    assert all((v > 0 if r <= last else v < 0) for r, v in enumerate(differences))
    route = baseline.compare(baseline.point, row)
    return {
        "scheme": "BPORS+FP", "parameters": p._asdict(), "source": source,
        "curve": label, "C": list(map(rounded, row[:7])),
        "second": list(map(rounded, differences[:5])), "routing": "draft",
        "sigma_i": number(route[0]), "change": number(route[1]),
        "log2_ratio": number(route[2]), "remainder_bound": number(baseline.TAIL),
        "status": "NUMERICAL", "name": name, "coverage_status": "CHECKED",
        "acceptance": rounded(rate(p)), "last_positive": last,
        "shares": list(map(number, route[3:]))
    }


def partial_row(name, p, source, enclosure):
    """Explicit partial sums with enclosures. No extrapolation of missing terms."""
    c, d = enclosure
    low = [a for a, b in c]
    second = delta(low)
    assert all(a == b for a, b in c[:5]) and all(a < b for a, b in c[5:])
    assert all(a > 0 for a, b in d[:5])
    # For the displayed indices, dropping the unknown active counts gives the lower end.
    assert all(a == x for (a, b), x in zip(d[:5], second))
    route = baseline.compare(baseline.point, low)
    limits = baseline.compare(baseline.ranges, enclosure)
    bounds = [endpoints(limits[i:i+2]) for i in range(0, 14, 2)]
    err_i = max(abs(v - route[0]) for v in limits[:2])
    err_d = max(abs(v - route[1]) for v in limits[2:4])
    assert err_i > route[0]*D("1e-6") and err_d > route[1]*D("1e-6")
    return {
        "scheme": "BPORS+FP", "parameters": p._asdict(), "source": source,
        "curve": EXACT, "partial": True,
        "scope": "Sums through four histories with a matching bucket. C through r=4 and second through r=2 are complete. See intervals for the remaining uncertainty.",
        "C": list(map(rounded, low[:7])), "second": list(map(rounded, second[:5])),
        "routing": "draft", "sigma_i": number(route[0]), "change": number(route[1]),
        "log2_ratio": number(route[2]), "remainder_bound": number(err_i, 13, ROUND_CEILING),
        "change_remainder_bound": number(err_d, 13, ROUND_CEILING),
        "status": "NUMERICAL", "name": name, "acceptance": rounded(rate(p)),
        "shares": list(map(number, route[3:])),
        "intervals": {
            "C": [endpoints(x) for x in c[:7]], "second": [endpoints(x) for x in d[:5]],
            "sigma_i": bounds[0], "change": bounds[1], "log2_ratio": bounds[2], "shares": bounds[3:]
        },
    }, limits


def caption(obj):
    return "accepted (partial)" if obj.get("partial") else obj["curve"]


def record_lines(obj):
    head = obj["name"] + " " + ("exact (partial)" if obj.get("partial") else caption(obj))
    yield f"CHECKED {head} C " + " ".join(obj["C"])
    # Full difference arrays and the individual routing shares are in summary.json.
    yield (f"NUMERICAL {head} draft sigma_i {obj['sigma_i']} change {obj['change']} "
           f"log2_ratio {obj['log2_ratio']} remainder {obj['remainder_bound']}")


def tables(objects):
    from published import comparison_tables
    lines = [
        "# BPORS+FP coverage tables", "",
        "The [short comparison](README.md) defines the experiment. The published rows come first, followed by the "
        "small controls. The [count inventory](DETAILS.md#18-counts-and-reproduction) identifies the exact prefixes and saved runs.", "",
        "**DESIGN** Headings give the row and $(K,B,t,k,m_{\\max})$ in the order of "
        "[the experiment](DETAILS.md#1-the-fixed-key-experiment). See the "
        "[selection controls](DETAILS.md#5-selection-in-small-experiments), "
        "[published parameters](DETAILS.md#9-published-parameters-and-signs) and [data](summary.json).", "",
        "**CHECKED** For each published set the first two tables compare joint coverage $C$, coverage without the target test $H$, "
        "unrestricted coverage $C_{\\rm raw}$, the paper’s bound $U$ and the product of the two marginals. "
        "Single values round to nearest from fractions. Each range has endpoints rounded outward. The next two tables give "
        "early second differences and certified routing bounds. A difference at index $r$ uses visits $r$ through $r+2$. "
        "Relative width is the width of the displayed bit interval divided by its lower endpoint.", "",
        "For the comparison curves and the small controls, “Last positive” is inclusive. All later differences are negative "
        "for each complete curve. The ceiling bounds coverage pointwise. Its change need not bound the change of coverage.", "",
        "**NUMERICAL** The last table for each set uses the [draft routing](DETAILS.md#7-routing-from-the-known-terms) "
        "at 220 and 280 decimal digits. The independent mean is $\\sigma_i$, the grouped mean is $\\sigma_g$, "
        "and the change is $\\sigma_g-\\sigma_i$. Each share is the indicated weighted second difference divided "
        "by the change. The truncation bound for either sum on a complete row is $2\\times10^{-155}$. "
        "A paper bound row reports only the change of that bound.", ""]
    names = list(dict.fromkeys(o["name"] for o in objects))
    published = [o["name"] for o in objects if o["curve"] == "accepted comparisons"]
    def jump(rec):
        suffix = "-".join(map(str,rec["parameters"].values()))
        name = rec["name"]
        return f"[{name}](#{name}-{suffix})"
    lines[4:4] = [" · ".join(jump(o) for o in objects if o["curve"] == "accepted comparisons"), ""]
    for name in published + [s for s in names if s not in published]:
        rows = [o for o in objects if o["name"] == name and o["curve"] != "accepted comparisons"]
        extended = next((o for o in objects if o["name"] == name and o["curve"] == "accepted comparisons"),None)
        p = rows[0]["parameters"]
        lines += [f"## {name} {tuple(p.values())}", ""]
        if extended:
            lines += comparison_tables(extended)
            lines += ["**CHECKED** The next table gives the comparison curves and their second differences.", ""]
        if any(o.get("partial") for o in rows):
            lines += ["**DESIGN** The partial row retains the earlier baseline. Only the values through visit four and the differences "
                      "through index two are complete. Later entries and routed sums count at most four active "
                      "histories. See [the baseline](DETAILS.md#8-routing-with-active-histories) and the tighter intervals above.", ""]
        elif rows[0]["curve"] == EXACT:
            lines += ["**CHECKED** This control compares joint coverage with unrestricted coverage and the paper’s bound.", ""]
        lines += [
                  "| Curve | Quantity | 0 | 1 | 2 | 3 | 4 | 5 | 6 | Last positive |",
                  "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
        for o in rows:
            def short(x):
                return number(F(x), 7)
            symbol = {EXACT: "C", RAW: r"C_{\rm raw}", BOUND: "U"}[o["curve"]]
            lines.append(f"| {caption(o)} | ${symbol}$ | " + " | ".join(map(short, o["C"])) + " | |")
            lines.append(f"| {caption(o)} | $\\Delta^2 {symbol}$ | " + " | ".join(map(short, o["second"]))
                         + " | | | " + str(o.get("last_positive", "open")) + " |")
        lines += ["", "**NUMERICAL** These averages use the reference routing.", "", "| Curve | $\\sigma_i$ | Change | $\\log_2(\\sigma_g/\\sigma_i)$ | Share 0 | Share 1 | Share 2 | Share 3 |",
                  "|---|---:|---:|---:|---:|---:|---:|---:|"]
        for o in rows:
            vals = [o["sigma_i"], o["change"], o["log2_ratio"], *o["shares"]]
            lines.append(f"| {caption(o)} | " + " | ".join(number(D(x), 7) for x in vals) + " |")
        lines.append("")
    return "\n".join(lines)
