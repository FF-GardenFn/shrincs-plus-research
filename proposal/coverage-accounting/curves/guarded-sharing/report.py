"""Format the record, summary and the rows compared with the page."""
from decimal import localcontext
from fractions import Fraction as F

import draft
from curves import KINDS
from draft import decimal, routing
from parameters import COMPONENT, PLAIN, source
from shape import onset


def sci(x, places=14):
    with localcontext() as ctx:
        ctx.prec = 60
        return f"{decimal(x):.{places}e}" if x else "0"


def number(x):
    if isinstance(x, F) and x.denominator < 10 ** 10:
        return str(x)
    return sci(x)


def row(*fields):
    return "| " + " | ".join(map(str, fields)) + " |"


def entry(s, kind, c, numbers):
    sigma, change, log_ratio = numbers[:3]
    parameters = dict(name=s.name, K=s.K, B=s.B, O=s.O, L=s.L, t=s.t, layers=s.layers,
                      c=list(s.caps), E=s.E, Delta=s.threshold)
    if kind == "paper bound" and s != PLAIN:
        parameters["local_cutoff"] = s.cutoff
    return dict(scheme="guarded-sharing", parameters=parameters, source=source(s), curve=kind,
                C=list(map(number, c[:7])), second=[number(routing.second(c, r)) for r in range(5)],
                routing="draft", sigma_i=sci(sigma), change=sci(change), log2_ratio=sci(log_ratio),
                remainder_bound=sci(draft.REMAINDER), status="NUMERICAL")


def parameters_row(s):
    caps = "(" + ",".join(map(str, s.caps)) + ")"
    return row(s.name, s.K, s.B, s.O, s.L, s.layers, caps, s.E, s.threshold,
               s.N, s.width, sci(s.tau, 6) if s != PLAIN else 1)


def small_rows(small):
    rows = {"binary": [], "selection": [], "graph": []}
    for s, limit, c in small:
        if s.name == "rank":
            rows["selection"].append(row(s.tau / F(s.U, 1 << s.width), s.tau,
                                         *(c[k][r] for r in (2, 3) for k in KINDS)))
        elif s.name == "binary":
            rows["binary"].extend(row(r, *(c[k][r] for k in KINDS)) for r in range(limit + 1))
        else:
            rows["graph"].append(row(s.name, s.K, s.B, s.O, s.layers, str(s.caps), s.E,
                                     s.U, limit, c["exact"][limit]))
    return rows


def curve_rows(s, cs, metrics):
    """Values compared on the page. Coalesce only after checking equality
    at the displayed precision, including the bound curve's change.
    """
    rows = {"headline": [], "parameters": [parameters_row(s)], "coverage": [], "second": [],
            "draft": [], "shares": [], "sign": []}
    assert cs["exact"][:7] == cs["paper bound"][:7]
    if s == PLAIN:
        assert cs["exact"] == cs["raw histories"] == cs["paper bound"]
        rows["sign"].append(row(s.name, "0–3", 4, 4, "same"))
    else:
        rows["sign"].append(row(s.name, f"0–{draft.TERMS - 3}", onset(s, False),
                                onset(s, True), s.cutoff + 1))

        name, page = ("Ours", 3) if s == COMPONENT else (s.name, 24)
        exact = cs["exact"]
        # Round only after differencing and after summing the four shares.
        metrics_exact = metrics["exact"]
        rows["headline"].append(row(name, page, sci(exact[1], 7), sci(exact[2], 7),
                                    sci(routing.second(exact, 0), 7), f"0–{draft.TERMS - 3}",
                                    sci(metrics_exact[2], 8), f"{sum(metrics_exact[3:]):.6%}"))

    def display(values):
        return [str(v) if s == PLAIN else sci(v, 5) for v in values]

    def routed(m):
        return [sci(x, 8) for x in m[:3]]

    def shares(m):
        return [sci(x, 6) for x in m[3:]]

    assert routed(metrics["exact"]) == routed(metrics["paper bound"])
    assert all(shares(m) == shares(metrics["exact"]) for m in metrics.values())
    rows["shares"].append(row(s.name, "exact, raw, paper bound", *shares(metrics["exact"])))
    for kind in (("exact",) if s == PLAIN else KINDS[:2]):
        c = cs[kind]
        short = "all" if s == PLAIN else ("exact, bound" if kind == "exact" else "raw")
        label = {"all": "exact, raw, paper bound", "exact, bound": "exact, paper bound",
                 "raw": "raw"}[short]
        rows["coverage"].append(row(s.name, short, *display(c[:7])))
        rows["second"].append(row(s.name, short, *display([routing.second(c, r) for r in range(5)])))
        rows["draft"].append(row(s.name, label, *routed(metrics[kind]), sci(draft.REMAINDER, 0)))
    return rows


def record_lines(obj, metrics):
    label = obj["parameters"]["name"] + " " + obj["curve"]
    return [
        f"CHECKED {label} C " + " ".join(obj["C"]),
        f"CHECKED {label} second " + " ".join(obj["second"]),
        f"NUMERICAL {label} sigma_i {obj['sigma_i']} change {obj['change']} "
        f"log2_ratio {obj['log2_ratio']} tail <= {obj['remainder_bound']}",
        f"NUMERICAL {label} shares " + " ".join(map(sci, metrics[3:])),
    ]
