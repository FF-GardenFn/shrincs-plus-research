"""Recompute the record, all numbers in the tables and the machine-readable summary."""
from collections import defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
import difflib
import json
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
sys.dont_write_bytecode = True

import crosscheck
import draft
import workloads
from curves import KINDS, curves, example
from exhaustive import pair_counts, small_checks
from parameters import APPLICATIONS, COMPONENT, PLAIN, SETTINGS
from report import curve_rows, entry, record_lines, row, sci, small_rows
from shape import signs

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

HERE = Path(__file__).resolve().parent


def fors_ratio(both):
    # Note §4. Keep the fixed-count probabilities rational up to the routing step.
    def curve(r, height, trees):
        return (1 - (1 - F(1, 2 ** height)) ** r) ** trees

    from itertools import product
    for r in range(4):
        histories = list(product(product(range(2), repeat=2), repeat=r))
        hits = sum(all(any(pair[j] == 0 for pair in hist) for j in range(2)) for hist in histories)
        assert curve(r, 1, 2) == F(hits, len(histories))
    c = [curve(r, 13, 10) for r in range(draft.TERMS)]
    sigma, change, bits = draft.compare(c, both)[:3]
    assert f"{-sigma.ln()/D(2).ln():.15f}" == "130.237718224034149"
    assert f"{-(sigma + change).ln()/D(2).ln():.15f}" == "130.237718200607526"
    return bits


def run():
    draft.check_routing()
    workloads.small_binomial()
    both = [draft.laws(p) for p in draft.PRECISIONS]
    assert abs(both[0][-1] / both[1][-1] - 1) < F(1, 10 ** 100)
    record, summary, rows = [], [], defaultdict(list)
    small = small_checks()
    assert crosscheck.plain() == small[0][2]["exact"]
    record.append("CHECKED plain independent guard sets, every target through three histories")
    record.append("CHECKED first successful counter and two-history sign cases by enumeration")
    fors = fors_ratio(both)
    record.append(f"NUMERICAL FORS height 13 trees 10 log2_ratio {sci(fors)}")
    for key, lines in small_rows(small).items():
        rows[key].extend(lines)
    record.append("CHECKED pooled DAG, all ordered histories and targets")
    for s, limit, c in small:
        record.append(f"CHECKED {s.name} U {s.U} tau {s.tau} through {limit} exact "
                      + " ".join(map(str, c["exact"])))
    record.append("CHECKED local avoidance, local grant and small routing by enumeration")
    for O in (1, 2, 4, 8):
        for layers in (2, 3, 4, 5):
            need, each, pairs = pair_counts(O, layers)
            diff = F(need - each, pairs)
            rows["pairs"].append(row(O, layers, need, each, pairs, diff))
            record.append(f"CHECKED pairs O {O} layers {layers} need {need} each {each} total {pairs} second {diff}")
    need, each, pairs = pair_counts(PLAIN.O, PLAIN.layers)
    record.append(f"CHECKED plain need {need} each {each} out of {pairs} ordered pairs")
    record.append(f"CHECKED plain C(1) {example(1)} C(2) {example(2)} C(3) {example(3)} "
                  f"second(0) {example(2)-2*example(1)} second(1) {example(3)-2*example(2)+example(1)}")
    record.append(f"NUMERICAL routing at {draft.PRECISIONS[0]} and {draft.PRECISIONS[1]} digits "
                  f"through count {draft.TERMS-1}, through weight {draft.TERMS-3}, "
                  f"PGF tail at {draft.X} = {sci(both[1][-1])}")
    reported = ("5.83e-5", "2.63e-5", "1.12e-5", "3.42e-3", "9.17e-4", "2.27e-4",
                "1.59e-8", "1.57e-8", "2.45e-8")
    assert tuple(sci(s.tau, 2) for s in APPLICATIONS) == reported
    shares = {}
    for s in SETTINGS:
        child = []
        cs = curves(s, draft.TERMS - 1, child)
        if s in APPLICATIONS:
            q, h, printed, lo, hi = workloads.cross(s, cs["exact"], child)
            rows["cross"].append(row(s.name, q, h, printed, f"{hi:.6f}"))
            record.append(f"NUMERICAL {s.name} original log2 Q {q} h {h} Table 6 {printed} "
                          f"bits including full tail allowance {lo:.10f} truncated {hi:.10f}")
        first = signs(s, cs)
        record.append(f"CHECKED {s.name} N {s.N} rank bits {s.width} tau {sci(s.tau)}")
        if first:
            record.append(f"CHECKED {s.name} all curves convex at 0..{draft.TERMS-3}, "
                          f"paper bound first exceeds exact at {first}")
        else:
            record.append(f"CHECKED plain Eq. (7) at 0..{draft.TERMS-1}, second positive at 0..3, "
                          f"negative at 4..{draft.TERMS-3}")
        metrics = {}
        for kind in KINDS:
            results = metrics[kind] = draft.compare(cs[kind], both)
            assert results[1] > 0
            obj = entry(s, kind, cs[kind], results)
            summary.append(obj)
            record.extend(record_lines(obj, results))
        if s.name == "128f":
            alt = crosscheck.exact_128f(draft.TERMS - 1)
            assert alt == cs["exact"]
            for prec in draft.PRECISIONS:
                ratio = crosscheck.routing_ratio(alt, prec)
                assert abs(ratio / metrics["exact"][2] - 1) < D("1e-100")
            record.append(f"CHECKED 128f backward count through {len(alt) - 1}, "
                          f"C(1) {sci(alt[1])} C(2) {sci(alt[2])} second(0) {sci(alt[2]-2*alt[1])}")
            record.append(f"NUMERICAL 128f direct polynomial products log2_ratio {sci(ratio)}")
        shares[s.name] = metrics["exact"][3:]
        for key, lines in curve_rows(s, cs, metrics).items():
            rows[key].extend(lines)
    record.append("OK")
    claims = sentences(small, shares, fors)
    return "\n".join(record) + "\n", json.dumps(summary, indent=2, ensure_ascii=False) + "\n", rows, claims


# Each named group is an explicit list of rows regenerated by the run.
# Comparing the full tables also checks column order and repeated values.
TABLES = [
    ("headline", r"| Set | PDF page | $C(1)$ | $C(2)$ | $\Delta^2 C(0)$ | Convex at $r$ | $\log_2(\sigma_g/\sigma_i)$ | Share at $0$–$3$ |", "|---|---:|---:|---:|---:|---:|---:|---:|"),
    ("graph", r"| Test | $K$ | $B$ | $O$ | $\ell$ | $c$ | $E$ | $U$ | $r_{\max}$ | $C(r_{\max})$ |", "|---|---:|---:|---:|---:|---|---:|---:|---:|---:|"),
    ("binary", r"| $r$ | Exact | Raw histories | Paper bound |", "|---:|---:|---:|---:|"),
    ("selection", r"| $p$ | $\tau$ | Exact, 2 | Raw, 2 | Bound, 2 | Exact, 3 | Raw, 3 | Bound, 3 |", "|---:|---:|---:|---:|---:|---:|---:|---:|"),
    ("pairs", r"| $O$ | $\ell$ | Need | Each | Ordered pairs | $\Delta^2 C(0)$ |", "|---:|---:|---:|---:|---:|---:|"),
    ("parameters", r"| Set | $K$ | $B$ | $O$ | $L$ | $\ell$ | $c$ | $E$ | $\Delta$ | $N$ | $\omega$ | $\tau$ |", "|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|"),
    ("coverage", r"| Set | Curve | $C(0)$ | $C(1)$ | $C(2)$ | $C(3)$ | $C(4)$ | $C(5)$ | $C(6)$ |", "|---|---|---:|---:|---:|---:|---:|---:|---:|"),
    ("second", r"| Set | Curve | $\Delta^2 C(0)$ | $\Delta^2 C(1)$ | $\Delta^2 C(2)$ | $\Delta^2 C(3)$ | $\Delta^2 C(4)$ |", "|---|---|---:|---:|---:|---:|---:|"),
    ("sign", r"| Set | Positive indices checked | Negative from, exact and raw | Negative from, paper bound | First strict gap |", "|---|---:|---:|---:|---:|"),
    ("draft", r"| Set | Curve | $\sigma_i$ | Change for this curve | Log ratio | Absolute tail bound |", "|---|---|---:|---:|---:|---:|"),
    ("shares", r"| Set | Curves | $r=0$ | $r=1$ | $r=2$ | $r=3$ |", "|---|---|---:|---:|---:|---:|"),
    ("cross", r"| Set | $\log_2 Q$ | $h$ | Table 6 | Truncated $-\log_2\rho$ |", "|---|---:|---:|---:|---:|"),
]


def sentences(small, shares, fors):
    """Computed sentences and repeated figures outside table rows and record quotes."""
    n, h, b, group = draft.DRAFT
    exp = n.bit_length() - 1
    low, high = draft.PRECISIONS
    binary = next(s for s, _, _ in small if s.name == "binary")
    ranks = [(s, c) for s, _, c in small if s.name == "rank"]
    rank, curves_at_rank = ranks[0]
    raw = curves_at_rank["raw histories"]
    assert binary.K == binary.B == rank.K == rank.B == rank.O == 1
    assert binary.O == binary.t == binary.layers and binary.tau == 1
    assert rank.t == rank.layers and rank.caps == (2, 2)
    assert len(ranks) == 3 and all(c["raw histories"] == raw for _, c in ranks)
    assert all(c["exact"] == c["paper bound"] == [s.tau * v for v in raw] for s, c in ranks)
    assert all(s.tau == 1 for s, _, _ in small if s.name != "rank")
    assert len([s for s, _, _ in small if s.name not in ("rank", "binary")]) == 4
    assert len(SETTINGS) - 1 == len(shares) - 1 == 10 and n == 1 << exp
    limited = [s for s in APPLICATIONS if s.name.endswith("-24")]
    assert tuple(limited) == APPLICATIONS[-3:]
    assert all(shares[s.name][0] > F(95, 100) for s in limited)
    assert COMPONENT.caps == (3,) * 8
    special, = (s for s in APPLICATIONS if s.cutoff != COMPONENT.cutoff)
    fewer, _, n1 = pair_counts(4, 3)
    more, _, n2 = pair_counts(8, 3)
    assert fewer < more and F(fewer - 1, n1) > F(more - 1, n2)
    mantissa, power = sci(fors, 2).split("e")
    first, second, third = [s.tau for s, _ in ranks]
    assert first > second > third
    assert draft.REMAINDER == D("2e-155")
    width = draft.TERMS
    return {
        "README.md": [
            "With at least three layers, the second visit adds more coverage than the first for every "
            "legal parameter choice. Two layers can give the opposite sign.",
            f"For all ten published sets, the gain per visit grows strictly at indices $0$ through "
            f"${width - 3}$ on all three curves.",
            "In the paper’s plain example the second difference is positive through $3$ and negative "
            "from $4$ onward.",
            "For 192f the first four terms in the weighted sum below account for about "
            f"{sum(shares['192f']):.2%} of the increase.",
            "For each limited-use set the first term alone accounts for more than 95%.",
            f"The calculations use {low} and {high} decimal digits.",
            f"The **paper’s bound curve** uses the exact local test through ${COMPONENT.cutoff}$ "
            f"visits to a tree (${special.cutoff}$ for {special.name}).",
            rf"The [draft routing](../../weights/) uses $2^{{{exp}}}$ signatures, "
            f"${h}$ address bits and a shared ${b}$-bit prefix in groups of ${group}$, "
            f"with a final group of ${n % group}$.",
            "The last three rows are the limited-use sets.",
            r"The last two columns give the log ratio in bits and the share of the increase carried "
            r"by indices $0$ through $3$ in the [weighted sum of second differences]"
            r"(../../../shared-certificate/second-difference/).",
            rf"For Forest of Random Subsets (FORS) at the same routing, "
            rf"$\log_2(\sigma_g/\sigma_i)\approx{mantissa}\times10^{{{int(power)}}}$",
            f"raw coverage is ${raw[2]}$ after two visits and ${raw[3]}$ after three.",
            "At both counts the exact and bound curves coincide.",
            f"They equal the raw values multiplied by ${first}$, ${second}$ or ${third}$ "
            "as the threshold is lowered.",
        ],
        "DETAILS.md": [
            rf"exactly for $m\le{COMPONENT.cutoff}$ ($m\le{special.cutoff}$ for {special.name})",
            "Direct enumeration, Eq. (7) and the recurrence agree through three histories.",
            r"All four tests have $\tau=1$.",
            rf"For a smaller plain instance, take $K=B={binary.B}$, $O=t=\ell={binary.t}$ and no rejection.",
            rf"Take $K=B=O={rank.K}$, $t=\ell={rank.t}$, $c=(2,2)$ and $E={rank.E}$.",
            "There are " + f"${rank.U}$ legal ranks among ${1 << rank.width}$ bit strings, "
            rf"so $\eta={F(rank.U, 1 << rank.width)}$.",
            "At $t=2$ and three layers, increasing $O$ from $4$ to $8$ gives such a decrease.",
            r"For every legal BGS-CC setting with $\ell\ge3$, $\Delta^2 C_{\rm exact}(0)>0$.",
            r"With two layers the sign is negative if $O=K=N=1$ and positive otherwise.",
            r"at three layers and one initial owner the recurrence gives exactly $2(t-1)^2$ plain "
            "pairs needing both histories.",
            rf"$(K,B,O,L,\ell)=({COMPONENT.K},{COMPONENT.B},{COMPONENT.O},{COMPONENT.L},{COMPONENT.layers})$, "
            rf"“$c_j={COMPONENT.caps[0]}$ for every $j$, and $E={COMPONENT.E}$” and threshold "
            f"${COMPONENT.threshold}$.",
            "All application acceptance rates round to those printed in Table 5.",
            "Substitution in Eq. (7) gives positive differences at $0$ through $3$ and negative ones "
            "at $4$ and $5$.",
            rf"Use $Q=2^{{{exp}}}$ signatures, $h={h}$ address bits and a shared prefix of "
            f"${b}$ bits in fixed groups of ${group}$, with a final group of ${n % group}$.",
            rf"Both laws have mean $\lambda=Q2^{{-h}}={F(n, 1 << h)}$.",
            "The [overview](README.md) sums these shares at indices $0$ through $3$.",
            f"At {low} and {high} decimal digits, grouping raises coverage for every set.",
            f"the expectation tail from count ${width}$ and the weighted change tail from index "
            f"${width - 2}$ " + rf"are each at most $\max(G_i(X),G_g(X))/X^{{{width}}}$ at $X={draft.X}$.",
            rf"the common bound is below $3^{{16}}/{draft.X}^{{{width}}}<2\times10^{{-155}}$.",
            r"This is below one part in $10^6$ of every reported draft expectation and change.",
            f"We use the exact curve through count ${width - 1}$.",
            rf"bounds the omitted mass by $\binom Q{{{width}}}\theta^{{{width}}}$.",
            "At both precisions, rounding the bits down as in the paper matches every printed entry.",
            f"All exact probabilities through count ${width - 1}$ agree with the forward recurrence.",
        ],
    }

# Paper locators, section links, formula constants and other fixed inputs.
# Each pair pins the numeric tokens to a particular line after the computed
# sentences above have been removed. Unlisted numbers fail the comparison.
REFERENCE_LINES = {
    "README.md": [
        ('A route passes through one tree', "2 1"),
        ('- **PROVED** With at least three', "4 4"),
        ('- **CHECKED** For all ten published', "7 7"),
        ('- **PROVED** Every published curve eventually', "7 7"),
        ('- **NUMERICAL** For 192f the first', "8 8"),
        ('**CITED** In guarded sharing, a leaf', "3.5 12 2026 2502 14 1 3 4.2 4.4 14 18 5.3 21 1 1"),
        ('The [fixed-count calculation](DETAILS.md#2-calculating-the-c', "2"),
        ('**DESIGN** The **exact** curve follows Ren', "2.3 6 6 27"),
        ('\\Delta^2 C(r)=C(r+2)-2C(r+1)+C(r).', "2 2 2 1"),
        ('**CITED** “Ours” is the component in', "1 1 3 6 5 24 5 5"),
        ('**NUMERICAL** The last two columns give', "4 4"),
        ('**PROVED** The exact curve is the', "1 1"),
        ('**CHECKED** In the [small experiment in', "3 3"),
        ('Use Python 3.9 or later with', "3.9 3 3 10 10"),
    ],
    "DETAILS.md": [
        ('## 1. The coverage experiment', "1"),
        ('**DESIGN** Take $r$ independent histories drawn', "0 0"),
        ('**CITED** [Ren and Yu, *Shorter Hash-Based', "2026 2502 6 2.3 1 6"),
        ('**DESIGN** Here the paper’s history count', "0 0 1"),
        ('**CITED** A directed acyclic graph (DAG)', "2.4 7"),
        ('**CITED** In plain guarded sharing (GS),', "1 2 0 3.2 9 11 2"),
        ('(o_0,x_0,\\ldots,x_{\\ell-1})\\in[O]\\times[t]^\\ell,\\qquad', "0 0 1"),
        ('o_{i+1}=x_i\\quad(0\\le i<\\ell-1),\\qquad \\ell\\ge2.', "1 0 1 2"),
        ('Each nonfinal leaf hashes a separately', "3.3 11 3 4 3.4 11 12 6 3.5 12"),
        ('**CITED** BGS-CC combines bucket thinning, guarded', "1 3 1"),
        ('Let $k=L+1$ count the openings per', "1 4.1 4.3 13 15 11 12"),
        ('\\mathcal L=\\{e\\in\\mathbb Z_{\\ge0}^k:e_j\\le c_j\\ (j\\in[k]),\\ \\sum_j', "0"),
        ('\\qquad N=[X^E]\\prod_j(1+X+\\cdots+X^{c_j}),', "1"),
        ('**CITED** The signature carries a counter,', "4.2 14 15 4.4 14 17"),
        ('For this guarded graph, §5.3, PDF', "5.3 21"),
        ('**CITED** In §4.4, Eq. (13), PDF', "4.4 13 16 32 2"),
        ('y<\\Delta,\\quad z<U,\\quad 1\\le\\Delta\\le2^{32},', "1 2 32"),
        ('\\qquad p=\\Delta/2^{32},\\quad \\eta=U/2^\\omega,\\quad \\tau=p\\eta.', "2 32 2"),
        ('“The independent rejection-sampling test multiplies raw', "5.3"),
        ('**CITED** The signer tries up to', "2 32 4.4 2 18 17 4.4 17 19 3 5.1 19"),
        ('The proof size gives no further', "4.5 17"),
        ('Fix any legal rank. Its probability', "1 2"),
        ('## 2. Calculating the curves', "2"),
        ('**CITED** Fix a target codeword $e$.', "5.3 21 22 21"),
        ('D_e(S)=\\sum_{j\\in[L]\\setminus S}2^{L-j-1} A_e(S\\cap[j]).', "2 1"),
        ('A first divergence at depth $j$', "2 1"),
        ('**CITED** Let $m$ histories visit this', "0 0 1 5.3 23 24 21"),
        ('f(m,v)=\\frac1N\\sum_{e\\in\\mathcal L}\\sum_{S\\subseteq[k]}(-1)^{|S|}', "1 1"),
        ('\\left(\\frac{D_e(S)}{(t-1)N}\\right)^{m-v}.', "1"),
        ('For counts $(a,d)$ put $h_{a,d}=\\sum_{(e,S):\\,(A_e(S),D_e(S)', "1"),
        ('f(m,v)=\\frac{\\sum_{a,d} h_{a,d}a^v d^{m-v}}{N^{m+1}(t-1)^{m-v}}.', "1 1"),
        ('**CITED** Condition on $n$ histories in', "1 1 1 5.3 25 26 22"),
        ("M_n(m,m')=\\sum_{v=1}^m P_{m,1/t}(v) f(m,v) P_{n-m,1/t}(m'-v),", "1 1 1"),
        ('\\qquad F(n)=b_n^\\top M_n^\\ell\\mathbf 1,\\qquad F(0)=0.', "1 0 0"),
        ('Only positive counts are kept, since', "1"),
        ('**CITED** The one-coordinate probability $D_B(r)$ averages', "5.3 27 28 1 22 23"),
        ('D_B(r)=\\sum_{n=0}^r P_{r,1/B}(n)F(n),\\qquad', "0 1"),
        ('\\rho=\\tau\\sum_{r=0}^Q P_{Q,2^{-h}}(r) D_B(r)^K.', "0 2"),
        ('At a fixed count, $C_{\\rm raw}(r)=D_B(r)^K$', "23 1 0 0 1 1 1 3.6 13 5.2 20 5.3 22"),
        ('**CITED** Section 6, PDF p. 27,', "6 27 1 0 0"),
        ('**DESIGN** Call this cutoff $d_0$. The', "0"),
        ('**PROVED** The grant can only add', "0 6"),
        ('## 3. Exhaustive experiments', "3"),
        ('**CITED** In the running example $(O,t,\\ell)=(4,2,3)$,', "4 2 3 2 1 0 1 2 1 1 0 0 1 3.5 12 13 7 13"),
        ('C(r)=1-(7/8)^r-2(3/4)^r+(11/16)^r+(21/32)^r+(5/8)^r-(9/16)^r.', "1 7 8 2 3 4 11 16 21 32 5 8 9 16"),
        ('**CHECKED** Direct enumeration, Eq. (7) and', "2 1"),
        ('## 4. When two histories are', "4"),
        ('**DESIGN** Define the second difference by', "2 2 2 1 2 2 0 2 2 1"),
        ('**PROVED** There are $M=Ot^\\ell$ routes. In', "1 2 1"),
        ('(A+D,\\ (t-1)(2A+D)).', "1 2"),
        ('Both histories can match the next', "1"),
        ('After the last slot $A+D$ counts', "2 1 2 1 1 1"),
        ('\\Delta^2 C(0)=\\frac{A+D-2M}{M^2}', "2 0 2 2"),
        ('=\\frac{\\text{need}-\\text{each}}{M^2}.', "2"),
        ('This is the pair interpretation of', "2"),
        ('Write $\\nu(Y)$ for the number of', "2 1 1"),
        ('C_{\\rm exact}(1)=\\frac{\\tau}{U},\\qquad', "1"),
        ('\\Delta^2 C_{\\rm exact}(0)', "2 0"),
        ('=\\frac{\\tau}{U^2}\\big(\\mathbb E[\\nu(Y)]-1\\big).', "2 1"),
        ('With at least three layers, change', "2 2 2"),
        ('With two layers and $O>1$, change', "1 1 1 1 0 2"),
        ('The raw curve has the same', "0"),
        ('## 5. Parameter sets', "5"),
        ('**CITED** We label “Ours” from §1,', "1 1 3 1 6 6 27"),
        ('The remaining BGS-CC inputs come from', "6 5 24 2 2 6 23 24 2 32"),
        ('## 6. Values at small history', "6"),
        ('## 7. Where the curves bend', "7"),
        ('A short comparison of geometric terms', "3"),
        ('**PROVED** In this example the sign', "1 2 6 7 8 3 4 1 2 6"),
        ('g(11/16)+g(21/32)+g(5/8)<g(7/8)+2g(3/4).', "11 16 21 32 5 8 7 8 2 3 4"),
        ('All positive bases are at most', "11 16 9 16"),
        ('**PROVED** There are $J=K\\ell(L+1)$ guard and', "1 1"),
        ('1/V\\le p_*\\le1/T.', "1 1"),
        ('For any two distinct requirements a', "1 2 1 1"),
        ('For two guards in the same', "1 1 1 1 1 2"),
        ('Set $\\beta=\\alpha-1/(2V)$. Independence across histories bounds', "1 2"),
        ('C_{\\rm raw}(r\\mid Y)=1-\\sum_\\iota(1-p_\\iota)^r+\\varepsilon_r,', "1 1"),
        ('\\qquad 0\\le\\varepsilon_r\\le\\binom J2\\beta^r.', "0 2"),
        ('Each negative geometric term contributes $-p_\\iota^2(1-p_\\iota)^r$.', "2 1 2 1 0 2 2"),
        ('\\Delta^2 C_{\\rm raw}(r\\mid Y)\\le -\\alpha^r/V^2 +', "2 2 0"),
        ('**PROVED** The slot test has $J=K\\ell$,', "1 0 4 4 0"),
        ('\\Pr[Z\\le d_0]\\le4^{d_0}\\mathbb E[4^{-Z}]', "0 4 0 4"),
        ('\\le4^{d_0}(1-3t/(4T))^r\\le4^{d_0}\\beta^r.', "4 0 1 3 4 4 0"),
        ('The last inequality uses $\\alpha=1-1/T$, $\\beta=\\alpha-1/(2T)$', "1 1 1 2 2 1 0 2 2 2 4 0"),
        ('**PROVED** In both cases $\\beta/\\alpha\\le1-1/(2V)$. Every', "1 1 2 2 1 1 2 2 1 1 2 0 2 0 0 2 2 0 0 1 2"),
        ('## 8. Coverage under the draft', "8"),
        ('**PROVED** Let $\\sigma_i$ and $\\sigma_g$ be', "3"),
        ('\\delta=\\sigma_g-\\sigma_i=\\sum_r w_r\\Delta^2 C(r),', "2"),
        ('\\qquad \\text{share at }r=\\frac{w_r\\Delta^2 C(r)}{\\delta}\\quad(\\delta\\ne0).', "2 0"),
        ('**NUMERICAL** At 220 and 280 decimal', "2"),
        ('**PROVED** All curves are nondecreasing and', "0 1 0 1 2 1"),
        ('Write $G_i(X)=\\mathbb E_i[X^R]$ and $G_g(X)=\\mathbb E_g[X^R]$', "4 60 60 1"),
        ('**CHECKED** At this $X$, write either', "1 16 1 1 3"),
        ('## 9. Comparison with the paper’s', "9"),
        ('**CITED** Section 6, Table 4, PDF', "6 4 24 6 25 2 1 5.3 23 2 28"),
        ('**DESIGN** Write $\\theta$ for the binomial', "2 2 31 6 27"),
        ('## 10. Reproducing the calculation', "10"),
        ("**PROVED** In [local.py](local.py), the condition $e'_j<e_j$", "1 0 0 1"),
        ('Define $I(m,v)=\\sum_{a,d}h_{a,d}a^vd^{m-v}$ and the row polynomial', "1 1"),
        ("t^n N^{n+1}\\sum_{m'=1}^n M_n(m,m')X^{m'}", "1 1"),
        ('=R_m(X)[N(t-1+X)]^{n-m}.', "1"),
        ('Thus [curves.py](curves.py) can sum the weighted', "1"),
        ('**CHECKED** [crosscheck.py](crosscheck.py) enumerates every plain target', "128"),
        ('**DESIGN** With Python 3.9 or later', "3.9 3 3"),
    ],
}


def differences(name, expected, actual):
    if expected == actual:
        return []
    diff = difflib.unified_diff(expected.splitlines(), actual.splitlines(), fromfile="run",
                                tofile=name, n=1, lineterm="")
    return [name + " differs from this run", *diff]


def page_errors(name, page, record, rows, claims):
    """Compare the displayed values, then reject any unlisted numerical text."""
    errors = []
    blocks = re.findall(r"^```text[ \t]*\n(.*?)^```[ \t]*$", page, flags=re.M | re.S)
    quoted = [line for block in blocks for line in block.splitlines()]
    for line in quoted:
        if line not in record.splitlines():
            errors.append(f"{name} quotes a line absent from the run\n  {line}")
    if name == "DETAILS.md":
        prefixes = ("CHECKED plain need ", "CHECKED plain C(1)", "NUMERICAL routing at ",
                    "CHECKED 128f backward ", "NUMERICAL 128f direct ")
        for prefix in prefixes:
            line, = [s for s in record.splitlines() if s.startswith(prefix)]
            if line not in quoted:
                errors.append(f"{name} is missing the record line\n  {line}")
    prose = re.sub(r"^```text[ \t]*\n(.*?)^```[ \t]*$", "", page, flags=re.M | re.S)
    tables = []
    for key, header, rule in TABLES:
        if (key == "headline") == (name == "README.md"):
            tables.extend([header, rule, *rows[key]])
    actual = [line for line in prose.splitlines() if line.startswith("|")]
    errors.extend(differences(name + " tables", "\n".join(tables), "\n".join(actual)))
    for claim in claims:
        if prose.count(claim) != 1:
            errors.append(f"{name} must state this result once\n  {claim}")
    references = dict(REFERENCE_LINES[name])
    for line in prose.splitlines():
        if line.startswith("|"):
            continue
        rest = line
        for claim in claims:
            rest = rest.replace(claim, "")
        numbers = " ".join(re.findall(r"\d+(?:\.\d+)?", rest))
        for anchor in references:
            if line.startswith(anchor):
                if numbers != references[anchor]:
                    errors.append(f"{name} reference numbers differ\n  {line}")
                del references[anchor]
                break
        else:
            if numbers:
                errors.append(f"{name} has an unlisted number\n  {line}")
    errors.extend(f"{name} is missing a reference line beginning {key}" for key in references)
    return errors


def main():
    if sys.argv[1:] not in ([], ["--verify"]):
        print("Usage: python3 -B check.py [--verify]")
        return 1
    with localcontext() as ctx:
        ctx.prec = max(draft.PRECISIONS)
        record, summary, rows, claims = run()
    if not sys.argv[1:]:
        sys.stdout.write(record)
        return 0
    errors = []
    for name, expected in (("selfcheck.out", record), ("summary.json", summary)):
        file = HERE / name
        if file.is_file():
            errors.extend(differences(name, expected, file.read_text(encoding="utf-8")))
        else:
            errors.append(name + " is missing")
    for name, statements in claims.items():
        page = HERE / name
        if page.is_file():
            errors.extend(page_errors(name, page_text(page.read_text(encoding="utf-8")), record, rows, statements))
        else:
            errors.append(name + " is missing")
    if errors:
        print("\n".join(errors))
        return 1
    print("OK. The record and the page match the run.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
