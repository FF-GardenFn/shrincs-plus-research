"""Run the FORS enumeration, sign checks and fixed-routing calculations."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

sys.dont_write_bytecode = True
from curve import coverage, last_positive, sign
from draft import LIMIT, PARAMS, PRECISIONS, TAIL, cross_check, differences, entry, metrics, record, sci
from files import finish

HERE = Path(__file__).resolve().parent
PAPER = "Ren and Yu, ePrint 2026/2502, §6, Table 4, PDF p. 24"
# In the order (setting, k_F, a_F) used in the cited table.
PROFILES = [
    ("128s", 14, 12), ("192s", 17, 14), ("256s", 22, 14),
    ("128f", 33, 6), ("192f", 33, 8), ("256f", 35, 9),
    ("128-24", 6, 24), ("192-24", 9, 25), ("256-24", 12, 25)
]
OTHERS = [("draft", 10, 8192, "Shared certificate, second-difference note, §4, Draft FORS parameters"),
          ("toy", 2, 2, "Design on this page, exhaustive example")]
CASES = OTHERS + [(name, k, 2**a, PAPER) for name, k, a in PROFILES]
CASES += [("component", 12, 7168, "Ren, Zhang and Yu, ePrint 2026/1328, §1, Table 1, PDF p. 4")]
KINDS = ("exact", "raw histories", "paper bound")


def enumerate_curve(t, k):
    words = list(product(range(t), repeat=k))
    result = []
    for r in range(7):
        good = sum(all(any(x[j] == target[j] for x in old) for j in range(k))
                   for target in words for old in product(words, repeat=r))
        result.append(F(good, len(words)**(r+1)))
    assert result == [coverage(t, k, r) for r in range(7)]
    for r, value in enumerate(differences(result)):
        assert sign(t, k, r) == (1 if value > 0 else -1)
    return result


def run():
    toy = enumerate_curve(2, 2)
    one = enumerate_curve(2, 1)
    assert all(x < 0 for x in differences(one))
    assert last_positive(2, 1) == -1
    assert enumerate_curve(3, 1)[1] == F(1, 3)
    lines = ["CHECKED  all targets and ordered histories on the toy alphabets",
             "r  exact  raw histories  paper bound"]
    lines.extend(f"{r}  {x}  {x}  {x}" for r, x in enumerate(toy))
    lines.append("CHECKED  k=1  second[0..4]  " + " ".join(map(str, differences(one))))
    lines.append("CHECKED  C and second differences are rational, rounded for display.")
    lines.append("NUMERICAL  draft routing with decimal precisions " + " and ".join(map(str, PRECISIONS)))
    summary, rows = [], []
    for name, k, t, source in CASES:
        a = t.bit_length()-1
        if t == 1 << a:
            size, params, label = str(a), {"a": a, "k": k}, f"(k,a)=({k},{a})"
        else:
            size = f"t = {t} (not a power of two)"
            params, label = {"t": t, "k": k}, f"(k,t)=({k},{t})"
        curve = [coverage(t, k, r) for r in range(LIMIT)]
        last = last_positive(t, k)
        stats = metrics(curve)
        cross_check(k, [F(t-1, t)**j for j in range(k+1)], curve, stats)
        assert stats[1] > 0
        if name == "draft":
            assert last == 18860 and sci(stats[1], 12) == "1.011755082730e-47"
        if name == "toy":
            assert curve[:7] == toy
        lines.append(f"CHECKED  {name}  {label}  positive 0..{last}  negative from {last+1}")
        for kind in KINDS:
            item = entry("FORS", params, source, kind, curve, stats)
            summary.append(item)
            if kind == "exact":
                lines.extend(record(name, item, stats))
        cells = [sci(x, 5) for x in (curve[1], curve[2], differences(curve[:3])[0], *stats[:3])]
        shares = "<br>".join(sci(x, 5) for x in stats[3:])
        rows.append(f"| {name} | {k} | {size} | {last} | " + " | ".join(cells) + f" | {shares} |")
    lines.append("CHECKED  All three columns coincide for every parameter row.")
    lines.append("NUMERICAL  All routing totals agree with direct generating function evaluations.")
    return lines, summary, rows


def figures(rows):
    n, h, b, c = PARAMS
    _, k, t, _ = CASES[0]
    assert F(n, 2**h) == F(1, 32) and CASES[-1][2] == 7168
    return rows + [
        f"- **CHECKED** For the draft forest of {k} trees of height {t.bit_length()-1}, the last positive second difference is at $r={last_positive(t, k)}$.",
        f"**DESIGN** Route $2^{{{n.bit_length()-1}}}$ signatures to ${h}$-bit addresses independently or in groups of ${c}$ sharing ${b}$ prefix bits, with a final group of ${n%c}$. Group prefixes and individual suffixes are independent and uniform. Both policies average $1/32$ visits.",
        f"**NUMERICAL** The routing columns use {PRECISIONS[0]} and {PRECISIONS[1]} decimal digits and agree within $10^{{-70}}$ relative error between runs. Direct evaluation of both generating functions gives the same displayed totals.",
        f"**CHECKED** The absolute truncation error for each sum is at most ${int(TAIL.scaleb(155))}\\times10^{{-155}}$, below $10^{{-6}}$ of every reported magnitude. This excludes decimal rounding.",
        f"**PROVED** Keep $r=0$ through ${LIMIT-1}$ for coverage and through ${LIMIT-3}$ for the weighted change. Monotonicity gives $|D(r)|\\le1$. Markov’s inequality and the [weight tail estimate, §4](../../../shared-certificate/second-difference/) bound either remainder by $\\max_j G_j(512)/512^{{{LIMIT}}}$. Write $G_j(512)=\\prod_\\ell(1+x_\\ell)$ with one factor per independent signature or group. Rational evaluation gives $\\sum_\\ell x_\\ell<16$ for both policies, hence $G_j(512)<e^{{16}}<3^{{16}}$.",
    ]


# Fixed inputs, citations, formula lines and headings containing numbers.
GIVENS = [
    '**CITED** Ren, Zhang and Yu, [ePrint 2026/1328](https://eprint.iacr.org/2026/1328.pdf#page=9), §3.1, PDF p. 9, describe FORS. “A digest selects one leaf in each tree. The signature reveals one secret and one authentication path per tree.” There is no rejection. Their §2.4, PDF pp. 7–8, defines the fixed-key few-time signature probability $p_{\\rm FTS}(r)=\\Pr[\\mathrm{Acc}(J)\\land\\mathrm{Leaf}(J)\\subseteq I_r]$. Here $J$ is a fresh encoding, $\\mathrm{Acc}$ denotes acceptance, $\\mathrm{Leaf}$ gives its required leaves and $I_r$ is the union opened in $r$ signatures.',
    '**DESIGN** Fix one bottom key. In each of $k\\ge1$ trees with $t\\ge2$ leaves, draw one uniform index for each earlier signature and one for the target. All draws are independent. Write $C(r)$ for the probability above.',
    '**PROVED** Put $q=1-1/t$. All $r$ draws miss a given leaf with probability $q^r$. A match includes its path. Independence across trees gives',
    'C(r)=(1-q^r)^k.',
    '**CITED** For their bucketed scheme with forced pruning (BPORS+FP), Ren, Zhang and Yu, §4.2, PDF p. 14, use $\\Pr[\\mathrm{Acc}(X)\\land\\mathrm{Cover}(X)]\\le\\Pr[\\mathrm{Cover}(X)]$ for a raw candidate $X$.',
    'The second difference $D(r)=C(r+2)-2C(r+1)+C(r)$ compares successive gains.',
    '**PROVED** For $k=1$, $D(r)=-(1-q)^2q^r$. For $k\\ge2$ put $u=(1-q)q^r/(1-q^{r+1})$. Dividing both neighboring values by $C(r+1)$ gives',
    'D(r)/C(r+1)=(1+qu)^k+(1-u)^k-2.',
    'The right side is strictly convex on $[0,1]$ since the first summand has positive second derivative and the second is convex. It vanishes at zero with slope $k(q-1)<0$. At one it is positive since $(1+q)^k\\ge(3/2)^2>2$. Thus there is exactly one other root. As $r$ increases, $u$ decreases strictly from one toward zero. No integer $r$ gives equality. After multiplication by $t^{k(r+2)}$, only the first term of $D(r)$ survives modulo $t$, with residue $1$ or $-1$. For $t=2^a$ this is the odd-numerator test.',
    '**CHECKED** [The sign test](curve.py) encloses $q^r$ by repeated squaring with integer rounding down and up. It doubles precision until the sign is determined. Binary search checks both sides of the last positive index $L$. Convexity ends at $L$. Concavity starts at $L+1$.',
    '**PROVED** Write $R$ for the visit count and $\\sigma_j=\\mathbb E_j[C(R)]$ for independent ($i$) and grouped ($g$) routing. With $G_j(z)=\\mathbb E_j[z^R]$, the [weights](../../weights/) are the coefficients $w_r$ of $(G_g-G_i)/(1-z)^2$. The [identity in §3](../../../shared-certificate/second-difference/) gives $\\delta=\\sigma_g-\\sigma_i=\\sum_r w_r D(r)$. The signed shares $s_r=w_rD(r)/\\delta$ divide up the change alone. The weights are nonnegative with positive sum here, so grouping lowers coverage for a single tree.',
    '**CITED** The numbered profiles use only the “FORS tree counts and heights” $(k_F,a_F)$ from Ren and Yu, [ePrint 2026/2502](https://eprint.iacr.org/2026/2502.pdf#page=24), §6, Table 4, PDF p. 24. The table below writes these as $k,a$ with $t=2^a$. Ren, Zhang and Yu, §1, Table 1, PDF p. 4, separately list “For FORS, $(t,k)=(7168,12)$.” This lies outside their power-of-two description. The component row assumes uniform indices over those leaves.',
    '**DESIGN** The draft row follows [the note, §4](../../../shared-certificate/second-difference/).',
    '| Forest | $k$ | $a$ or leaf count | $L$ | $C(1)$ | $C(2)$ | $D(0)$ | $\\sigma_i$ | $\\delta$ | $\\log_2(\\sigma_g/\\sigma_i)$ | $s_0,s_1,s_2,s_3$ |',
    '**CHECKED** The [record](selfcheck.out) gives $C(0)$ through $C(6)$ and $D(0)$ through $D(4)$ for every row. The [data](summary.json) use all three labels. Draft and toy results follow.',
    '**DESIGN** Run `python3 -B check.py --verify` with assertions enabled to compare this page, record and data. Omit `--verify` for the record or use `--json` for the data.',
]


if __name__ == "__main__":
    lines, data, rows = run()
    sys.exit(finish(HERE, lines, data, {"README.md": (figures(rows), GIVENS, 10)}))
