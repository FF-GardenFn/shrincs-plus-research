"""Print the record or compare the rerun with the saved data and both pages."""
import difflib
import json
import re
import sys
from collections import Counter
from decimal import Decimal as D, localcontext, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

sys.dont_write_bytecode = True
import baseline
from calculations import experiment, params
from parameters import TOY
from results import number, tables, endpoints

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from page_markup import page_text

HERE = Path(__file__).resolve().parent
QUOTES = re.compile(r"^```text\n(.*?)^```$", re.M | re.S)


def tex(x, digits, direction=None):
    mantissa, exponent = number(x, digits, direction).split("e")
    return mantissa + r"\times10^{" + str(int(exponent)) + "}"


def figures(groups, facts):
    """Statements that carry results. Each block of rows must occur in order."""
    from published import claims, show
    readme = [*groups["overview"], *claims(facts)]
    # Literal numbers in the plain opening are in words. The strict inequalities
    # and the row count are also checked in claims() and here.
    assert len(facts["published"]) == 10
    readme.append(
        "At all ten published settings, multiplying the probabilities of acceptance and coverage understates "
        "the joint probability after two signatures. Ignoring both tests overstates it. At one limited-use setting "
        "fewer than one in forty million raw draws pass, yet joint coverage retains more than half of unrestricted "
        "coverage. Selecting only the earlier signatures has a much smaller effect, which can have either sign."
    )
    n, h, b, size = baseline.DRAFT
    exponent = n.bit_length()-1
    first, second = baseline.PRECISIONS
    last = baseline.LENGTH-1
    assert 2**exponent == n and baseline.TAIL == D("2e-155") and last == 59
    space, good, total, both, covered, product, bound = facts["small"]
    c, ambient, unrestricted, ceiling = facts["toy"]
    den = space**2
    assert (c[2], ambient[2]) == (F(both, total), F(covered, total))
    assert total == good**2*space and den == TOY.omega**2
    assert product < c[2] < unrestricted[2] < ambient[2] < bound == ceiling[2]
    assert all((v[2]*den).denominator == 1 for v in (ambient, unrestricted))
    test = facts["published"]["192-24"]
    # Exhaust the two-address counterexample in the proof of the weight identity.
    from itertools import product as tuples
    addresses = list(tuples(range(2), repeat=2))
    def distribution(rows):
        return [F(sum(pair.count(0)==j for pair in rows),len(rows)) for j in range(3)]
    independent = distribution(addresses)
    together = distribution([v for v in addresses if v[0]==v[1]])
    shifts = [sum((b-a)*v for a,b,v in zip(independent,together,row))
              for row in ((0,0,1),(0,1,1))]
    assert shifts[0]>0>shifts[1]
    def vector(row):
        return "(" + ",".join(map(str,row)) + ")"
    details = [
        "For example, take two signatures with one address bit and let them share that bit under grouping. "
        "The curves $(0,0,1)$ and $(0,1,1)$ are ordered at every visit count. "
        f"Independent routing gives probabilities ${vector(independent)}$ for zero, one and two visits. "
        f"Grouping gives ${vector(together)}$. The changes are ${shifts[0]}$ and ${shifts[1]}$, respectively.",
        f"**CHECKED** At 192-24 the first two corrections put the ratio of $H(2)$ to unrestricted "
        f"coverage in {show(test['overlap_check'],10)}. The exact ratio rounds to "
        f"{show(test['bounded_pair'][5],10)}. The [record](selfcheck.out) gives the fractions. "
        "On the small trees the alternating bounds are compared with exhaustive unions.",
        *groups["headline"], *groups["methods"], *groups["intro"], *groups["toy"], *groups["selection"], *groups["partial"],
        *groups["ceiling"], *groups["retained"], *groups["uncertainty"],
        *groups["diagnostic"], *groups["routing"], *groups["publication"],
        r"**DESIGN** Use $(K,B,t,k,m_{\max})=" + params(TOY).replace(" ", "") +
        "$ from the [second-difference note, §4](../../../shared-certificate/second-difference/). "
        "The outer paths cost two nodes. A sibling pair costs one further node and any other pair costs two. "
        "At least one of the two selected pairs must therefore consist of siblings.",
        f"At two visits, coverage with accepted histories and the target test dropped is "
        f"${covered}/{total}={ambient[2]*den}/{den}$.",
        f"The accepted-and-covered probability is ${both}/{total}$.",
        "It exceeds the product of the marginals. It is smaller than coverage with the target test dropped and "
        f"smaller than the raw value of ${unrestricted[2]*den}/{den}$.",
        f"**DESIGN** The draft uses $N=2^{{{exponent}}}$ signatures, $h={h}$ address bits, $b={b}$ shared prefix "
        f"bits, groups of ${size}$ and a final group of ${n%size}$.",
        "Independent routing draws independent uniform addresses. Grouped routing fixes the groups in advance, "
        "draws a uniform prefix for each group independently and uses independent uniform suffixes. Let $R$ count "
        f"earlier signatures at the independent target address. Both policies have mean $N2^{{-h}}={F(n,2**h)}$.",
        f"**PROVED** In the finite calculation we retain visits through ${last}$ and weights through ${last-2}$. "
        "Only beyond those limits do we use the general unit bound. Indeed, a coverage curve is nondecreasing by "
        "coupling histories and takes values in $[0,1]$. Its increments lie in $[0,1]$, so their difference has "
        "magnitude at most one. The same applies to $U$.",
        r"For $G_s(z)=\mathbb E_s[z^R]$, the [note, §4](../../../shared-certificate/second-difference/) bounds both "
        r"omitted tails by $\max_s G_s(512)/512^{" + str(last+1) + r"}$. Here is an integer allowance for this "
        r"particular routing. Let $p=2^{-h}$, $v=2^{b-h}$ and let $c_*=" + str(size) + r"$ denote the largest group "
        r"size. For a group of size $l\le c_*$ the binomial expansion gives",
        r"\frac{3^{16}}{512^{" + str(last+1) + "}}<" + tex(baseline.TAIL, 1) + ".",
        f"Thus each finite remainder sum gets one additional allowance of ${tex(baseline.TAIL, 1)}$ for the original "
        "omitted terms.",
        f"**NUMERICAL** [baseline.py](baseline.py) evaluates the introductory row at {first} and {second} decimal digits. "
        r"“Known terms” uses $\widehat{\sigma}_i$, $\widehat{\delta}$ and $\log_2(1+\widehat{\delta}/\widehat{\sigma}_i)$. "
        "The independent remainder is one-sided. The change remainder is two-sided. Since even the lower change "
        "is positive, the lower log endpoint uses the lower change divided by the upper independent coverage, then "
        "adds one and takes the base-two logarithm. The upper endpoint uses the opposite choices.",
        "**NUMERICAL** On the complete curves the direct difference of expectations and the weighted sum agree within "
        "the truncation allowances. The truncation bound is below one part per million of both sums on each such row.",
    ]
    return {"README.md": readme, "DETAILS.md": details}


# Fixed experimental inputs, source and section references, notation and timing
# observations. Arithmetic results and all numerical table rows are built above.
from page_inputs import FIXED


def page_errors(name, required, groups, lines):
    """Check results, fixed inputs and formulae, then reject unlisted numerals."""
    page = page_text((HERE / name).read_text(encoding="utf-8"))
    quotes = [line for block in QUOTES.findall(page) for line in block.splitlines()]
    errors = []
    for line in quotes:
        if line not in lines:
            errors.append(f"{name} quotes a line missing from the run\n  {line}")
    if name == "DETAILS.md":
        # These record lines carry the independent small experiment and the long-run checks.
        for tag in ("CHECKED intro r=2 exact ", "CHECKED intro child costs ",
                    "CHECKED intro at five histories ", "CHECKED note raw ",
                    "CHECKED note accepted and covered ", "CHECKED note product of marginals ",
                    "NUMERICAL intro exact partial sigma_i error ",
                    "CHECKED 128-24 orbit counts ", "CHECKED 192-24 orbit counts ",
                    "CHECKED 256-24 orbit counts "):
            if not any(line.startswith(tag) for line in quotes):
                errors.append(f"{name} is missing a record quotation beginning with {tag}")
    prose = QUOTES.sub("", page)
    for key, rows in groups.items():
        if (key == "overview") == (name == "README.md") and "\n".join(rows) not in prose:
            errors.append(f"{name} is missing the {key} table or its rows changed order.")
    available = Counter(prose.splitlines())
    for line in required:
        if not available[line]:
            errors.append(f"{name} is missing a result\n  {line}")
        else:
            available[line] -= 1
    for line in FIXED[name]:
        if not available[line]:
            errors.append(f"{name} is missing an input or formula\n  {line}")
        else:
            available[line] -= 1
    for line in available.elements():
        if re.search(r"\d", line):
            errors.append(f"{name} has an unlisted numerical statement\n  {line}")
    return errors, len(quotes)


def verify(lines, groups, facts, files):
    errors = []
    for name, expected in files.items():
        path = HERE / name
        saved = path.read_bytes().decode("utf-8") if path.exists() else ""
        if saved != expected:
            errors.append(f"{name} differs from this run.")
            errors.extend(difflib.unified_diff(saved.splitlines(), expected.splitlines(),
                                               name, "recomputed " + name, lineterm="", n=1))
    quoted = count = 0
    for name, required in figures(groups, facts).items():
        problems, n = page_errors(name, required, groups, lines)
        quoted += n
        count += len(required)
        errors.extend(problems)
    if errors:
        print("\n".join(errors))
        return 1
    print(f"{quoted} quoted lines and {count} result statements or rows match across README.md and DETAILS.md.")
    print("OK. The record and the page match the run.")
    return 0


def summary(records):
    """Keep exact accepted prefixes. Avoid repeating every derived fraction."""
    rows = []
    for rec in records:
        if rec["curve"] != "accepted comparisons":
            rows.append(rec)
            continue
        # Bounds with distinct endpoints are rounded outward. Equal endpoints
        # are stored once as exact fractions. Indices start at zero.
        fields = ("C_bounds", "H_bounds", "second_C_bounds", "second_H_bounds")
        out = {k:rec[k] for k in ("name","source","parameters","scheme","curve","tau",
                                   "status","through","positive_C","positive_H","routing")}
        out["through_H"] = rec.get("through_H",rec["through"])
        for key in fields:
            out[key] = [a if a == b else endpoints((F(a),F(b))) for a,b in rec[key]]
        rows.append(out)
    def encode(row):
        def field(key,value):
            return "    " + json.dumps(key) + ": " + json.dumps(value, ensure_ascii=False)
        return "  {\n" + ",\n".join(field(k,v) for k,v in row.items()) + "\n  }"
    return "[\n" + ",\n".join(map(encode,rows)) + "\n]\n"


def main():
    if sys.argv[1:] not in ([], ["--verify"], ["--summary"], ["--tables"]):
        sys.exit("usage: python3 -B check.py [--verify | --summary | --tables]")
    with localcontext() as ctx:
        ctx.prec = max(baseline.PRECISIONS)
        lines, records, groups, facts = experiment()
        files = {"selfcheck.out": "\n".join(lines) + "\n",
                 "summary.json": summary(records),
                 "tables.md": tables(records)}
        if "--verify" in sys.argv:
            return verify(lines, groups, facts, files)
        key = {"--summary": "summary.json", "--tables": "tables.md"}.get(sys.argv[-1], "selfcheck.out")
        sys.stdout.write(files[key])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (AssertionError, ValueError, IndexError, ArithmeticError, OSError) as exc:
        import traceback
        site = traceback.extract_tb(exc.__traceback__)[-1]
        sys.exit(f"Check failed in {Path(site.filename).name} at line {site.lineno}. {site.line} {exc}")
