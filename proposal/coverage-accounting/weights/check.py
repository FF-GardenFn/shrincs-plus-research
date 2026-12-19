"""Print the record, or rerun the checks and compare the record and both pages."""

import argparse
import difflib
from fractions import Fraction
from math import lcm
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
sys.dont_write_bytecode = True

import examples
import small

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from page_markup import page_text

HERE = Path(__file__).resolve().parent
MAX_N, MAX_H = 8, 4
WORKED = ((3, 1), 2, 1)
DENSE = ((2, 2, 2), 2, 1, 1, 3)
SELECTED = (0, 1, 2, 3, 10, 40)


def strict_upper(value):
    """Choose a short decimal above a positive rational, checking the inequality exactly."""
    assert 0 < value < 1
    scale = 10 ** (2 - examples.decimal(value).adjusted())
    upper = Fraction(value.numerator * scale // value.denominator + 1, scale)
    printed = f"{examples.decimal(upper):.2e}"
    assert value < Fraction(printed) == upper
    return printed


def tex(number):
    mantissa, exponent = number.split("e")
    return rf"{mantissa}\times10^{{{int(exponent)}}}"


def draft_row(r, values):
    keys = ("deviation", "first", "gap", "residual", "epsilon")
    return f"| {r} | " + " | ".join(f"{values[key, r]:.10e}" for key in keys) + " |"


def vector(probabilities):
    """Give a common denominator to a probability or weight vector."""
    denominator = lcm(*(f.denominator for f in probabilities))
    numerators = [str(int(f * denominator)) for f in probabilities]
    return "(" + ",".join(numerators) + f")/{denominator}"


def worked_sentences(result):
    sizes, h, b = WORKED
    p, q, d, zero, u, v, law, mass, weights = result
    scale = 1 / (p * (q - p))
    denominator = lcm(*(f.denominator for f in d))
    intercept, slope = (f * denominator for f in d)
    return [
        f"Take groups of sizes ${sizes[0]},{sizes[1]}$ with $h={h}$ and $b={b}$.",
        f"Then $p={p}$, $q={q}$, $D_1=(1+P+Q)/{scale}=({intercept}+{slope}z)/{denominator}$ and $D_2={zero}$.",
        "The pairs $(1,2),(1,3),(2,3)$ give generating functions $1,P,Q$, respectively.",
        rf"Averaging gives $\Pr[U_1=1]={u}$.",
        rf"The singleton gives $\Pr[V_1=1]={v}$.",
        f"Thus $U_1+V_1$ has probabilities ${vector(law)}$ at counts $0,1,2$.",
        f"Multiplying by $M={mass}$ gives weights ${vector(weights)}$.",
    ]


def figures(values, absolute, relative, worked, dense_full):
    """All data sentences and rows outside the quoted record, by page."""
    N, h, b, c = examples.DRAFT
    n, rem = divmod(N, c)
    a, k = examples.A, examples.K
    m, x = examples.CUTOFF, examples.X
    bits = N.bit_length() - 1
    assert N == 2 ** bits
    low, high = examples.PRECISIONS
    few, remainder = divmod(examples.FEW[0], c)
    assert examples.FEW[1:] == examples.DRAFT[1:] and not remainder
    sizes, dh, db, da, dk = DENSE
    assert len(set(sizes)) == 1
    # Use the exact fraction to check the four significant figures as well.
    dense_decimal = f"{examples.decimal(dense_full):.3e}"
    assert abs(dense_full - Fraction(dense_decimal)) < Fraction(1, 2 * 10 ** 6)
    params = rf"$N=2^{{{bits}}}$, $h={h}$ and $b={b}$"
    mean = Fraction(N, 2 ** h)
    general, monotone = small.difference_caps()
    totals = ("mass", "delta", "approx", "lhs", "relative", "rhs")
    readme = worked_sentences(worked) + [
        f"For a curve in $[0,1]$ take $L_*={general}$, or $L_*={monotone}$ if it is nondecreasing.",
        f"Use {params}, with {n:,} groups of {c} and one of {rem}.",
        rf"The mean is $\lambda={mean}$.",
        f"Draw the target and each disclosure independently, using $k={k}$ independent coordinates "
        f"uniform on $2^a$ values with $a={a}$.",
        rf"This gives $C(r)=[1-(1-2^{{-{a}}})^r]^{{{k}}}$.",
        f"Take $m={m}$ and $x={x}$.",
        rf"The [rational bounds](PROOFS.md#rational-bounds) give absolute error below ${tex(absolute)}$ "
        rf"and error relative to $|\delta|$ below ${tex(relative)}$.",
        f"At {low} and {high} decimal digits the following values agree after rounding.",
        f"The [record](selfcheck.out) gives every ratio through $r={m - 1}$.",
        r"| $r$ | $\rho_r-1$ | $T_r$ | Residual | $\eta_r$ | $\varepsilon_r$ |",
        *[draft_row(r, values) for r in SELECTED],
        r"| **$M$** | **$\delta$** | **$\widehat\delta$** | **Absolute error** | **Relative error** | **Error bound** |",
        "| " + " | ".join(f"{values[key]:.12e}" for key in totals) + " |",
        f"With {few} full groups and no remainder, $B/n={Fraction(2 ** b, few)}$.",
        f"In the dense case $h={dh}$, $b={db}$, $n={len(sizes)}$, $c={sizes[0]}$, $a={da}$ and $k={dk}$.",
        rf"The full approximation is about ${tex(dense_decimal)}$ and has the wrong sign.",
        "Use Python 3.9 or later with assertions enabled, the standard library and [routing.py](../routing.py).",
        "Run `python3 -B check.py` to print the record.",
        "Run `python3 -B check.py --verify` to compare the record and both pages with a fresh run.",
    ]
    proofs = [
        f"For a curve in $[0,1]$, first differences lie in $[-1,1]$, so $L_*={general}$ suffices.",
        f"For a nondecreasing curve they lie in $[0,1]$, giving $L_*={monotone}$.",
        f"The draft has {params}.",
        f"Dividing by the group size gives {n:,} groups of {c} and a remainder of {rem}.",
        rf"Here $\lambda={mean}$.",
        f"We use $m={m}$ and $x={x}$.",
        rf"The draft uses $a={a}$ and $\kappa={k}$.",
        f"The first computation takes coefficients from [routing.py](../routing.py) at {low} decimal digits.",
        f"The second uses repeated squaring of truncated polynomials at {high} digits.",
        rf"The tests cover every integer partition for $0\le N\le{MAX_N}$, $0\le h\le{MAX_H}$ and $0\le b\le h$.",
    ]
    return {"README.md": readme, "PROOFS.md": proofs}


def run():
    total, positive, distinct, applicable = small.exhaustive(MAX_N, MAX_H)
    worked = small.worked_example(*WORKED)
    sizes, h, _ = WORKED
    examples.full_prefix(sizes, h, *small.enumerate_routes(sizes, h, h))
    dense, full = small.dense(*DENSE)
    values, points, absolute, relative = examples.draft()
    few = examples.few()
    ab, rel = strict_upper(absolute), strict_upper(relative)
    end = len(points) - 1
    lo, hi = examples.PRECISIONS
    lines = [
        f"Exact cases = {total}, positive mass = {positive}, unequal sizes = {distinct}",
        f"Exact ratio bounds checked at {applicable} counts with theta < 1",
        "Both orders give W and, for positive mass, the mixture gives W/M.",
        "The first-difference sum matches the change after adding one certain visit.",
        "Enumeration agrees with the visit laws, marked-pair law and binary coverage curve.",
        "The coverage bound holds for FORS, concave and alternating curves.",
        f"Worked example   probabilities = {vector(worked[6])}   weights = {vector(worked[8])}",
        f"Draft   r = 0..3   epsilon < {strict_upper(max(pt.epsilon for pt in points[:4]))}",
        f"Draft   r = 0..{end}  theta < {strict_upper(max(pt.theta for pt in points))}"
        f"   epsilon < {strict_upper(max(pt.epsilon for pt in points))}"
        f"   eta < {strict_upper(max(pt.residual for pt in points))}",
        f"Draft   absolute error < {ab}   relative error < {rel}   (rational bounds)",
        f"Decimal comparisons at {lo} and {hi} digits agree to relative tolerance {examples.TOLERANCE:e}.",
        "Draft   r   rho   rho-1   T   abs(rho-1-T)   eta   epsilon",
    ]
    for r in range(len(points)):
        lines.append(f"Draft  {r:2d}  {values['rho', r]:.19f}  " + "  ".join(
            f"{values[key, r]:.12e}" for key in ("deviation", "first", "gap", "residual", "epsilon")))
    lines += [
        f"Draft   M = {values['mass']:.12e}",
        f"Draft   change = {values['delta']:.12e}   approximation = {values['approx']:.12e}",
        f"Draft   left = {values['lhs']:.12e}   right = {values['rhs']:.12e}",
        f"Draft   head = {values['head']:.12e}   tail bound = {values['tail']:.12e}",
        f"Draft   relative error = {values['relative']:.12e}",
        "Few     r   rho   rho-1   T",
    ]
    for r in range(1, 4):
        lines.append(f"Few     {r}   {few['rho', r]:.10f}   {few['deviation', r]:.10f}   {few['first', r]:.10f}")
    lines += [
        f"Few     change = {few['delta']:.12e}   approximation = {few['approx']:.12e}",
        f"Few     relative error = {few['relative']:.12e}",
        f"Dense   change = {dense}",
        f"Dense   full approximation = {full}",
    ]
    return lines, figures(values, ab, rel, worked, full)


def compare_page(filename, statements, lines, errors):
    """Check each quoted line and locate each computed sentence once."""
    page = page_text((HERE / filename).read_text(encoding="utf-8"))
    fences = re.compile(r"^```text[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)
    blocks = fences.findall(page)
    quoted = [line for block in blocks for line in block.splitlines()]
    if not quoted or len(blocks) != page.count("```text"):
        errors.append(f"Missing or unclosed text block in {filename}")
    for line in quoted:
        if line not in lines:
            errors.append(f"Line quoted in {filename} is absent from the run:\n  {line}")
    # A deleted quote must not silently reduce the coverage of the comparison.
    if filename == "README.md":
        expected = [line for line in lines if line.startswith(("Few ", "Dense "))]
    else:
        # The detailed ratio table stays in the record. Selected rows are
        # checked separately against the rounded table on the main page.
        expected = [line for line in lines if not line.startswith(("Few ", "Dense "))
                    and not re.match(r"Draft\s+(?:\d+\s|r\s+rho)", line)]
    for line in expected:
        if line not in quoted:
            errors.append(f"Missing record line in {filename}:\n  {line}")

    prose = re.sub(r"^\d+\. ", "", fences.sub("", page), flags=re.M)
    prose = " ".join(prose.split())
    for sentence in statements:
        if sentence not in prose:
            errors.append(f"Missing sentence or row in {filename}:\n  {sentence}")
        prose = prose.replace(sentence, " ", 1)
    # Single digits in symbolic mathematics, such as the order of a difference,
    # are not measurements. Reject unlisted prose numbers and numerical data in math.
    nonmath = re.sub(r"\$\$.*?\$\$|\$[^$]*\$", " ", prose)
    extra = re.search(r".{0,30}\d.{0,30}", nonmath) or re.search(r".{0,30}\d[.]?\d.{0,30}", prose)
    if extra:
        errors.append(f"Number outside the list of checked statements in {filename}:\n  {extra.group()}")
    return f"{filename} ({len(quoted)} quoted lines, {len(statements)} sentences or rows)"


def verify(lines, pages):
    errors = []
    record = (HERE / "selfcheck.out").read_text(encoding="utf-8")
    fresh = "\n".join(lines) + "\n"
    if record != fresh:
        errors.append("".join(difflib.unified_diff(record.splitlines(True), fresh.splitlines(True),
                                                   fromfile="selfcheck.out", tofile="run", n=1)))
    checked = [compare_page(name, figures, lines, errors) for name, figures in pages.items()]
    if errors:
        print("\n".join(errors))
        return 1
    print("Matched selfcheck.out, " + " and ".join(checked) + ".")
    print("OK. The record and the page match the run.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="compare selfcheck.out, README.md and PROOFS.md")
    args = parser.parse_args()
    lines, pages = run()
    if args.verify:
        try:
            return verify(lines, pages)
        except (OSError, UnicodeError) as exc:
            print(exc)
            return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
