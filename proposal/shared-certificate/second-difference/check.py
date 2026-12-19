"""Record and page check for this folder.

    python3 -B check.py             prints the record (selfcheck.out)
    python3 -B check.py --verify    reruns and compares with selfcheck.out, with each line quoted in README.md
                                    and with the results the page states, in the sentences that state them

The first part of the record is the output of coverage_curvature.py, the note's own script. The second part
adds checks the note does not need: unequal groups, the sign of the second difference, a host that balances
prefixes, a first-order shortcut and the crude bound. Standard library only. Assertions must be enabled.
"""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import contextlib
import importlib.util
import io
import re
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
out = []


def say(line):
    out.append(line)


# ---------- part one: the note's own script ----------

spec = importlib.util.spec_from_file_location("coverage_curvature", HERE / "coverage_curvature.py")
note = importlib.util.module_from_spec(spec)
spec.loader.exec_module(note)
captured = io.StringIO()
with contextlib.redirect_stdout(captured):
    note.main()
NOTE = captured.getvalue()
say("== coverage_curvature.py ==")
out.extend(NOTE.splitlines())
say("== further checks ==")


def grab(pattern, flags=0):
    found = re.search(pattern, NOTE, flags)
    assert found, pattern
    return found


# ---------- exact polynomials over the rationals ----------

def mul(a, b):
    res = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def power(a, n):
    res = [F(1)]
    for _ in range(n):
        res = mul(res, a)
    return res


def weights(d):
    """d(z) / (1 - z)^2 for a difference of two laws with the same mean. Exact, with a zero remainder."""
    assert sum(d) == 0 and sum(s * x for s, x in enumerate(d)) == 0
    full = [sum((r - s + 1) * d[s] for s in range(r + 1)) for r in range(len(d))]
    assert full[-1] == 0 and full[-2] == 0
    return full[:-2]


def second(C, r):
    return C[r + 2] - 2 * C[r + 1] + C[r]


def grouped(h, b, sizes):
    """The visit law at one address: independent groups whose members share a b-bit prefix."""
    p, q = F(1, 2 ** h), F(1, 2 ** (h - b))
    law_g, law_i = [F(1)], [F(1)]
    for c in sizes:
        inner = power([1 - q, q], c)
        one = [F(1, 2 ** b) * x for x in inner]
        one[0] += 1 - F(1, 2 ** b)
        law_g = mul(law_g, one)
        law_i = mul(law_i, power([1 - p, p], c))
    return law_g, law_i


# ---------- 1. unequal groups, and the sign for a single tree ----------

LAWS = [(4, 1, [2]), (5, 2, [3, 3]), (6, 3, [4, 2, 3]), (6, 2, [5, 1, 1]), (7, 4, [3, 3, 3, 2])]
CURVES = [(1, 2), (2, 3), (3, 2)]
cases = lowered = 0
for h, b, sizes in LAWS:
    law_g, law_i = grouped(h, b, sizes)
    d = [g - i for g, i in zip(law_g, law_i)]
    w = weights(d)
    assert all(x >= 0 for x in w)
    assert sum(w) == F(1, 4 ** h) * (2 ** b - 1) * sum(comb(c, 2) for c in sizes)
    for r, x in enumerate(w):                # the weight is a difference of positive parts
        assert x == sum(max(s - r - 1, 0) * y for s, y in enumerate(d))
    for a, k in CURVES:
        C = [(1 - (1 - F(1, 2 ** a)) ** r) ** k for r in range(len(law_g) + 2)]
        change = sum(g * c for g, c in zip(law_g, C)) - sum(i * c for i, c in zip(law_i, C))
        assert change == sum(x * second(C, r) for r, x in enumerate(w))
        cases += 1
    for a in (1, 2, 3):                      # one tree: a concave curve
        C = [1 - (1 - F(1, 2 ** a)) ** r for r in range(len(law_g) + 2)]
        change = sum(g * c for g, c in zip(law_g, C)) - sum(i * c for i, c in zip(law_i, C))
        assert change < 0 and all(second(C, r) < 0 for r in range(len(w)))
        lowered += 1
unequal = sum(len(set(sizes)) > 1 for h, b, sizes in LAWS)
say(f"UNEQUAL {len(LAWS)} grouped laws, {unequal} with groups of different sizes: weights nonnegative, equal to the "
    f"positive-part differences, summing to p^2 (2^b - 1) sum C(c_j, 2); the identity holds in {cases} cases "
    f"with FORS-type curves")
say(f"SIGN with one tree (k = 1) the curve is concave and grouping lowers the coverage in all {lowered} cases")

# ---------- 2. the guarded-sharing example at three histories ----------

TARGET = (2, 1, 0, 1)


def covered(histories):
    """Each of the three conditions must be supplied by some history."""
    first = any((o, x0) == TARGET[:2] for o, x0, x1, x2 in histories)
    mid = any((x0, x1) == TARGET[1:3] for o, x0, x1, x2 in histories)
    last = any((x1, x2) == TARGET[2:] for o, x0, x1, x2 in histories)
    return first and mid and last


def by_misses(q):
    """Ren and Yu, Eq. (7): inclusion and exclusion over the conditions that q uniform histories all miss."""
    return (1 - F(7, 8) ** q - 2 * F(3, 4) ** q + F(11, 16) ** q + F(21, 32) ** q + F(5, 8) ** q - F(9, 16) ** q)


routes = list(product(range(4), range(2), range(2), range(2)))
C1 = F(sum(covered([a]) for a in routes), len(routes))
C2 = F(sum(covered([a, b]) for a in routes for b in routes), len(routes) ** 2)
C3 = F(sum(covered([a, b, c]) for a in routes for b in routes for c in routes), len(routes) ** 3)
assert (C1, C2, C3) == (by_misses(1), by_misses(2), by_misses(3)) and (C1, C2) == (F(1, 32), F(89, 1024))
curve = [F(0), C1, C2, C3]
say(f"GUARDED C(3) {C3}, by enumeration and by the paper's Eq. (7) at 1, 2 and 3 histories; second difference "
    f"at r = 1: {second(curve, 1)}")

# ---------- 3. a host that sees prefixes only: negative weights ----------

law = [F(0)] * 5
for s1, s2, s3 in product(range(4), repeat=3):
    ones = sum(x >> 1 for x in (s1, s2, s3))
    prefixes = {3: (0, 1), 0: (0, 1), 2: (0,), 1: (1,)}[ones]      # minority prefix on a 2 to 1 split
    for pre in prefixes:
        for suf in range(2):
            hits = sum(x == 0 for x in (s1, s2, s3, pre * 2 + suf))
            law[hits] += F(1, 64) * F(1, len(prefixes)) * F(1, 2)
plain = power([F(3, 4), F(1, 4)], 4)
assert sum(law) == 1 and sum(r * x for r, x in enumerate(law)) == 1
balanced = weights([g - i for g, i in zip(law, plain)])
assert min(balanced) < 0
say(f"BALANCING HOST four addresses, three singles and a fourth on the minority prefix: weights "
    f"{[str(x) for x in balanced]}")

# ---------- 4. the draft parameters: first order, the sign, the crude bound ----------

getcontext().prec = 220
DEG = 60
H, B, GROUP, A, K = 45, 9, 20, 13, 10
GROUPS, REM = divmod(2 ** 40, GROUP)


def series_power(base, n):
    """base(z)^n modulo z^DEG, through the logarithm; base[0] is close to 1."""
    u = [x / base[0] for x in base] + [Dec(0)] * DEG
    log = [Dec(0)] * DEG
    for m in range(1, DEG):
        log[m] = (m * u[m] - sum(j * log[j] * u[m - j] for j in range(1, m))) / m
    log = [n * x for x in log]
    exp = [Dec(1)] + [Dec(0)] * (DEG - 1)
    for m in range(1, DEG):
        exp[m] = sum(j * log[j] * exp[m - j] for j in range(1, m + 1)) / m
    scale = base[0] ** n
    return [scale * x for x in exp]


def times(a, b):
    """a(z) b(z) modulo z^DEG."""
    return [sum(a[r - j] * b[j] for j in range(min(r, len(b) - 1) + 1)) for r in range(DEG)]


p, q = Dec(2) ** -H, Dec(2) ** -(H - B)


def one_group(c):
    law = [Dec(2) ** -B * comb(c, j) * q ** j * (1 - q) ** (c - j) for j in range(c + 1)]
    law[0] += 1 - Dec(2) ** -B
    return law


def one_plain(c):
    return [comb(c, j) * p ** j * (1 - p) ** (c - j) for j in range(c + 1)]


law_g = times(series_power(one_group(GROUP), GROUPS), one_group(REM))
law_i = times(series_power(one_plain(GROUP), GROUPS), one_plain(REM))


def fors(r):
    return (1 - (1 - Dec(2) ** -A) ** r) ** K


C = [fors(r) for r in range(DEG + 2)]
d = [g - i for g, i in zip(law_g, law_i)]
w = [sum((r - s + 1) * d[s] for s in range(r + 1)) for r in range(DEG - 2)]
terms = [x * second(C, r) for r, x in enumerate(w)]
total = sum(terms)
S = p * p * (2 ** B - 1) * (GROUPS * comb(GROUP, 2) + comb(REM, 2))
assert all(x > 0 for x in w)
assert abs(sum(w) / S - 1) < Dec(10) ** -40
# the same two quantities as the note's script prints, reached by another series
assert abs(total / Dec(grab(r"increase (\S+)").group(1)) - 1) < Dec(10) ** -11
assert abs(S / Dec(grab(r"sum of weights (\S+)").group(1)) - 1) < Dec(10) ** -11
say(f"CROSS the change {total:.9e} and the sum of the weights {S:.6e} agree with the note's script to 11 digits, "
    f"with the final group of {REM}")
say(f"SHARE first three terms {sum(terms[:3]) / total:.4f}, first four {sum(terms[:4]) / total:.4f}")
assert sum(terms[:3]) / total < Dec("0.99") < Dec("0.999") < sum(terms[:4]) / total
first = S * sum(law_i[r] * second(C, r) for r in range(DEG))
say(f"FIRST ORDER W(1) * E_i[second difference] {first:.9e} relative error {abs(first / total - 1):.2e}")
say("FIRST ORDER weight over W(1) * P_i(R = r), minus one, at r = 0, 1, 2, 3, 10, 40: "
    + " ".join(f"{w[r] / (S * law_i[r]) - 1:.1e}" for r in (0, 1, 2, 3, 10, 40)))
say(f"FIRST ORDER 2^b over the number of groups {Dec(2 ** B) / GROUPS:.2e}")
few = 2 ** B
fg, fi = series_power(one_group(GROUP), few), series_power(one_plain(GROUP), few)
fd = [g - i for g, i in zip(fg, fi)]
fw = [sum((r - s + 1) * fd[s] for s in range(r + 1)) for r in range(DEG - 2)]
fS = p * p * (2 ** B - 1) * few * comb(GROUP, 2)
ftotal = sum(x * second(C, r) for r, x in enumerate(fw))
ffirst = fS * sum(fi[r] * second(C, r) for r in range(DEG))
say(f"FIRST ORDER with few groups: the same shape with {few} groups gives weight over W(1) * P_i(R = r) "
    f"at r = 1, 2, 3: " + " ".join(f"{fw[r] / (fS * fi[r]):.2f}" for r in (1, 2, 3))
    + f"; the change is still met, relative error {abs(ffirst / ftotal - 1):.1e}")

# first order on a dense small law: the wrong sign
dense_g, dense_i = grouped(2, 1, [2, 2, 2])
dw = weights([g - i for g, i in zip(dense_g, dense_i)])
dC = [(1 - (1 - F(1, 2)) ** r) ** 3 for r in range(len(dense_g) + 2)]
true = sum(x * second(dC, r) for r, x in enumerate(dw))
order1 = sum(dw) * sum(dense_i[r] * second(dC, r) for r in range(len(dense_i)))   # every count of the law
assert true > 0 > order1
say(f"FIRST ORDER fails on a dense small law: h 2 b 1 three groups of 2, curve a 1 k 3: change {float(true):.3e}, "
    f"first order {float(order1):.3e}")

getcontext().prec = 60
scan = [fors(x + 2) - 2 * fors(x + 1) + fors(x) for x in range(0, 120001)]
last = max(x for x, v in enumerate(scan) if v > 0)
assert all(v > 0 for v in scan[:last + 1]) and all(v < 0 for v in scan[last + 1:])
bound = (S * max(abs(v) for v in scan)).quantize(Dec("1e-22"), rounding="ROUND_UP")
say(f"SIGN FORS a {A} k {K}: second difference positive up to r = {last} and negative from there to 120000")
say(f"BOUND W(1) * max|second difference| at most {bound:.2e} against the change {total:.2e}")
say("OK")


# ---------- the figures the page states, recomputed from the note's script ----------

def tex(value, digits):
    mantissa, exponent = f"{Dec(value):.{digits}E}".split("E")
    return f"{mantissa}\\times10^{{{int(exponent)}}}"


def figures():
    """Sentences and table rows the page must contain, each built from this run."""
    visits = [tuple(int(x) for x in row)
              for row in re.findall(r"need both, each sufficient, total = (\d+) (\d+) (\d+)", NOTE)]
    changes = [F(x) for x in re.findall(r"independent, grouped, difference = \S+ \S+ (\S+)", NOTE)]
    both, alone, pairs = visits[0]
    assert (both, alone, pairs) == (26, 1, 32 ** 2)
    step = changes[0] / F(both - alone, pairs)
    assert step == F(1, 16) and changes[1] == step * -F(1, 4) == -F(1, 64)
    need = [f"Out of $32^2={pairs}$ ordered pairs, {both} require both histories and one pair supplies the whole "
            f"route twice",
            f"The difference is ${both - alone}/{pairs}$",
            f"$d={step}$, so coverage increases by ${changes[0]}$",
            f"the corresponding difference is $-1/4$ and coverage decreases by ${-changes[1]}$"]
    total = visits[2][2]
    cover, prod, joint = (F(x) for x in grab(r"P\(accept and cover\) = (\S+) (\S+) (\S+)").groups())
    assert (cover, joint) == (F(43600, total), F(31312, total))
    assert prod / cover == F(80, 144) and 80 * 80 * 144 == total
    bound = F(grab(r"Theorem 1 upper bound = (\S+)").group(1))
    assert F(1, 2) * F(1, 6) + F(1, 4) == F(1, 3) and F(1, 3) ** 2 == bound
    need += ["There are 144 raw encodings and 80 accepted encodings",
             f"$80^2\\cdot144={total}$ ordered experiments",
             f"| Target covered, ignoring acceptance | $43600/{total}$ |",
             f"| Target accepted and covered | $31312/{total}$ |",
             f"| Product of marginal acceptance and marginal coverage | ${prod}$ |",
             f"| Published Theorem 1 upper bound at these toy parameters | ${bound}$ |",
             "Here $q_0=2$ and $\\beta=\\tfrac12\\cdot\\tfrac16+\\tfrac14=\\tfrac13$"]
    cover_a, cover_b = grab(r"Coverage = (\S+) and (\S+)").groups()
    need.append(f"with probability ${cover_a}$ under A and ${cover_b}$ under B")
    need.append("It checks " + grab(r"checks passed = (\d+)").group(1) + " small routing configurations")
    size, rem = (int(x) for x in grab(r"Fixed groups of (\d+) and one final group of (\d+)").groups())
    assert (size, rem) == (GROUP, REM)
    need.append(f"with $N=2^{{40}}$, $h={H}$, $b={B}$, groups of {size} and one final group of {rem}")
    need.append(f"C(r)=\\big[1-(1-2^{{-{A}}})^r\\big]^{{{K}}}")
    plain_bits = grab(r"independent\s+probability \S+\s+-log2 (\S+)").group(1)
    group_bits = grab(r"grouped\s+probability \S+\s+-log2 (\S+)").group(1)
    need.append(f"$-\\log_2\\sigma_i\\approx{plain_bits}$ and $-\\log_2\\sigma_g\\approx{group_bits}$")
    need.append("approximately $" + tex(grab(r"increase (\S+)").group(1), 12) + "$")
    for r in range(5):
        weight, diff, share = grab(rf"^\s+{r}\s+(\S+)\s+(\S+)\s+(\S+)%", re.M).groups()
        need.append(f"| {r} | {weight.lower()} | {diff.lower()} | {Dec(share):.4f}% |")
    combined = Dec(grab(r"combined (\S+)%").group(1))
    need.append(f"explain approximately {combined:.4f}% of the **change**")
    cut = int(grab(r"omitted r >= (\d+)").group(1))
    need.append(f"through $r={cut - 1}$")
    need.append(f"At $m={cut},x=512$ this evaluates to about $" + tex(grab(r"\(numerical\) (\S+)").group(1), 2) + "$")
    return need


def main():
    text = "\n".join(out) + "\n"
    if "--verify" not in sys.argv:
        sys.stdout.write(text)
        return 0
    errors = []
    if (HERE / "selfcheck.out").read_text(encoding="utf-8") != text:
        errors.append("selfcheck.out differs from this run")
    page = (HERE / "README.md").read_text(encoding="utf-8")
    quoted = [line for block in re.findall(r"```text\n(.*?)```", page, flags=re.S) for line in block.splitlines()]
    if not quoted:
        errors.append("the page quotes no line of the record")
    for line in quoted:
        if line not in out:
            errors.append(f"the page quotes a line this run did not print:\n  {line}")
    stated = figures()
    for figure in stated:
        if figure not in page:
            errors.append(f"the page does not state a result of this run:\n  {figure}")
    if f"and {len(stated)} results of" not in page:
        errors.append(f"the page does not say that {len(stated)} results are compared")
    if errors:
        print("\n".join(errors))
        print("FAILED")
        return 1
    print(f"selfcheck.out matches this run; {len(quoted)} quoted lines and {len(stated)} results match.")
    print("OK. The record and the page match the run.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
