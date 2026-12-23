#!/usr/bin/env python3
"""Reprice a one-input Bitcoin sweep using the three local data files."""

import argparse
import csv
import json
import sys
from dataclasses import dataclass
from datetime import date, datetime, timedelta, timezone
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import ceil
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
SAT = 100_000_000
BP = 10_000                         # basis points in one whole
BENCHMARK, FEE_BP = 100_000, 100
BUDGET = BENCHMARK * FEE_BP // BP
DAYS_FRACTION = F(9, 10)
RECENT_DAYS = 31
EXAMPLE = 1_500
SIZES = (5777, 5131, 3000, 2000, 1500, 1471, 548)
SHARE_SIZES = (5777, 5131, 3000, 1500, 548)

# Single input and destination. Lengths here are bytes, before weighting.
SCALE, BLOCK, RESERVE = 4, 4_000_000, 4_000
USABLE = BLOCK - RESERVE
STRIPPED = 4 + 1 + 41 + 1 + 43 + 4
TYPED_KEY = 1 + 48
SCRIPT = 1 + TYPED_KEY + 1
CONTROL = 1 + 32
KEY_PATH_SIG = 64                   # default sighash, no extra sighash byte
MIN_SIG, MAX_SIG = 0xFD, (1 << 16) - 1  # CompactSize marker plus two bytes
SCAN_END = 6000
CEILING_TOLERANCE = 5               # bytes for the two approximate weekly limits


def length_bytes(size):
    """CompactSize width for the fields in this model."""
    if not 0 <= size <= MAX_SIG:
        raise ValueError("Field outside the supported length range")
    return 1 if size < MIN_SIG else 1 + 2


def overhead(size, other_items):
    """Weight components excluding the signature payload, for one input."""
    return (STRIPPED * SCALE, 1 + 1, length_bytes(1 + len(other_items)), length_bytes(size),
            *(length_bytes(n) + n for n in other_items))


COMPONENTS = overhead(MIN_SIG, (SCRIPT, CONTROL))
FIXED = sum(COMPONENTS)

# The archive and the individual block record both give this Unix timestamp.
# The aggregate files omit timestamps. Only the UTC conversion is tested here.
SNAPSHOT_TIME = 1_796_525_432

# Scenario inputs quoted in the note, absent from the two daily tables.
YEARLY = (("2024", F("10.50")), ("2025", F("2.03")),
          ("2026 through 21 December", F("1.10")))


def up(x, y):
    """Ceiling division, also for negative x and rational operands."""
    return -(-x // y)


def decimal(x, places):
    """Round a nonnegative rational to nearest, ties up, for display only."""
    x = F(x)
    if x < 0:
        raise ValueError("Negative display quantity")
    scale = 10 ** places
    q, r = divmod(x.numerator * scale, x.denominator)
    whole, part = divmod(q + (2 * r >= x.denominator), scale)
    return f"{whole:,}.{part:0{places}d}" if places else f"{whole:,}"


def percent(part, total, places=2):
    return decimal(F(100 * part, total), places) + "%"


def median_fee_share(fee, maximum_median):
    """Floor to basis points. An exact multiple cannot support a strict bound."""
    bp, remainder = divmod(fee * BP, maximum_median)
    comparison = "more than" if remainder else "at least"
    return f"{comparison} {percent(bp, BP)}"


def btc(sats, places=4):
    return decimal(F(sats, SAT), places)


def rank(n):
    return ceil(DAYS_FRACTION * n)


def threshold(fee, bp=FEE_BP):
    return up(BP * fee, bp)


def affordable(amount, rate, bp=FEE_BP):
    return (amount * bp // BP) // rate


def dimensions(size, *, key_path=False):
    weight = sum(overhead(size, () if key_path else (SCRIPT, CONTROL))) + size
    return weight, up(weight, SCALE), USABLE // weight


def wallet_fee(vbytes, rate):
    return ceil(vbytes * rate)


def equal_fee(fit, fees):
    return up(fees, fit)


def wallet_limit(rate):
    return SCALE * (BUDGET // rate) - FIXED


def revenue_limit(fees):
    return USABLE // up(fees, BUDGET) - FIXED


def in_range(limit):
    return "None in range" if limit < MIN_SIG else min(limit, MAX_SIG)


class Bounds(NamedTuple):
    fewest: int
    most: int
    least_sats: int
    most_sats: int


@dataclass(frozen=True)
class Band:
    lo: int
    hi: int
    count: int
    sats: int
    name: str = ""

    def bounds(self, t):
        """Pointwise extrema over integer allocations, inclusive at both ends."""
        lo, hi, n, m = self.lo, self.hi, self.count, self.sats
        if t <= lo:
            return Bounds(n, n, m, m)
        if t > hi:
            return Bounds(0, 0, 0, 0)
        few = max(0, up(m - n * (t - 1), hi - t + 1))
        many = min(n, (m - n * lo) // (t - lo))
        return Bounds(few, many, max(few * t, m - (n - few) * (t - 1)),
                      min(many * hi, m - (n - many) * lo))


class Snapshot:
    def __init__(self):
        raw = json.loads((DATA / "bands.json").read_text(encoding="utf-8"))
        self.height = raw["height"]
        self.bands = [Band(**row) for row in raw["bands"]]
        end = -1
        for b in self.bands:
            if not (all(type(x) is int for x in (b.lo, b.hi, b.count, b.sats))
                    and end + 1 == b.lo <= b.hi and b.count >= 0
                    and b.lo * b.count <= b.sats <= b.hi * b.count):
                raise ValueError(f"Invalid amount band {b.name}")
            end = b.hi
        self.count = sum(b.count for b in self.bands)
        self.sats = sum(b.sats for b in self.bands)

    def containing(self, t):
        return next(b for b in self.bands if b.lo <= t <= b.hi)

    def bounds(self, t):
        return Bounds(*map(sum, zip(*(b.bounds(t) for b in self.bands))))

    def last_threshold(self, target, possible=False):
        """Binary search with a passing left end and failing right end."""
        left, right = 0, self.bands[-1].hi + 1
        while left + 1 < right:
            mid = (left + right) // 2
            b = self.bounds(mid)
            if (b.most if possible else b.fewest) >= target:
                left = mid
            else:
                right = mid
        return left


def guaranteed_sizes(snap, rate):
    """Invert the nonincreasing lower count bound before rounding any shares."""
    count = snap.bounds(BENCHMARK).fewest

    def last_size(target):
        amount = snap.last_threshold(target)
        return SCALE * affordable(amount, rate) - FIXED

    # The first size guaranteeing exactly count is just beyond the last
    # size guaranteeing at least one more output. Both use a three-byte length.
    first, last = last_size(count + 1) + 1, last_size(count)
    if not MIN_SIG <= first <= last <= MAX_SIG:
        raise ArithmeticError("Expected a nonempty interval in the three-byte length range")
    return first, last


class Price(NamedTuple):
    rate: F                         # sat/vB
    fees: F                         # sats/block


def rows(filename):
    with (DATA / filename).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def unit(cells):
    """Recover the resolution from the original text, including trailing zeros."""
    places = {len(x.partition(".")[2]) for x in cells}
    if len(places) != 1:
        raise ValueError("Inconsistent decimal places in daily data")
    return F(1, 10 ** places.pop())


class Sample:
    def __init__(self):
        daily, blocks = rows("daily.csv"), rows("blocks_daily.csv")
        self.dates = [date.fromisoformat(row["date"]) for row in daily]
        if (not self.dates or self.dates != [date.fromisoformat(r["date"]) for r in blocks]
                or any(b - a != timedelta(days=1) for a, b in zip(self.dates, self.dates[1:]))):
            raise ValueError("Expected identical consecutive UTC dates in both CSV files")
        self.n = len(self.dates)
        if self.n != 60:
            raise ValueError(f"Expected 60 daily pairs, found {self.n}")
        self.k = rank(self.n)
        self.rate_step = unit(row[key] for row in daily
                              for key in ("median_sat_per_vb", "p10_sat_per_vb"))
        self.fee_step = unit(row["fees_btc_per_block"] for row in daily)
        self.prices = [Price(F(r["median_sat_per_vb"]), F(r["fees_btc_per_block"]) * SAT)
                       for r in daily]
        if any(p.fees.denominator != 1 for p in self.prices):
            raise ValueError("Displayed BTC fees must convert to whole sats")
        self.p10 = [F(r["p10_sat_per_vb"]) for r in daily]
        self.rebuilt = []
        self.block_count = 0
        for row in blocks:
            n = int(row["blocks"])
            if n <= 0:
                raise ValueError("A daily block count must be positive")
            self.block_count += n
            self.rebuilt.append(Price(F(int(row["sum_median_sat_per_vb"]), n),
                                      F(int(row["sum_fees_sats"]), n)))
        self.reference = ranked(self.prices, self.k)
        self.recent = self.prices[-RECENT_DAYS:]


def ranked(prices, k):
    """Rank the two columns separately. Their dates can differ."""
    return Price(sorted(p.rate for p in prices)[k - 1], sorted(p.fees for p in prices)[k - 1])


def passes(size, prices):
    _, v, fit = dimensions(size)
    wallet = revenue = both = 0
    for p in prices:
        a = wallet_fee(v, p.rate) <= BUDGET
        b = equal_fee(fit, p.fees) <= BUDGET
        wallet += a
        revenue += b
        both += a and b
    return wallet, revenue, both


def enumerate_bounds():
    """Group actual extrema by sum and threshold, then visit every feasible key."""
    cases = 0
    for n in range(1, 7):
        for lo in range(4):
            for hi in range(lo, lo + 6):
                observed = {}
                for xs in combinations_with_replacement(range(lo, hi + 1), n):
                    m = sum(xs)
                    for t in range(lo + 1, hi + 1):
                        passing = [x for x in xs if x >= t]
                        k, value = len(passing), sum(passing)
                        a, b, c, d = observed.get((m, t), (k, k, value, value))
                        observed[m, t] = (min(a, k), max(b, k), min(c, value), max(d, value))
                for m in range(n * lo, n * hi + 1):
                    band = Band(lo, hi, n, m)
                    for t in range(lo + 1, hi + 1):
                        actual, predicted = observed[m, t], band.bounds(t)
                        if actual != predicted:
                            raise ArithmeticError(f"{band}, T={t}, enumerated {actual}, formula {predicted}")
                        cases += 1
    print("For each (n, L, U, M, T), round the lower count up and the upper count down.")
    print("Clamp counts to [0, n]. Passing sums are exact integers. Both amount limits are inclusive.")
    print(f"All four bounds agree in {cases:,} cases.")


def scan(sample):
    """Compute both fees for every date and size. Check their inverses and order."""
    previous = [(0, 0)] * sample.n
    limits = [(wallet_limit(p.rate), revenue_limit(p.fees)) for p in sample.prices]
    results = []
    pairs = 0
    for size in range(MIN_SIG, SCAN_END + 1):
        w, v, fit = dimensions(size)
        if not (SCALE * (v - 1) < w <= SCALE * v and fit * w <= USABLE < (fit + 1) * w):
            raise ArithmeticError(f"Size or packing failed at {size} bytes")
        wallet = revenue = 0
        for i, p in enumerate(sample.prices):
            a, b = wallet_fee(v, p.rate), equal_fee(fit, p.fees)
            last_a, last_b = previous[i]
            cap_a, cap_b = limits[i]
            if not (last_a <= a and last_b <= b
                    and (a <= BUDGET) == (size <= cap_a)
                    and (b <= BUDGET) == (size <= cap_b)
                    and a - 1 < v * p.rate <= a and (b - 1) * fit < p.fees <= b * fit):
                raise ArithmeticError(f"Fee check failed at {size} bytes on {sample.dates[i]}")
            previous[i] = a, b
            wallet += a <= BUDGET
            revenue += b <= BUDGET
            pairs += 1
        results.append((size, v, fit, wallet, revenue))
    with (ROOT / "scan.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("signature_bytes", "virtual_bytes", "sweeps_per_block",
                         "wallet_days", "equal_revenue_days"))
        writer.writerows(results)
    print(f"Round weight / {SCALE} up to vB and {USABLE:,} WU / weight down to whole sweeps.")
    print(f"Round both fees up to sats. Count fees ≤ {BUDGET:,} sats, including equality.")
    print("Check both fees increase or stay level. For the inverse checks, round required "
          "sweeps up and affordable vB and weight down.")
    print(f"Wrote scan.csv for {len(results):,} sizes × {sample.n} dates = {pairs:,} combinations.")


TITLE = "How small does a Bitcoin signature need to be?"
SNAPSHOT = "What the snapshot tells us"
SPEND = "The spend we priced"
PRICES = "Two different prices for the same transaction"
COVERAGE = "How much of the output set passes?"
QUARTER = "What would it take to cover a quarter of outputs?"
MEDIAN = "Why the median output changes the argument"
PREFERENCES = "How dependent is the answer on our preferences?"
WINDOW = "A different window"
DESIGN = "What should we optimize?"
APPENDIX = "Technical appendix"
BANDS = "A. Bounds from an amount band"
HISTORY = "B. Reproducing the historical comparison"
SOURCES = "Sources and version"

ROUNDING = (
    "Use the displayed decimals as exact fractions. Give each UTC date one vote. "
    "For the block check, divide each sum by that day's block count without rounding.",
    "Sort each price series separately. Use the one-based rank obtained by rounding "
    "the required fraction of dates up. For a joint test, pair prices by date first.",
    "Round weight divided by four up to vB. Divide available weight by the original "
    "weight and round down for block capacity. Round each fee up to a satoshi. "
    "Equality passes.",
    "Round required counts, sweeps and gross inputs up. For b basis points the input is "
    "ceil(10,000 × fee / b). Round a spending allowance down to sats, then affordable "
    "vB down. For a weight ceiling, round down before subtracting fixed weight.",
    "Band endpoints are inclusive. Round the minimum passing count up and the maximum "
    "down, limiting both to the band population. Use integer sums at those counts. "
    "Round the median band's surplus per required output down.",
    "For fees as a share of the median, round down to 0.01 percentage point and "
    "check for a positive remainder before reporting a strict lower bound. "
    "Round other displayed decimals to the nearest unit shown, with ties up. "
    "For coverage ranges use 0.01 percentage point by count and 0.001 by value. "
    "Use unrounded totals and means in all later calculations. "
    "Test the two half-step rates separately.",
    f"Compare the two approximate seven-day ceilings with the exact integer limits "
    f"using a tolerance of {CEILING_TOLERANCE} bytes in either direction."
)


def display(value):
    return f"{value:,}" if isinstance(value, int) else str(value)


class Report:
    """Record a figure at the point where its value enters the Markdown."""

    def __init__(self):
        self.lines = []
        self.actual = {}
        self.tables = 0

    def paragraph(self, text):
        self.lines.extend([text, ""])

    def heading(self, section, level=2):
        self.section = section
        self.paragraph("#" * level + " " + section)

    def table(self, caption, header, body):
        self.tables += 1
        self.paragraph(f"**Table {self.tables} in the note** · {caption}")

        def row(cells):
            if len(cells) != len(header):
                raise ValueError(f"Wrong number of cells in table {self.tables}")
            self.lines.append("| " + " | ".join(map(str, cells)) + " |")

        row(header)
        row(["---"] + ["---:"] * (len(header) - 1))
        for cells in body:
            row(cells)
        self.lines.append("")

    def figure(self, label, value):
        key = self.section, label
        if key in self.actual:
            raise ValueError(f"Duplicate calculation {key}")
        self.actual[key] = value
        return display(value)

    def interval(self, label, low, high, total, places=2):
        a = self.figure(label + " low", percent(low, total, places))
        b = self.figure(label + " high", percent(high, total, places))
        return a[:-1] + "–" + b

    def shares(self, label, bounds, snap):
        return (self.interval(label + " outputs", bounds.fewest, bounds.most, snap.count),
                self.interval(label + " value", bounds.least_sats, bounds.most_sats, snap.sats, 3))

    def markdown(self):
        return "\n".join(self.lines) + f"\n{self.tables} tables and {len(self.actual)} figures.\n"


def opening(r, snap, days):
    r.heading(TITLE, 1)
    f = r.figure
    _, v, _ = dimensions(EXAMPLE)
    cutoff = threshold(wallet_fee(v, days.reference.rate))
    outputs, value = r.shares("Headline", snap.bounds(cutoff), snap)
    r.paragraph(f"At {EXAMPLE:,} signature bytes and a 1% fee cap, the wallet test on at least "
                f"{f('Required days', days.k)} of {f('Sample days', days.n)} days covers "
                f"**{outputs} of outputs** and **{value} of their value**.")
    r.paragraph(f"The {BENCHMARK:,}-sat example allows {f('Budget (sats)', BUDGET)} sats.")


def snapshot_section(r, snap):
    r.heading(SNAPSHOT)
    f = r.figure
    stamp = datetime.fromtimestamp(SNAPSHOT_TIME, timezone.utc)
    height = f("Block height", snap.height)
    r.paragraph(f"Block {height} · {f('UTC date', stamp.date().isoformat())} "
                f"{f('UTC time', stamp.time().isoformat())} UTC · {f('Bands', len(snap.bands))} "
                f"bands · {f('Outputs', snap.count)} outputs · {f('Total BTC', btc(snap.sats, 8))} BTC.")
    body = []
    for t in (1_000, 10_000, 100_000, 1_000_000):
        b = snap.bounds(t)
        if b.fewest != b.most or b.least_sats != b.most_sats:
            raise ValueError(f"Expected an exact band boundary at {t}")
        label = f"{t:,} sats"
        body.append((label, f(label + " count", b.fewest),
                     f(label + " outputs", percent(b.fewest, snap.count)),
                     f(label + " value", percent(b.least_sats, snap.sats, 4))))
    r.table(f"Amount thresholds at block {height}",
            ("Minimum", "Outputs", "Share by count", "Share by BTC"), body)
    at = snap.bounds(BENCHMARK)
    below = snap.count - at.fewest
    comparison = "more than" if 4 * below > 3 * snap.count else "at most"
    r.paragraph(f"Below {BENCHMARK:,} sats, {f('Below benchmark', below)} outputs hold "
                f"{f('Below benchmark BTC', btc(snap.sats - at.least_sats, 8))} BTC. "
                f"That is {f('Compared with 75% below', comparison)} three quarters of the outputs. "
                f"The count includes {snap.containing(0).count:,} outputs worth zero.")


def spend_section(r):
    r.heading(SPEND)
    f = r.figure
    r.paragraph("The model spends one input to one P2MR destination. It uses a depth-one path, "
                "a default sighash, one signature, no change and no annex. "
                "Signature sizes are scenarios. The quoted stateful range is 548–4,615 B "
                "and the stateless example uses 5,777 B.")
    r.paragraph(f"Stripped bytes = 4 + 1 + 41 + 1 + 43 + 4 = {f('Stripped bytes', STRIPPED)}. "
                f"The 48-byte key and prefix occupy {f('Typed key bytes', TYPED_KEY)} bytes. "
                f"Two instructions bring the script to {f('Script bytes', SCRIPT)} bytes. "
                f"One header byte and a 32-byte sibling give {f('Control bytes', CONTROL)} control bytes.")
    labels = ("Stripped WU", "Marker and flag WU", "Item count WU", "Length WU",
              "Script field WU", "Control field WU")
    parts = [f(label, value) for label, value in zip(labels, COMPONENTS)]
    fixed = f("Fixed WU", FIXED)
    r.table("Weight of a sweep with an S-byte signature", ("Field", "WU"),
            [(f"Stripped transaction ({STRIPPED} × {SCALE})", parts[0]),
             ("Witness marker and flag", parts[1]), ("Item counter", parts[2]),
             ("Signature length prefix", parts[3]), ("Script with length", parts[4]),
             ("Control block with length", parts[5]), ("Signature", "S"),
             ("**Total**", f"**{fixed} + S**")])
    available = f("Usable WU", USABLE)
    r.paragraph(f"The three-byte prefix covers {f('First length (B)', MIN_SIG)}–"
                f"{f('Last length (B)', MAX_SIG)} B inclusive. "
                f"Reserve {RESERVE:,} of {BLOCK:,} WU, leaving {available} WU.")
    r.table("Size and capacity rules", ("Measure", "Calculation"),
            [("Weight (WU)", f"W = {fixed} + S"), ("Virtual size (vB)", f"ceil(W / {SCALE})"),
             ("Sweeps per block", f"floor({available} / W)")])


def prices_section(r, snap, days):
    r.heading(PRICES)
    f = r.figure
    r.paragraph(f"{f('First UTC day', days.dates[0].isoformat())} through "
                f"{f('Last UTC day', days.dates[-1].isoformat())} · {f('Days', days.n)} UTC dates. "
                "Wallet fee = ceil(vB × daily rate). Equal fee = ceil(daily sats per block / sweeps).")
    body, original = [], {}
    scenarios = ("stateless", "mixed layers", "illustration", "illustration",
                 "illustration", "first estimate", "stateful minimum")
    for s, scenario in zip(SIZES, scenarios):
        _, v, fit = dimensions(s)
        wallet, revenue, _ = passes(s, days.prices)
        original[s] = wallet, revenue
        label = f"{s:,} B"
        body.append((f"{label} ({scenario})", f(label + " vB", v) + " / " + f(label + " fit", fit),
                     f(label + " wallet", wallet), f(label + " revenue", revenue)))
    r.table(f"Days within {BUDGET:,} sats out of {days.n}",
            ("Signature", "Size (vB) / sweeps per block", "Wallet days", "Equal-revenue days"), body)
    a, b = EXAMPLE, SIZES[-2]
    r.paragraph(f"From {a:,} to {b:,} B, removing {f('Bytes removed', a - b)} bytes adds "
                f"{f('Wallet gain (days)', original[b][0] - original[a][0])} wallet days and "
                f"{f('Revenue gain (days)', original[b][1] - original[a][1])} equal-revenue day.")
    # Sample checks calendar continuity. Include the last complete window.
    fees = [p.fees for p in days.prices]
    weekly = [F(sum(fees[i:i + 7]), 7) for i in range(days.n - 7 + 1)]
    low, high = min(weekly), max(weekly)
    r.paragraph(f"Across {len(weekly)} overlapping seven-day windows, the smallest mean fee per "
                f"block is {f('Lowest seven-day mean BTC', btc(low))} BTC and the largest is "
                f"{f('Highest seven-day mean BTC', btc(high))} BTC. At {BUDGET:,} sats per sweep, "
                f"the unrounded means give exact signature limits of "
                f"{f('Low mean ceiling (B)', revenue_limit(low))} B and "
                f"{f('High mean ceiling (B)', revenue_limit(high))} B, respectively.")
    mean = F(sum(fees), days.n)
    subsidy = (50 * SAT) >> (snap.height // 210_000)
    r.paragraph(f"Weighting each date equally gives {f('Mean BTC', btc(mean))} BTC per block. "
                f"With a {f('Subsidy BTC', btc(subsidy, 3))} BTC subsidy, fees account for "
                f"{f('Share of reward', percent(mean, mean + subsidy))} of total reward.")
    agreements = sum(btc(raw.fees) == btc(shown.fees)
                     for raw, shown in zip(days.rebuilt, days.prices))
    rebuilt = {s: passes(s, days.rebuilt)[:2] for s in SIZES}
    same = sum(rebuilt[s][1] == original[s][1] for s in SIZES)
    r.paragraph(f"The {f('Block count', days.block_count)} blocks give matching fees per block "
                f"on {f('Matching BTC dates', agreements)} dates at four decimals. "
                f"The rebuilt counts use exact daily means. Equal-revenue counts agree in "
                f"{f('Matching revenue rows', same)} rows.")
    checks = []
    for s, (w, m) in rebuilt.items():
        label = f"{s:,} B"
        checks.append(f"{label} → {f(label + ' rebuilt wallet', w)} / {f(label + ' rebuilt revenue', m)}")
    r.paragraph("Rebuilt wallet / equal-revenue days · " + " · ".join(checks) + ".")


def coverage_section(r, snap, days, sizes):
    r.heading(COVERAGE)
    f = r.figure
    rate, fees = days.reference
    below = sum(p.rate < 1 for p in days.prices)
    r.paragraph(f"The displayed median rate is below 1 sat/vB on "
                f"{f('Days below 1 sat/vB', below)} of {days.n} dates.")
    k = f("Rank", days.k)
    price = f("Wallet rate", decimal(rate, 2))
    r.paragraph(f"The 90% requirement selects rank {k}. At that rank the median-rate series gives "
                f"{price} sat/vB and the block-fee series gives {f('Fees per block BTC', btc(fees))} BTC.")
    w, v, fit = dimensions(EXAMPLE)
    a, b = wallet_fee(v, rate), equal_fee(fit, fees)
    t = threshold(a)
    r.table(f"Worked example for {EXAMPLE:,} B at rank {k}", ("Calculation", "Result"),
            [(f"Weight ({FIXED} + {EXAMPLE:,})", f("Example WU", w) + " WU"),
             (f"Virtual size (ceil({w:,} / {SCALE}))", f("Example vB", v) + " vB"),
             (f"Wallet fee (ceil({v} × {price}))", f("Wallet sats", a) + " sats"),
             ("Gross input at 1%, wallet", f("Wallet minimum", t) + " sats"),
             (f"Capacity (floor({USABLE:,} / {w:,}))", f("Example fit", fit)),
             (f"Equal fee (ceil({f('Block sats', int(fees))} / {fit:,}))",
              f("Equal sats", b) + " sats"),
             ("Gross input at 1%, equal revenue", f("Equal minimum", threshold(b)) + " sats")])
    band = snap.containing(t)
    r.paragraph(f"The wallet threshold splits the {f('Band start', band.lo)}–"
                f"{f('Band end', band.hi)} sat band. The intervals allow every distribution "
                "of integer amounts consistent with the totals.")
    body = []
    for s in SHARE_SIZES:
        label = f"{s:,} B"
        minimum = threshold(wallet_fee(dimensions(s)[1], rate))
        body.append((label, f(label + " minimum", minimum),
                     *r.shares(label, snap.bounds(minimum), snap)))
    r.table(f"Wallet coverage at 1% on at least {k} dates",
            ("Signature", "Minimum sats", "Output share", "BTC share"), body)
    outputs, value = r.shares("Equal", snap.bounds(threshold(b)), snap)
    r.paragraph(f"At {EXAMPLE:,} B, equal revenue gives {outputs} by count and {value} by value.")
    p10 = sorted(days.p10)[days.k - 1]
    cheap_cutoff = threshold(wallet_fee(v, p10))
    cheap = snap.bounds(cheap_cutoff)
    # Identify the whole-band boundary by its exact count, before rounding.
    boundary = next((b.lo for b in snap.bands if snap.bounds(b.lo).fewest == cheap.fewest), None)
    interval = r.interval("P10 outputs", cheap.fewest, cheap.most, snap.count)
    r.paragraph(f"Using each day's 10th percentile gives {f('P10 rate', decimal(p10, 2))} sat/vB "
                f"at rank {k} and {interval} by count. The lower count equals the count at "
                f"{f('P10 lower boundary', boundary)} sats.")
    large = snap.bounds(threshold(wallet_fee(dimensions(SIZES[0])[1], rate)))
    gap = snap.bounds(t).fewest - large.most
    r.paragraph(f"The lower count at {EXAMPLE:,} B minus the upper count at {SIZES[0]:,} B "
                f"is {f('Difference between count bounds', gap)} outputs.")
    key_w, key_v, _ = dimensions(KEY_PATH_SIG, key_path=True)
    empty_w, empty_v, _ = dimensions(0)
    # Cross-check the intermediate dimensions by replacing just the length
    # field in the fixed weight from Table 2.
    adjusted = FIXED - length_bytes(MIN_SIG) + length_bytes(0)
    if (empty_w, empty_v) != (adjusted, ceil(F(adjusted, SCALE))):
        raise ArithmeticError("Inconsistent dimensions for an empty signature")

    def output_share(label, vbytes):
        bounds = snap.bounds(threshold(wallet_fee(vbytes, rate)))
        return r.interval(label, bounds.fewest, bounds.most, snap.count)

    r.paragraph(f"At the same 1% cap and rank {k}, a Taproot key-path spend with a single "
                f"{KEY_PATH_SIG}-byte witness item weighs {f('Taproot WU', key_w)} WU "
                f"({f('Taproot vB', key_v)} vB) and covers {output_share('Taproot outputs', key_v)} "
                f"of outputs. Keeping the script and control block but using a zero-byte signature "
                f"with a one-byte length gives {empty_w} WU ({empty_v} vB) and covers "
                f"{output_share('Zero-byte outputs', empty_v)} of outputs.")
    first, last = sizes
    guaranteed = snap.bounds(BENCHMARK).fewest
    r.paragraph(f"From {f('First size (B)', first)} through {f('Last size (B)', last)} B, "
                f"the guaranteed count equals the count at {BENCHMARK:,} sats, "
                f"or {f('Guaranteed share', percent(guaranteed, snap.count))} of all outputs.")
    return t


def quarter_section(r, snap, days, cutoff):
    r.heading(QUARTER)
    f = r.figure
    rate = days.reference.rate
    amounts = {}
    for share in (20, 25, 30, 50):
        target = up(snap.count * share, 100)
        amounts[share] = (snap.last_threshold(target), snap.last_threshold(target, possible=True))
    target = up(snap.count, 4)
    band = snap.containing(cutoff)
    above = snap.bounds(band.hi + 1).fewest
    extra = target - above
    split = band.bounds(cutoff)
    outcomes = "both outcomes" if split.fewest < extra <= split.most else "only one outcome"
    r.paragraph(f"A quarter requires {f('Target count', target)} outputs. "
                f"With {f('Count above band', above)} at or above {band.hi + 1:,} sats, "
                f"another {f('Shortfall', extra)} must fall in "
                f"{f('Interval start', cutoff)}–{f('Interval end', band.hi)} sats at {EXAMPLE:,} B. "
                f"The band permits {f('Feasible outcomes', outcomes)}.")
    guaranteed, possible = amounts[25]
    v = affordable(possible, rate)
    r.paragraph(f"At {f('First excluded vB', v + 1)} vB the wallet pays "
                f"{f('First excluded fee', wallet_fee(v + 1, rate))} sats. "
                f"At {f('Last possible vB', v)} vB it pays {f('Last possible fee', wallet_fee(v, rate))} sats. "
                f"The largest possible signature is {f('Possible bytes', v * SCALE - FIXED)} B.")
    r.paragraph(f"The guaranteed threshold is {f('Guaranteed threshold', guaranteed)} sats. "
                f"Its budget of {f('Guaranteed budget', guaranteed * FEE_BP // BP)} sats buys "
                f"{f('Guaranteed vB', affordable(guaranteed, rate))} vB. "
                f"The smallest sweep scanned occupies {dimensions(MIN_SIG)[1]} vB.")
    body = []
    for share, (low, high) in amounts.items():
        label = f"{share}%"
        body.append((label, f(label + " guaranteed", affordable(low, rate)),
                     f(label + " possible", affordable(high, rate))))
    r.table("Wallet size limits at 1% and 90% of days",
            ("Target output share", "Guaranteed vB", "Possible vB"), body)
    return amounts[50][1]


def median_section(r, snap, days, highest):
    r.heading(MEDIAN, 3)
    f = r.figure
    band = snap.containing(highest)
    above = snap.bounds(band.hi + 1).fewest
    needed = up(snap.count, 2) - above
    surplus = band.sats - band.lo * band.count
    median = band.lo + surplus // needed
    if median != highest:
        raise ArithmeticError("Surplus and threshold searches give different medians")
    r.paragraph(f"The median lies in {f('Median band start', band.lo)}–{f('Median band end', band.hi)} sats. "
                f"There are {f('Above median band', above)} outputs at or above {band.hi + 1:,} sats. "
                f"Reaching half requires {f('Needed from band', needed)} more from the band's "
                f"{f('Median band count', band.count)} outputs worth {f('Median band sats', band.sats)} sats.")
    r.paragraph(f"Maximum median = {band.lo:,} + floor(({band.sats:,} − {band.count:,} × {band.lo:,}) "
                f"/ {needed:,}) = **{f('Maximum median', median)} sats**.")
    rate = days.reference.rate
    r.paragraph(f"The 1% budget is at most {f('Median budget', median * FEE_BP // BP)} sats, "
                f"enough for {f('1% vB', affordable(median, rate))} vB. "
                f"At 2% the limit is {f('2% vB', affordable(median, rate, 200))} vB. "
                f"Both are below the {f('Stripped bytes', STRIPPED)} stripped bytes. "
                f"At 5% the limit is {f('5% vB', affordable(median, rate, 500))} vB.")
    fee = wallet_fee(dimensions(EXAMPLE)[1], rate)
    small = wallet_fee(dimensions(SIZES[-1])[1], rate)
    r.paragraph(f"Even at the maximum median, the {f('Example fee', fee)}-sat fee for {EXAMPLE:,} B "
                f"costs {f('Example fee share', median_fee_share(fee, median))} of the balance. "
                f"The {SIZES[-1]:,} B spend costs {f('Short fee share', median_fee_share(small, median))}.")


def preferences_section(r, snap, days):
    r.heading(PREFERENCES)
    f = r.figure
    v = dimensions(EXAMPLE)[1]
    fee = wallet_fee(v, days.reference.rate)
    body = []
    for bp in (50, 100, 200, 500, 1000):
        label = decimal(F(bp, 100), 1 if bp % 100 else 0) + "%"
        t = threshold(fee, bp)
        b = snap.bounds(t)
        body.append((label, f(label + " minimum", t),
                     r.interval(label + " outputs", b.fewest, b.most, snap.count)))
    r.table(f"Fee allowances for {EXAMPLE:,} B on {days.k} of {days.n} dates",
            ("Fee cap", "Minimum sats", "Output share"), body)
    body = []
    for k in (30, 45, 54, 57, 60):
        p = ranked(days.prices, k)
        label = f"{k} days"
        body.append((f"{k} of {days.n}", f(label + " rate", decimal(p.rate, 2)),
                     f(label + " wallet", in_range(wallet_limit(p.rate))),
                     f(label + " revenue", in_range(revenue_limit(p.fees)))))
    r.table(f"Signature ceilings for {BUDGET:,} sats by required days",
            ("Days", "Rate (sat/vB)", "Wallet (B)", "Equal revenue (B)"), body)
    rate, fees = days.reference
    v_max = BUDGET // rate
    need = up(fees, BUDGET)
    r.paragraph(f"At rank {days.k}, a budget of {f('Wallet vB', v_max)} vB allows "
                f"{f('Wallet ceiling', SCALE * v_max - FIXED)} B. "
                f"Equal revenue needs {f('Required sweeps', need)} sweeps and allows "
                f"{f('Revenue ceiling', USABLE // need - FIXED)} B. "
                f"A limit below {MIN_SIG} B falls outside the range.")
    # The kth largest of the daily minima enforces both tests on the same dates.
    limits = sorted((min(wallet_limit(p.rate), revenue_limit(p.fees)) for p in days.prices),
                    reverse=True)
    joint = limits[days.k - 1]
    r.paragraph(f"Both fees fit on {f('Joint days', passes(joint, days.prices)[2])} dates at the "
                f"joint ceiling of {f('Joint ceiling', joint)} B. "
                f"At {f('Next size', joint + 1)} B, {f('Next days', passes(joint + 1, days.prices)[2])} dates pass.")
    rebuilt = ranked(days.rebuilt, days.k)
    r.paragraph(f"Using the block sums gives {f('Rebuilt wallet ceiling', wallet_limit(rebuilt.rate))} B "
                f"for the wallet and {f('Rebuilt revenue ceiling', revenue_limit(rebuilt.fees))} B "
                "for equal revenue.")


def window_section(r, days):
    r.heading(WINDOW, 3)
    f = r.figure
    delta = days.rate_step / 2
    low, high = days.reference.rate - delta, days.reference.rate + delta
    r.paragraph(f"At the two half-step rates, {decimal(low, 3)} sat/vB gives "
                f"{f('Lower rate ceiling', wallet_limit(low))} B and {decimal(high, 3)} sat/vB gives "
                f"{f('Higher rate ceiling', wallet_limit(high))} B.")
    november = [p for d, p in zip(days.dates, days.prices) if d.month == 11]
    k = rank(len(november))
    rate = ranked(november, k).rate
    r.paragraph(f"November · rank {k} of {len(november)} · {decimal(rate, 2)} sat/vB · "
                f"{f('November ceiling', wallet_limit(rate))} B.")
    k = rank(len(days.recent))
    rate = ranked(days.recent, k).rate
    count = passes(EXAMPLE, days.recent)[0]
    r.paragraph(f"Last {len(days.recent)} days · rank {f('Last 31 days rank', k)} at 90% · "
                f"{decimal(rate, 2)} sat/vB · {f('Last 31 days ceiling', wallet_limit(rate))} B. "
                f"At {EXAMPLE:,} B the wallet pays at most {BUDGET:,} sats on "
                f"{f('Last 31 days wallet', count)} dates, "
                f"{f('Last 31 days shortfall', k - count)} day short.")
    v = dimensions(EXAMPLE)[1]
    r.paragraph("The annual rates are inputs from the note. Only the amounts and ceiling "
                "derived from them are checked.")
    body = []
    for year, rate in YEARLY:
        fee = wallet_fee(v, rate)
        body.append((year, decimal(rate, 2), f(year + " fee", fee), f(year + " minimum", threshold(fee))))
    r.table(f"Annual reference rates applied to {v:,} vB with a 1% cap",
            ("Period", "Rate (sat/vB)", "Fee (sats)", "Minimum sats"), body)
    r.paragraph(f"The 2025 rate permits {f('2025 ceiling', wallet_limit(YEARLY[1][1]))} B "
                f"under the {BUDGET:,}-sat limit.")


def design_section(r, snap, days, cutoff, sizes):
    r.heading(DESIGN)
    f = r.figure
    first, last = sizes
    r.paragraph(f"The {EXAMPLE:,} B example uses {f('Sweep vB', dimensions(EXAMPLE)[1])} vB "
                f"and meets the {BUDGET:,}-sat wallet budget on "
                f"{f('Wallet days', passes(EXAMPLE, days.prices)[0])} of {days.n} days and "
                f"{f('Last 31 days wallet', passes(EXAMPLE, days.recent)[0])} of the last "
                f"{len(days.recent)}. Its guaranteed output count holds throughout "
                f"{f('First size (B)', first)}–{f('Last size (B)', last)} B. "
                f"The missing count covers {f('Interval start', cutoff)}–"
                f"{f('Interval end', snap.containing(cutoff).hi)} sats inclusive.")


def appendix(r, snap, days, cutoff):
    r.heading(APPENDIX)
    r.heading(BANDS, 3)
    f = r.figure
    band = snap.containing(cutoff)
    split, all_bands = band.bounds(cutoff), snap.bounds(cutoff)
    above = sum(b.count for b in snap.bands if b.lo > band.hi)
    r.paragraph(f"At {f('Threshold', cutoff)} sats, the {f('Band start', band.lo)}–"
                f"{f('Band end', band.hi)} sat band has {f('Band count', band.count)} outputs "
                f"and {f('Band sats', band.sats)} sats.")
    r.paragraph(f"Passing counts in that band range from {f('Band low count', split.fewest)} "
                f"to {f('Band high count', split.most)}. Adding {f('Above band', above)} higher outputs "
                f"gives **{f('Total low count', all_bands.fewest)}–{f('Total high count', all_bands.most)}**. "
                "Different thresholds can attain their extremes with different allocations.")
    r.heading(HISTORY, 3)
    r.paragraph(f"Inputs cover {f('Bands', len(snap.bands))} bands and {f('Dates', days.n)} daily pairs. "
                f"The scan covers {MIN_SIG:,}–{SCAN_END:,} B inclusive. "
                "For each target share, binary search finds the last passing threshold for each count bound.")
    for rule in ROUNDING:
        r.paragraph(rule)
    r.heading(SOURCES)
    r.paragraph(f"Displayed increments are {f('Rate increment', decimal(days.rate_step, 2))} sat/vB "
                f"and {f('Fee increment BTC', decimal(days.fee_step, 4))} BTC. "
                "The README gives the data sources and scope of the checks.")


def calculate(snap, days):
    r = Report()
    opening(r, snap, days)
    snapshot_section(r, snap)
    spend_section(r)
    prices_section(r, snap, days)
    sizes = guaranteed_sizes(snap, days.reference.rate)
    cutoff = coverage_section(r, snap, days, sizes)
    median = quarter_section(r, snap, days, cutoff)
    median_section(r, snap, days, median)
    preferences_section(r, snap, days)
    window_section(r, days)
    design_section(r, snap, days, cutoff, sizes)
    appendix(r, snap, days, cutoff)
    return r


class About(NamedTuple):
    """A signature ceiling quoted approximately, in bytes."""
    value: int

    def __str__(self):
        return f"about {self.value:,}"


# Independent transcription of the note's results. Each row becomes one
# (section, label, expected value) per scalar. Keep trailing zeros in strings.
# Row identifiers and given scenario inputs are not measured outcomes.
def columns(section, fields, rows_):
    for label, *values in rows_:
        if len(fields) != len(values):
            raise ValueError(f"Invalid reference row {label}")
        for field, value in zip(fields, values):
            yield section, label + " " + field, value


EXPECTED = (
    (TITLE, "Required days", 54),
    (TITLE, "Sample days", 60),
    (TITLE, "Headline outputs low", "23.92%"),
    (TITLE, "Headline outputs high", "28.68%"),
    (TITLE, "Headline value low", "99.948%"),
    (TITLE, "Headline value high", "99.985%"),
    (TITLE, "Budget (sats)", 1000),

    (SNAPSHOT, "Block height", 978959),
    (SNAPSHOT, "UTC date", "2026-12-06"),
    (SNAPSHOT, "UTC time", "02:50:32"),
    (SNAPSHOT, "Bands", 15),
    (SNAPSHOT, "Outputs", 161904457),
    (SNAPSHOT, "Total BTC", "20,121,519.84183232"),
    *columns(SNAPSHOT, ("count", "outputs", "value"), (
        ("1,000 sats", 87284608, "53.91%", "99.9982%"),
        ("10,000 sats", 63777009, "39.39%", "99.9937%"),
        ("100,000 sats", 38726478, "23.92%", "99.9484%"),
        ("1,000,000 sats", 17127195, "10.58%", "99.5790%"),
    )),
    (SNAPSHOT, "Below benchmark", 123177979),
    (SNAPSHOT, "Below benchmark BTC", "10,378.66921557"),
    (SNAPSHOT, "Compared with 75% below", "more than"),

    (SPEND, "Stripped bytes", 94),
    (SPEND, "Typed key bytes", 49),
    (SPEND, "Script bytes", 51),
    (SPEND, "Control bytes", 33),
    (SPEND, "Stripped WU", 376),
    (SPEND, "Marker and flag WU", 2),
    (SPEND, "Item count WU", 1),
    (SPEND, "Length WU", 3),
    (SPEND, "Script field WU", 52),
    (SPEND, "Control field WU", 34),
    (SPEND, "Fixed WU", 468),
    (SPEND, "First length (B)", 253),
    (SPEND, "Last length (B)", 65535),
    (SPEND, "Usable WU", 3996000),

    (PRICES, "First UTC day", "2026-10-20"),
    (PRICES, "Last UTC day", "2026-12-18"),
    (PRICES, "Days", 60),
    *columns(PRICES, ("vB", "fit", "wallet", "revenue"), (
        ("5,777 B", 1562, 639, 4, 0),
        ("5,131 B", 1400, 713, 7, 0),
        ("3,000 B", 867, 1152, 24, 0),
        ("2,000 B", 617, 1619, 45, 13),
        ("1,500 B", 492, 2030, 54, 25),
        ("1,471 B", 485, 2060, 54, 26),
        ("548 B", 254, 3933, 58, 57),
    )),
    (PRICES, "Bytes removed", 29),
    (PRICES, "Wallet gain (days)", 0),
    (PRICES, "Revenue gain (days)", 1),
    (PRICES, "Lowest seven-day mean BTC", "0.0151"),
    (PRICES, "Highest seven-day mean BTC", "0.0422"),
    (PRICES, "Low mean ceiling (B)", About(2180)),
    (PRICES, "High mean ceiling (B)", About(480)),
    (PRICES, "Mean BTC", "0.0233"),
    (PRICES, "Subsidy BTC", "3.125"),
    (PRICES, "Share of reward", "0.74%"),
    (PRICES, "Block count", 8495),
    (PRICES, "Matching BTC dates", 60),
    (PRICES, "Matching revenue rows", 7),
    *columns(PRICES, ("rebuilt wallet", "rebuilt revenue"), (
        ("5,777 B", 4, 0),
        ("5,131 B", 9, 0),
        ("3,000 B", 25, 0),
        ("2,000 B", 48, 13),
        ("1,500 B", 54, 25),
        ("1,471 B", 54, 26),
        ("548 B", 58, 57),
    )),

    (COVERAGE, "Days below 1 sat/vB", 18),
    (COVERAGE, "Rank", 54),
    (COVERAGE, "Wallet rate", "1.94"),
    (COVERAGE, "Fees per block BTC", "0.0302"),
    (COVERAGE, "Example WU", 1968),
    (COVERAGE, "Example vB", 492),
    (COVERAGE, "Wallet sats", 955),
    (COVERAGE, "Wallet minimum", 95500),
    (COVERAGE, "Example fit", 2030),
    (COVERAGE, "Block sats", 3020000),
    (COVERAGE, "Equal sats", 1488),
    (COVERAGE, "Equal minimum", 148800),
    (COVERAGE, "Band start", 10000),
    (COVERAGE, "Band end", 99999),
    *columns(COVERAGE, ("minimum", "outputs low", "outputs high", "value low", "value high"), (
        ("5,777 B", 303100, "11.37%", "23.92%", "99.642%", "99.948%"),
        ("5,131 B", 271600, "11.91%", "23.92%", "99.686%", "99.948%"),
        ("3,000 B", 168200, "13.40%", "23.92%", "99.806%", "99.948%"),
        ("1,500 B", 95500, "23.92%", "28.68%", "99.948%", "99.985%"),
        ("548 B", 49300, "23.92%", "34.29%", "99.948%", "99.990%"),
    )),
    (COVERAGE, "Equal outputs low", "13.64%"),
    (COVERAGE, "Equal outputs high", "23.92%"),
    (COVERAGE, "Equal value low", "99.825%"),
    (COVERAGE, "Equal value high", "99.948%"),
    (COVERAGE, "P10 rate", "1.25"),
    (COVERAGE, "P10 outputs low", "23.92%"),
    (COVERAGE, "P10 outputs high", "31.83%"),
    (COVERAGE, "P10 lower boundary", 100000),
    (COVERAGE, "Difference between count bounds", 0),
    (COVERAGE, "Taproot WU", 444),
    (COVERAGE, "Taproot vB", 111),
    (COVERAGE, "Taproot outputs low", "26.83%"),
    (COVERAGE, "Taproot outputs high", "39.39%"),
    (COVERAGE, "Zero-byte outputs low", "26.65%"),
    (COVERAGE, "Zero-byte outputs high", "39.39%"),
    (COVERAGE, "First size (B)", 281),
    (COVERAGE, "Last size (B)", 1592),
    (COVERAGE, "Guaranteed share", "23.92%"),

    (QUARTER, "Target count", 40476115),
    (QUARTER, "Count above band", 38726478),
    (QUARTER, "Shortfall", 1749637),
    (QUARTER, "Interval start", 95500),
    (QUARTER, "Interval end", 99999),
    (QUARTER, "Feasible outcomes", "both outcomes"),
    (QUARTER, "First excluded vB", 515),
    (QUARTER, "First excluded fee", 1000),
    (QUARTER, "Last possible vB", 514),
    (QUARTER, "Last possible fee", 998),
    (QUARTER, "Possible bytes", 1588),
    (QUARTER, "Guaranteed threshold", 31551),
    (QUARTER, "Guaranteed budget", 315),
    (QUARTER, "Guaranteed vB", 162),
    *columns(QUARTER, ("guaranteed", "possible"), (
        ("20%", 515, 2297),
        ("25%", 162, 514),
        ("30%", 51, 396),
        ("50%", 5, 25),
    )),

    (MEDIAN, "Median band start", 1000),
    (MEDIAN, "Median band end", 9999),
    (MEDIAN, "Above median band", 63777009),
    (MEDIAN, "Needed from band", 17175220),
    (MEDIAN, "Median band count", 23507599),
    (MEDIAN, "Median band sats", 90547800196),
    (MEDIAN, "Maximum median", 4903),
    (MEDIAN, "Median budget", 49),
    (MEDIAN, "1% vB", 25),
    (MEDIAN, "2% vB", 50),
    (MEDIAN, "Stripped bytes", 94),
    (MEDIAN, "5% vB", 126),
    (MEDIAN, "Example fee", 955),
    (MEDIAN, "Example fee share", "more than 19.47%"),
    (MEDIAN, "Short fee share", "more than 10.05%"),

    *columns(PREFERENCES, ("minimum", "outputs low", "outputs high"), (
        ("0.5%", 191000, "13.10%", "23.92%"),
        ("1%", 95500, "23.92%", "28.68%"),
        ("2%", 47750, "23.92%", "34.71%"),
        ("5%", 19100, "27.22%", "39.39%"),
        ("10%", 9550, "39.39%", "44.23%"),
    )),
    *columns(PREFERENCES, ("rate", "wallet", "revenue"), (
        ("30 days", "1.23", 2784, 1399),
        ("45 days", "1.59", 2044, 1111),
        ("54 days", "1.94", 1592, 855),
        ("57 days", "2.56", 1092, 648),
        ("60 days", "4.54", 412, "None in range"),
    )),
    (PREFERENCES, "Wallet vB", 515),
    (PREFERENCES, "Wallet ceiling", 1592),
    (PREFERENCES, "Required sweeps", 3020),
    (PREFERENCES, "Revenue ceiling", 855),
    (PREFERENCES, "Joint ceiling", 855),
    (PREFERENCES, "Joint days", 54),
    (PREFERENCES, "Next size", 856),
    (PREFERENCES, "Next days", 53),
    (PREFERENCES, "Rebuilt wallet ceiling", 1596),
    (PREFERENCES, "Rebuilt revenue ceiling", 853),

    (WINDOW, "Lower rate ceiling", 1596),
    (WINDOW, "Higher rate ceiling", 1588),
    (WINDOW, "November ceiling", 1752),
    (WINDOW, "Last 31 days rank", 28),
    (WINDOW, "Last 31 days ceiling", 1092),
    (WINDOW, "Last 31 days wallet", 27),
    (WINDOW, "Last 31 days shortfall", 1),
    *columns(WINDOW, ("fee", "minimum"), (
        ("2024", 5166, 516600),
        ("2025", 999, 99900),
        ("2026 through 21 December", 542, 54200),
    )),
    (WINDOW, "2025 ceiling", 1500),

    (DESIGN, "Sweep vB", 492),
    (DESIGN, "Wallet days", 54),
    (DESIGN, "Last 31 days wallet", 27),
    (DESIGN, "First size (B)", 281),
    (DESIGN, "Last size (B)", 1592),
    (DESIGN, "Interval start", 95500),
    (DESIGN, "Interval end", 99999),

    (BANDS, "Threshold", 95500),
    (BANDS, "Band start", 10000),
    (BANDS, "Band end", 99999),
    (BANDS, "Band count", 25050531),
    (BANDS, "Band sats", 910121865265),
    (BANDS, "Band low count", 0),
    (BANDS, "Band high count", 7714813),
    (BANDS, "Above band", 38726478),
    (BANDS, "Total low count", 38726478),
    (BANDS, "Total high count", 46441291),
    (HISTORY, "Bands", 15),
    (HISTORY, "Dates", 60),
    (SOURCES, "Rate increment", "0.01"),
    (SOURCES, "Fee increment BTC", "0.0001"),
)


def verify(report):
    """Compare every result at the stated precision, allowing only marked approximations."""
    expected = {(section, label): value for section, label, value in EXPECTED}
    if len(expected) != len(EXPECTED):
        raise ValueError("Duplicate reference figure")
    keys = list(expected) + [key for key in report.actual if key not in expected]
    print(*ROUNDING, sep="\n")
    matches = 0
    for key in keys:
        section, label = key
        computed = report.actual.get(key, "[missing result]")
        printed = expected.get(key, "[missing reference]")
        if isinstance(printed, About):
            ok = isinstance(computed, int) and abs(computed - printed.value) <= CEILING_TOLERANCE
        else:
            ok = computed == printed
        matches += ok
        status = "OK" if ok else "MISMATCH"
        print(f"{status} | {section} | {label} | computed {display(computed)} | note {display(printed)}")
    print(f"{matches} of {len(keys)} figures match.")
    return 0 if matches == len(keys) else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true", help="compare with the note's figures")
    mode.add_argument("--bounds-check", action="store_true", help="enumerate small amount bands")
    mode.add_argument("--scan", action="store_true", help="write daily pass counts by size to scan.csv")
    args = parser.parse_args()
    if args.bounds_check:
        enumerate_bounds()
    elif args.scan:
        scan(Sample())
    else:
        report = calculate(Snapshot(), Sample())
        if args.verify:
            return verify(report)
        print(report.markdown(), end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
