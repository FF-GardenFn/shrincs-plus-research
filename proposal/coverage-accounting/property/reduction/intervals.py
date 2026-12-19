"""Integer enclosures for the independent-target FORS probabilities."""
from fractions import Fraction
from math import comb

PLACES = 384
LOG_DIGITS = 64
WIDTH_EXP = 100
UNIT = 1 << PLACES


def identity(k):
    return [[0]*j + [UNIT] for j in range(k+1)]


def multiply(left, right):
    # A missing tree can disappear but cannot reappear.
    return [[sum(row[v]*right[v][j] for v in range(j, i+1)) // UNIT
             for j in range(i+1)] for i, row in enumerate(left)]


def power(matrix, n):
    result = identity(len(matrix)-1)
    while n:
        if n % 2:
            result = multiply(result, matrix)
        n //= 2
        if n:
            matrix = multiply(matrix, matrix)
    return result


def thin(matrix, bits):
    # Apply the transition with probability 1/2**bits, else stay put.
    base = identity(len(matrix)-1)
    return [[x + ((y-x) >> bits) for x, y in zip(old, new)]
            for old, new in zip(base, matrix)]


def law(k, a, h, b, size, count):
    """Lower bounds on the full transition, scaled by UNIT."""
    assert 1 <= k and 1 <= a and 0 <= b <= h and size > 0 and count >= 0
    leaves = 1 << a
    visit = [[(UNIT * comb(i, j) * (leaves-1)**j) // leaves**i
              for j in range(i+1)] for i in range(k+1)]
    suffix = thin(visit, h-b)
    full, last = divmod(count, size)
    block = thin(power(suffix, size), b)
    return multiply(power(block, full), thin(power(suffix, last), b))


def binary_digits(low, high, places=LOG_DIGITS):
    """Enclose minus log_2 of a probability between low/UNIT and high/UNIT."""
    assert 0 < low <= high <= UNIT
    exponent = PLACES - (low.bit_length()-1)
    lo, hi = low << exponent, high << exponent
    assert UNIT <= lo <= hi < 2*UNIT
    prefix = 0
    for _ in range(places):
        lo, hi = lo**2 // UNIT, -(-hi**2 // UNIT)
        prefix *= 2
        if lo >= 2*UNIT:
            lo, hi = lo // 2, (hi+1) // 2
            prefix += 1
        else:
            assert hi < 2*UNIT
    return (exponent-Fraction(prefix+1, 1 << places),
            exponent-Fraction(prefix, 1 << places))


def certify(k, a, h, b, size, count):
    row = law(k, a, h, b, size, count)[k]
    low = row[0]
    high = UNIT-sum(row[1:])
    assert 0 < low <= high <= UNIT
    return (Fraction(low, UNIT), Fraction(high, UNIT)), binary_digits(low, high)


def fixed(x, digits):
    """Round a nonnegative fraction to the given number of decimal places."""
    s = round(x * 10**digits)
    return f'{s // 10**digits}.{s % 10**digits:0{digits}d}'


def scientific(x, digits):
    assert 0 < x <= 1
    shift = 0
    while x < 1:
        shift += 1
        x *= 10
    return fixed(x, digits) + f'e-{shift:02d}'
