"""Exact finite code and compression counts. No estimates enter these integer decisions."""
from math import comb

N, HEIGHT, D, A, K = 16, 9, 5, 16, 8
L, W, T = 29, 25, 337
S = N * (1 + K * (A + 1) + D * (L + HEIGHT))
LEAVES = 1 << HEIGHT


def coefficient(length, radix, total):
    """[x^total] (1 + ... + x^(radix-1))^length, via inclusion/exclusion."""
    if length == 0:
        return int(total == 0)
    if total < 0 or total > length * (radix - 1):
        return 0
    return sum((-1)**i * comb(length, i) * comb(total - i*radix + length-1, length-1)
               for i in range(min(length, total // radix) + 1))


def table():
    rows = [[1] + [0] * T]
    for _ in range(L):
        prev, acc, row = rows[-1], 0, []
        for i in range(T + 1):
            acc += prev[i] - (prev[i-W] if i >= W else 0)
            row.append(acc)
        rows.append(row)
    return rows


COUNTS = table()


def unrank(rank):
    if not 0 <= rank < 2**128:
        raise ValueError("root rank outside 128 bits")
    remaining, out = T, []
    for left in reversed(range(L)):
        for digit in range(min(remaining, W-1)+1):
            n = COUNTS[left][remaining-digit]
            if rank < n:
                break
            rank -= n
        else:
            raise ArithmeticError("code exhausted")
        out.append(digit)
        remaining -= digit
    assert rank == remaining == 0
    return out


def rank_of(digits):
    if len(digits) != L or sum(digits) != T or not all(0 <= x < W for x in digits):
        raise ValueError("not a codeword")
    rem = T
    r = 0
    for left, digit in zip(reversed(range(L)), digits):
        r += sum(COUNTS[left][rem-v] for v in range(digit))
        rem -= digit
    return r


def work():
    commit = (16 + 16*L + 63)//64
    join = (16 + 16*K + 63)//64
    xmss = LEAVES*(L*W+commit) + LEAVES-1
    fors = K*(3*(1<<A)-1) + join
    top_extra = LEAVES-1 + L + L*(W-1)-T
    sign = D*xmss + fors + 4 + top_extra
    verify = 2 + K*(1+A) + join + D*(T+commit+HEIGHT)
    return dict(signature_bytes=S, keygen_compressions=xmss, sign_compressions=sign,
                verify_compressions=verify, verification_compression_cap=4121*S//5024,
                verification_cycle_cap=200*S, codewords=COUNTS[L][T],
                previous_weight_codewords=COUNTS[L][T-1])


if __name__ == "__main__":
    import json
    print(json.dumps(work(), indent=2))
