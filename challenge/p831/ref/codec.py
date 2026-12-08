"""The accepted 2,832-byte Wide codec and the pilot's one-byte projection."""
from dataclasses import dataclass
from math import prod

if __package__:
    from .codes import M, MAX_CTR, T_MSG
else:
    from codes import M, MAX_CTR, T_MSG

# Codec.lean:162-169,195-199; Params.lean:394-405
RADICES = (*MAX_CTR, 132, 209, 209, 279, 209, 128, *([241]*5), *([167]*(129+37)))
P = prod(RADICES)
HOLE = 2565
SIZE = {"accepted": 2832, "pilot": 2831}


@dataclass
class ParsedSig:  # Codec.lean:54-71; field spelling matches Lean and vector JSON
    r: int
    rHt: list
    authTopRem: int
    auth0Rem: list
    step1: list
    chains: list
    merkle: list


def small_encode(digits):  # FracCodec.lean:19-21 is total, even for an out-of-radix Nat
    value = 0
    for radix, digit in reversed(list(zip(RADICES, digits))):
        if digit < 0:
            raise ValueError("negative Nat digit")
        value = digit + radix*value
    return value


def small_decode(value):  # FracCodec.lean:23-25,105-106
    if not 0 <= value < P:
        return None
    digits = []
    for rad in RADICES:
        value, digit = divmod(value, rad)
        digits.append(digit)
    return digits


def compact(wide):  # docs/SPEC.md:27, pilot; Codec.lean:195,325-328
    if len(wide) != SIZE["accepted"]:
        raise ValueError("wrong Wide length")
    return wide[:HOLE] + wide[HOLE+1:]


def expand(raw):  # docs/SPEC.md:27; inverse section into Codec.lean:369
    if len(raw) != SIZE["pilot"]:
        raise ValueError("wrong pilot length")
    return raw[:HOLE] + b"\0" + raw[HOLE:]


def encode(p, variant="accepted"):  # Codec.lean:65-81,242-257,315-334
    if (len(p.rHt), len(p.auth0Rem), len(p.step1), len(p.chains), len(p.merkle)) != (4, 4, 5, 129, 37):
        raise ValueError("wrong field shape")
    if not 0 <= p.r < 1 << 97:
        raise ValueError("r does not fit in 97 bits")
    chainlike = p.step1 + p.chains
    parts = chainlike + p.merkle
    carry = [p.authTopRem] + p.auth0Rem
    if any(n < 0 or n >= 1 << 129 for n in parts) or any(n < 0 for n in carry):
        raise ValueError("expected 129-bit nodes and natural quotients")
    mids = sum(((n >> 120) & 1) << i for i, n in enumerate(chainlike))
    mid7 = (mids >> 128) | (p.r >> 96) << 6
    digits = (p.rHt + [a >> 104 for a in carry] + [mid7] +
              [n >> 121 for n in chainlike] + [n >> 120 for n in p.merkle])
    wide = (b"".join((n & ((1 << 120)-1)).to_bytes(15, "little") for n in parts) +
            b"".join((a & ((1 << 104)-1)).to_bytes(13, "little") for a in carry) +
            (p.r & ((1 << 96)-1)).to_bytes(12, "little") +
            (mids & ((1 << 128)-1)).to_bytes(16, "little") +
            (small_encode(digits) & ((1 << 1392)-1)).to_bytes(174, "little"))
    if variant not in SIZE:
        raise ValueError("unknown variant")
    return compact(wide) if variant == "pilot" else wide


def decode(raw, variant="accepted"):  # Codec.lean:337-373; docs/SPEC.md:27
    if len(raw) != SIZE[variant]:
        return None
    wide = expand(raw) if variant == "pilot" else raw
    d = small_decode(int.from_bytes(wide[2658:], "little"))
    if d is None:
        return None
    low = [int.from_bytes(wide[i:i+15], "little") for i in range(0, HOLE, 15)]
    carry = [int.from_bytes(wide[i:i+13], "little") | d[4+j] << 104
             for j, i in enumerate(range(HOLE, 2630, 13))]
    r = int.from_bytes(wide[2630:2642], "little") | (d[9] >> 6) << 96
    mids = int.from_bytes(wide[2642:2658], "little") | (d[9] & 63) << 128
    c = [low[i] | ((mids >> i) & 1) << 120 | d[10+i] << 121 for i in range(134)]
    m = [low[134+j] | d[144+j] << 120 for j in range(37)]
    return ParsedSig(r, d[:4], carry[0], carry[1:], c[:5], c[5:], m)


def reconstruct(quotient, carry, radix):  # Codec.lean:88-97 (check before narrowing)
    y = quotient*radix + carry
    return y if y < M else None


def restore_top(q0, x, r):  # docs/p831-common.md:15-18; Codec.lean:88-90
    # x-r is signed here. Lean Nat.sub would saturate and lose the wraparound.
    return reconstruct(q0 + ((99*(x-r)) % 256), r, T_MSG)
