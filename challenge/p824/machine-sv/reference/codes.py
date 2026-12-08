"""Parameters, rank order and digest gates used by the accepted signer and verifier."""
from dataclasses import dataclass
from functools import lru_cache

if __package__:
    from .wire import U64
else:
    from wire import U64

# Params.lean:46-55,205-301,320-374. Parent tree addresses use capacities, not live counts.
M = 136 << 120
H, LIVE, OFFSET = (10, 10, 9, 9), (992, 992, 512, 416), (0, 10, 20, 29)
L, W, V = (22, 22, 21, 22), (43, 43, 53, 43), (418, 418, 471, 418)
T = (42681, 42681, 35297, 42681)
MAX_CTR = (680443, 680443, 733984, 2721772)
N0, N2 = 4235435847296044771504420980982282, 5121481004616311638767084951349019
N = (N0, N0, N2, N0)
T_MSG, POS_ODD, NM5 = 128500, 31*31*13, 212**5
M1_BASE = POS_ODD * 402 * 171
Q1, Q2 = (1 << 54) // M1_BASE, (1 << 64) // NM5
GATE = Q1 * Q2 // T_MSG * T_MSG
CAPS = ((7, 9, 10, 10),) + ((7, 8, 8, 4),)*10 + ((10, 16, 20),)
E = (12,) + (10,)*10 + (21,)


@lru_cache(None)
def suffix_count(caps, rem):  # BgsCode.lean:35-42
    if not caps:
        return int(rem == 0)
    return sum(suffix_count(caps[1:], rem-d) for d in range(min(rem, caps[0])+1))


def bgs_digits(ri, rank):  # BgsCode.lean:126-131,170-175,336-338
    caps, rem, out = CAPS[ri], E[ri], []
    for i, cap in enumerate(caps):
        for d in range(min(cap, rem)+1):
            count = suffix_count(caps[i+1:], rem-d)
            if rank < count:
                out.append(d)
                rem -= d
                break
            rank -= count
        else:
            raise ValueError("BGS rank outside codebook")
    return out


@dataclass
class GoodDigest:  # HMsgCode.lean:265-270,310-352
    ht: list
    pos: int
    owners: list
    leaves: list
    ranks: list
    carry: int


def decode_hmsg(ans, targets=None):  # HMsgCode.lean:97-98,382-427,449-463
    """targets, when supplied, are the required carries for a left/right top leaf."""
    w0, w1, w2, w3 = ans & U64, (ans >> 64) & U64, (ans >> 128) & U64, ans >> 192
    high = w1 >> 10
    if high >= Q1*M1_BASE or w2 >= Q2*NM5 or w3 >= Q2*NM5:
        return None
    q, v1 = divmod(high, M1_BASE)
    gate = q * Q2 + w2 // NM5
    if gate >= GATE:
        return None
    rks, p = divmod(v1, POS_ODD)
    lf3 = (p // (31*31)) * 32 + ((w0 >> 19) & 31)
    carry = gate % T_MSG
    if targets is not None and carry != targets[lf3 // 256]:
        return None
    ht = [(p % 31)*32 + (w0 & 31), (p // 31 % 31)*32 + ((w0 >> 5) & 31),
          (w0 >> 10) & 511, lf3]
    leaves = [(w0 >> (28+4*i)) & 15 for i in range(9)] + [w1 & 15, (w1 >> 4) & 15, (w1 >> 8) & 3]
    owners = [(w0 >> 24) & 15]
    for lf in leaves[:11]:
        owners.append((owners[-1] % 16)*16 + lf)
    ranks = [rks % 402] + [(v // 212**j) % 212 for v in (w2, w3) for j in range(5)] + [rks // 402]
    return GoodDigest(ht, sum(lf << off for lf, off in zip(ht, OFFSET)), owners, leaves, ranks, carry)


@lru_cache(None)
def dp(w, k, c, s):  # WotsCode.lean:70-78: exactly c digits equal to w-2
    if c < 0 or c > k or s < 0 or s > (w-1)*k:
        return 0
    if not k:
        return int(s == c == 0)
    return sum(dp(w, k-1, c-(d == w-2), s-d) for d in range(min(w-1, s)+1))


def ways(w, k, c, s, at_most):  # WotsCode.lean:81-82,670-683
    return dp(w, k, c, s) + (dp(w, k, 0, s) if at_most and c == 1 else 0)


def half_unrank(w, k, c, s, rank, at_most):  # WotsCode.lean:686-702,711-727
    out = []
    for n in reversed(range(k)):
        for d in range(min(w-1, s)+1):
            nc = c - (d == w-2)
            count = ways(w, n, nc, s-d, at_most)
            if rank < count:
                out.append(d)
                c, s = nc, s-d
                break
            rank -= count
        else:
            raise ValueError("invalid half rank")
    return out


def split_counts(layer, s, c, v):  # WotsCode.lean:926-937
    w, k = W[layer], L[layer]-11
    return dp(w, k, c, s), ways(w, 11, 1-c, v-s, True)


def unrank_wots(layer, rank, v):  # WotsCode.lean:955-961,988-998,1069-1076
    # Return the active digits; the ignored 22nd coordinate in layer 2 is always zero.
    w, k = W[layer], L[layer]-11
    for s in range(v+1):
        for c in (0, 1):
            left, right = split_counts(layer, s, c, v)
            if rank < left*right:
                a, b = divmod(rank, right)
                return (half_unrank(w, k, c, s, a, False) +
                        half_unrank(w, 11, 1-c, v-s, b, True))
            rank -= left*right
    raise ValueError("WOTS rank outside codebook")


def step1_index(layer, digits):  # WotsCode.lean:56-58
    return next((i for i, d in enumerate(digits) if d == W[layer]-2), 0)
