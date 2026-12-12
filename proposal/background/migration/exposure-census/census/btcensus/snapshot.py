"""Read Core's version-2 grouped snapshot, without retaining the UTXO set."""
from typing import NamedTuple
from .scripts import classify
from .wire import Invalid, U64, compact_from, exact

MAIN = bytes.fromhex("f9beb4d9")
MAX_MONEY = 21_000_000 * 100_000_000
P = (1 << 256) - (1 << 32) - 977


class Meta(NamedTuple):
    base: bytes
    count: int


class Coin(NamedTuple):
    txid: bytes
    index: int
    height: int
    coinbase: bool
    amount: int
    cls: str
    key: bytes | None


def read_header(f):
    if exact(f,5) != b"utxo\xff":
        raise Invalid("unknown snapshot magic")
    if exact(f,2) != b"\x02\x00":
        raise Invalid("unsupported snapshot version (expected 2)")
    if exact(f,4) != MAIN:
        raise Invalid("unknown snapshot network magic (expected Bitcoin mainnet)")
    return Meta(exact(f,32), U64.unpack(exact(f,8))[0])


def varint(f, maximum):
    v = 0
    while True:
        b = exact(f,1)[0]
        v = (v << 7) + (b & 127) + (b >> 7)
        if v > maximum:
            raise Invalid("snapshot VARINT exceeds field limit")
        if b < 128:
            return v


def amount(code):
    if not code:
        return 0
    digits, exponent = divmod(code - 1, 10)
    if exponent == 9:
        n = digits + 1
    else:
        ten, ones = divmod(digits, 9)
        n = ten * 10 + ones + 1
    sats = n * 10**exponent
    if sats > MAX_MONEY:
        raise Invalid("snapshot amount exceeds MAX_MONEY")
    return sats


def script(f):
    code = varint(f, 4_000_006)
    if code in (0,1):
        return ("p2pkh" if code == 0 else "p2sh"), exact(f,20)
    if code < 6:
        xb = exact(f,32)
        if code < 4:
            return "p2pk", bytes([code]) + xb
        x = int.from_bytes(xb,"big")
        rhs = (x**3 + 7) % P
        y = pow(rhs, (P+1)//4, P)
        if x >= P or y*y % P != rhs:
            raise Invalid("invalid compressed point for an uncompressed P2PK")
        if y % 2 != code % 2:
            y = P-y
        return "p2pk", b"\x04" + xb + y.to_bytes(32,"big")
    return classify(exact(f,code-6))


def coins(f, meta):
    read = lambda n: exact(f,n)
    remaining = meta.count
    while remaining:
        txid = f.read(32)
        if len(txid) != 32:
            raise Invalid(f"truncated snapshot: {remaining} coins missing from declared count")
        count = compact_from(read)
        if not 0 < count <= min(remaining, 4_000_000//9):
            raise Invalid("invalid transaction group size or snapshot coin count")
        seen = set()
        for _ in range(count):
            index = compact_from(read)
            if index > 0xffffffff or index in seen:
                raise Invalid("duplicate or invalid snapshot output index")
            seen.add(index)
            code = varint(f,0xffffffff)
            sats = amount(varint(f,(1 << 64)-1))
            cls, key = script(f)
            yield Coin(txid, index, code >> 1, bool(code & 1), sats, cls, key)
        remaining -= count
    if f.read(1):
        raise Invalid("trailing data: snapshot coin count disagrees with header")
