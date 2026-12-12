"""Bounded Bitcoin wire decoding. Hashes are reversed only at text interfaces."""
import hashlib
import struct
from typing import NamedTuple

U32 = struct.Struct("<I")
U64 = struct.Struct("<Q")
ZERO = bytes(32)


class Invalid(ValueError):
    pass


def dsha(value):
    return hashlib.sha256(hashlib.sha256(value).digest()).digest()


def exact(f, n):
    data = f.read(n)
    if len(data) != n:
        raise Invalid("truncated file")
    return data


def compact_from(read):
    prefix = read(1)[0]
    if prefix < 253:
        return prefix
    size = 1 << (prefix - 252)
    n = int.from_bytes(read(size), "little")
    if n < {2: 253, 4: 65536, 8: 1 << 32}[size]:
        raise Invalid("non-canonical CompactSize")
    return n


class Cursor:
    __slots__ = ("data", "pos")

    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        p = self.pos
        self.pos += n
        if self.pos > len(self.data):
            raise Invalid("truncated block")
        return self.data[p:self.pos]

    def count(self):
        # Almost every vector length in a block fits in the first byte.
        if self.pos < len(self.data) and self.data[self.pos] < 253:
            self.pos += 1
            return self.data[self.pos - 1]
        return compact_from(self.take)

    def vector(self):
        return self.take(self.count())


class Header(NamedTuple):
    hash: bytes
    prev: bytes
    merkle: bytes
    time: int


def header_from(raw):
    if len(raw) != 80:
        raise Invalid("truncated block header")
    return Header(dsha(raw), raw[4:36], raw[36:68], U32.unpack_from(raw, 68)[0])


class Vin(NamedTuple):
    prev: bytes
    index: int
    script: bytes
    witness: tuple


class Vout(NamedTuple):
    amount: int
    script: bytes


class Tx(NamedTuple):
    txid: bytes
    inputs: list
    outputs: list


def transaction(c):
    start = c.pos
    version = c.take(4)
    segwit = c.data[c.pos:c.pos+1] == b"\0"
    if segwit and c.take(2) != b"\0\x01":
        raise Invalid("invalid witness marker or flag")
    body = c.pos
    inputs = []
    for _ in range(c.count()):
        prev, index = c.take(32), U32.unpack(c.take(4))[0]
        inputs.append(Vin(prev, index, c.vector(), ()))
        c.take(4)  # sequence
    if not inputs:
        raise Invalid("empty transaction input vector")
    outputs = [Vout(U64.unpack(c.take(8))[0], c.vector()) for _ in range(c.count())]
    end = c.pos
    if segwit:
        populated = False
        for i, v in enumerate(inputs):
            stack = tuple(c.vector() for _ in range(c.count()))
            populated |= bool(stack)
            inputs[i] = Vin(v.prev, v.index, v.script, stack)
        if not populated:
            raise Invalid("superfluous witness serialization")
    lock = c.take(4)
    stripped = version + c.data[body:end] + lock if segwit else c.data[start:c.pos]
    return Tx(dsha(stripped), inputs, outputs)


def parse_block(raw):
    c = Cursor(raw)
    header = header_from(c.take(80))
    txs = [transaction(c) for _ in range(c.count())]
    if c.pos != len(raw) or not txs:
        raise Invalid("trailing bytes or empty block")
    layer = [t.txid for t in txs]
    while len(layer) > 1:
        if any(layer[i] == layer[i+1] for i in range(0,len(layer)-1,2)):
            raise Invalid("mutated merkle tree: duplicate siblings before padding")
        if len(layer) % 2:
            layer.append(layer[-1])
        layer = [dsha(layer[i] + layer[i+1]) for i in range(0, len(layer), 2)]
    if header.merkle != layer[0]:
        raise Invalid("block merkle root mismatch")
    return header, txs
