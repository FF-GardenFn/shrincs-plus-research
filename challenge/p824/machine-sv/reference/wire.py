"""M167_2832/Wire.lean frames. All memory bytes, including zero fill, are hashed."""
from contextlib import contextmanager
from hashlib import sha256
from struct import Struct

U64 = (1 << 64) - 1
U128 = (1 << 128) - 1
PAIR = Struct("<QQ").pack
ONE = Struct("<QQQQ32x").pack
TWO = Struct("<QQQQQQ16x").pack


def sha256_answer(frame):  # concrete test answer for the abstract HASH oracle
    return sha256(frame).digest()


class Oracle:
    """Count invocations, even repeat inputs. A backend maps frame bytes to 32 bytes."""
    def __init__(self, answer=sha256_answer):  # Scheme.lean:35-51; RULES.md:69-79
        self.answer = answer
        self.calls = self.blocks = 0
        self.phases = {}

    def __call__(self, frame):  # Wire.lean:73; Riscv.lean:173-178,205-213
        n = len(frame)
        if not n or n % 64:
            raise ValueError("an oracle frame must contain whole, nonempty blocks")
        self.calls += 1
        self.blocks += n // 64
        ans = self.answer(frame)
        if not isinstance(ans, bytes) or len(ans) != 32:
            raise ValueError("an oracle answer must be 32 bytes")
        return int.from_bytes(ans, "little")

    @contextmanager
    def phase(self, name):  # Scheme.lean:46-52,61-65; nonoverlapping cost intervals
        c, b = self.calls, self.blocks
        try:
            yield
        finally:
            row = self.phases.setdefault(name, {"calls": 0, "blocks": 0})
            row["calls"] += self.calls - c
            row["blocks"] += self.blocks - b

    def counts(self):  # Scheme.lean:46-52; RULES.md:321-329
        return {"calls": self.calls, "blocks": self.blocks,
                "phases": {k: v.copy() for k, v in self.phases.items()}}


def header(tag, kind, layer, idx1, idx2, step=0, hi=0):  # Wire.lean:100-108
    return ((tag & 255) | (kind & 15) << 8 | (layer & 15) << 12 |
            (idx1 & 4095) << 16 | (idx2 & 31) << 28 | (step & 127) << 33 |
            (hi & 0xffffff) << 40)


def bgs_addr(pos, owner, bucket=0):  # Wire.lean:110-111
    return (pos & ((1 << 40)-1)) | (bucket & 255) << 40 | (owner & 65535) << 48


def chain_frame(base_header, addr, step, node):  # Wire.lean:193-201,209-210
    # base_header is packHdr0 with step = hiMask = 0; bit 128 goes in the header.
    return ONE(base_header | (step & 127) << 33 | (node >> 128) << 40, addr,
               node & U64, (node >> 64) & U64)


def two_nodes(kind, layer, addr, idx, depth, left, right):  # Wire.lean:122,186-198,203-204,212-220
    hi = (left >> 128) | (right >> 128) << 1
    return TWO(header(0, kind, layer, idx, depth, hi=hi), addr,
               left & U64, (left >> 64) & U64, right & U64, (right >> 64) & U64)


def wots_leaf(layer, tree, leaf, ends):  # Wire.lean:193-198,206-207; Params.lean:289
    hi = sum((n >> 128) << i for i, n in enumerate(ends))
    prefix = PAIR(header(0, 1, layer, leaf, 0, hi=hi), tree)
    return (prefix + b"".join((n & U128).to_bytes(16, "little") for n in ends)).ljust(384, b"\0")


def prf(bgs, layer, addr, idx1, idx2, seed):  # Wire.lean:222-234
    return ONE(header(1, int(bgs), layer, idx1, idx2), addr, seed & U64, seed >> 64)


def message_frame(tag, value, msg):  # Wire.lean:236-257 (tag 2: skPrf; tag 3: r96)
    return tag.to_bytes(8, "little") + value.to_bytes(16, "little") + msg + bytes(8)


def hwots(layer, tree, leaf, ctr, left, right):  # Wire.lean:260-274; distinct header!
    word = (4 | (layer & 15) << 8 | (leaf & 4095) << 12 | (ctr & 0xffffff) << 24 |
            (left >> 128) << 48 | (right >> 128) << 49)
    return TWO(word, tree, left & U64, (left >> 64) & U64, right & U64, (right >> 64) & U64)


def merkle(ans):  # Params.lean:100-102 (not ans % M)
    return (ans & ((1 << 120)-1)) | (((ans >> 128) & U64) % 136) << 120


def chain_node(ans, step1=False):  # Params.lean:92-98
    return (ans & ((1 << 121)-1)) | (((ans >> 128) & U64) % (146 if step1 else 136)) << 121
