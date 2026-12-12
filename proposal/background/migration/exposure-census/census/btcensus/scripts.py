"""Find publications. Route labels describe the input shape; exposure requires a later exact match."""
import hashlib


def require_ripemd():
    try:
        hashlib.new("ripemd160")
    except (ValueError, TypeError) as e:
        raise ValueError("RIPEMD-160 is unavailable in this Python/OpenSSL build") from e


def h160(value):
    return hashlib.new("ripemd160", hashlib.sha256(value).digest()).digest()


def key_kind(key):
    if len(key) == 33 and key[0] in (2, 3):
        return "compressed"
    if len(key) == 65 and key[0] in (4, 6, 7):
        return "uncompressed" if key[0] == 4 else "hybrid"
    return None


def multisig(s):
    if not 37 <= len(s) <= 10_000 or s[-1] != 0xae:
        return None
    words = list(ops(s))
    if len(words) < 4 or words[-1][0] != 0xae:
        return None
    def number(word):
        op, data = word
        if op is not None and 81 <= op <= 96:
            return op-80
        return data[0] if op == 1 and 17 <= data[0] <= 20 else 0
    m, n = number(words[0]), number(words[-2])
    keys = [data for _,data in words[1:-2]]
    if 1 <= m <= n == len(keys) and all(k and key_kind(k) for k in keys):
        return m, n, keys
    return None


def script_kind(s, multi):
    if multi:
        m, n, keys = multi
        family = "all-compressed" if all(len(k) == 33 for k in keys) else "not-all-compressed"
        return f"multisig-{m}-of-{n}-{family}"
    if len(s) == 22 and s[:2] == b"\0\x14":
        return "wrapped-p2wpkh"
    if len(s) == 34 and s[:2] == b"\0\x20":
        return "wrapped-p2wsh"
    return "other"


def classify(s):
    n = len(s)
    if n == 25 and s[:3] == b"\x76\xa9\x14" and s[-2:] == b"\x88\xac":
        return "p2pkh", s[3:23]
    if n == 23 and s[:2] == b"\xa9\x14" and s[-1] == 0x87:
        return "p2sh", s[2:22]
    if n == 22 and s[:2] == b"\0\x14":
        return "p2wpkh", s[2:]
    if n == 34:
        if s[:2] == b"\0\x20":
            return "p2wsh", s[2:]
        if s[:2] == b"\x51\x20":
            return "p2tr", None
    if n in (35, 67) and s[0] == n-2 and s[-1] == 0xac and key_kind(s[1:-1]):
        return "p2pk", s[1:-1]
    if s == b"\x51\x02\x4e\x73":
        return "p2a", None
    if 4 <= n <= 42 and 0x51 <= s[0] <= 0x60 and s[1] == n-2:
        return "witness_unknown", None
    if multisig(s):
        return "multisig", None
    return "nonstandard", None


def ops(s):
    pos = 0
    while pos < len(s):
        op = s[pos]
        pos += 1
        if op <= 75:
            size = op
        elif op in (76, 77, 78):
            width = 1 << (op-76)
            if pos + width > len(s):
                yield None, None
                return
            size = int.from_bytes(s[pos:pos+width], "little")
            pos += width
        else:
            yield op, (b"\x81" if op == 79 else bytes([op-80]) if 81 <= op <= 96 else None)
            continue
        if pos + size > len(s):
            yield None, None
            return
        yield op, s[pos:pos+size]
        pos += size


OWN_SHAPE, ELSEWHERE = 1, 2


def encodings(k):
    yield k
    if len(k) == 65:
        parity = k[-1] & 1
        yield bytes([2 + parity]) + k[1:33]
        for prefix in (4, 6 + parity):
            if prefix != k[0]:
                yield bytes([prefix]) + k[1:]


class Publications:
    """Hash a byte string at most once per algorithm in this input or output."""
    __slots__ = ("facts", "sha_cache", "h160_cache")

    def __init__(self):
        self.facts = {}
        self.sha_cache = {}
        self.h160_cache = {}

    def sha(self, value):
        result = self.sha_cache.get(value)
        if result is None:
            self.sha_cache[value] = result = hashlib.sha256(value).digest()
        return result

    def hash160(self, value):
        result = self.h160_cache.get(value)
        if result is None:
            self.h160_cache[value] = result = hashlib.new("ripemd160", self.sha(value)).digest()
        return result

    def add(self, cls, digest, kind, flag):
        k = cls, digest, kind
        self.facts[k] = self.facts.get(k, 0) | flag

    def key(self, k, own=None):
        for encoded in encodings(k):
            kind = key_kind(encoded)
            digest = self.hash160(encoded)
            for cls in ("p2pkh", "p2wpkh"):
                self.add(cls, digest, kind, OWN_SHAPE if cls == own and encoded == k else ELSEWHERE)
            self.add("p2sh", self.hash160(b"\0\x14" + digest), "wrapped-p2wpkh", ELSEWHERE)

    def script(self, s, witness, own):
        multi = multisig(s)
        kind = script_kind(s, multi)
        flag = OWN_SHAPE if own else ELSEWHERE
        if witness:
            digest = self.sha(s)
            self.add("p2wsh", digest, kind, flag)
            self.add("p2sh", self.hash160(b"\0\x20" + digest), "wrapped-p2wsh", ELSEWHERE)
        else:
            self.add("p2sh", self.hash160(s), kind, flag)
        if len(s) >= 34:
            for _, push in ops(s):
                if push and key_kind(push):
                    self.key(push)


def input_facts(script, witness):
    pubs = Publications()
    last = None
    for _, push in ops(script):
        if last and key_kind(last):
            pubs.key(last)
        last = push
    if last is not None:
        key = key_kind(last)
        own_key = bool(key and not witness)
        if key:
            pubs.key(last, "p2pkh" if own_key else None)
        pubs.script(last, False, not own_key)
    if witness:
        own_key = not script and len(witness) == 2 and key_kind(witness[-1])
        for i, item in enumerate(witness):
            if key_kind(item):
                pubs.key(item, "p2wpkh" if own_key and i == 1 else None)
        tail = -2 if len(witness) >= 2 and witness[-1][:1] == b"\x50" else -1
        pubs.script(witness[tail], True, not script and not own_key)
    return pubs.facts


def input_candidates(script, witness):
    return input_facts(script, witness).keys()


def output_candidates(script, cls, key):
    pubs = Publications()
    if cls == "p2pk":
        pubs.key(key)
    elif cls == "multisig":
        for k in multisig(script)[2]:
            pubs.key(k)
    return pubs.facts.keys()
