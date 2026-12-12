"""Slow aggregate oracle driven by actual prevouts and explorer assembly."""
from collections import defaultdict
from datetime import datetime, timezone
from hashlib import sha256
from .truth import MANIFEST, NAMES, h160, key_kind, previous, sample, script_kind

OWN = "its own script was spent before"
AWAY = "the key was shown elsewhere"
TYPES = "p2wpkh p2pkh p2sh p2wsh p2pk p2tr nonstandard multisig witness_unknown p2a".split()


def key_aliases(k):
    # Enumerate encodings independently, using the explorer's bytes.
    forms = {k}
    if len(k) == 65:
        odd = k[64] % 2
        forms.update([bytes([2+odd])+k[1:33],b"\x04"+k[1:],bytes([6+odd])+k[1:]])
    for form in sorted(forms):
        d = h160(form)
        yield b"\x76\xa9\x14"+d+b"\x88\xac", key_kind(form)
        yield b"\0\x14"+d, key_kind(form)
        yield b"\xa9\x14"+h160(b"\0\x14"+d)+b"\x87", "wrapped-p2wpkh"


def embedded(asm):
    for v in asm.split():
        if not v.startswith("OP_"):
            yield from maybe_key(bytes.fromhex(v))


def maybe_key(data):
    try:
        key_kind(data)
    except ValueError:
        return
    yield from key_aliases(data)


def inner_keys(s):
    # Slow bytecode walk for raw tails without explorer disassembly.
    from io import BytesIO
    f = BytesIO(s)
    while op := f.read(1):
        size = op[0]
        if 76 <= size <= 78:
            width = {76:1,77:2,78:4}[size]
            word = f.read(width)
            if len(word) != width: return
            size = int.from_bytes(word,"little")
        elif size > 75:
            continue
        data = f.read(size)
        if len(data) != size: return
        yield from maybe_key(data)


def disclosures(v,prev):
    if prev:
        yield bytes.fromhex(v["prevout"]["scriptpubkey"]), prev[2]
    asm = v["scriptsig_asm"].split()
    yield from embedded(v["scriptsig_asm"])
    if asm and not asm[-1].startswith("OP_"):
        redeem = bytes.fromhex(asm[-1])
        yield b"\xa9\x14"+h160(redeem)+b"\x87", script_kind(v.get("inner_redeemscript_asm",""))
        yield from inner_keys(redeem)
    stack = [bytes.fromhex(x) for x in v.get("witness",[])]
    for data in stack: yield from maybe_key(data)
    if stack:
        if len(stack)>1 and stack[-1].startswith(b"\x50"): stack.pop()
        tail = stack[-1]
        program = b"\0\x20"+sha256(tail).digest()
        yield program,script_kind(v.get("inner_witnessscript_asm",""))
        yield b"\xa9\x14"+h160(program)+b"\x87","wrapped-p2wsh"
        yield from inner_keys(tail)


def observation_maps():
    paid, shown, own = {}, {}, set()
    def rank(kind):
        plain=["compressed","uncompressed","hybrid","wrapped-p2wpkh","wrapped-p2wsh","other"]
        if kind in plain: return (plain.index(kind),)
        words=kind.split("-")
        return (len(plain),int(words[3]),int(words[1]),words[4]!="all")
    def remember(s,h,kind):
        if s not in shown or (h,rank(kind)) < (shown[s][0],rank(shown[s][1])):
            shown[s]=(h,kind)
    for row in sorted(MANIFEST,key=lambda r:r["height"]):
        h = row["height"]
        for tx in sample(h):
            for o in tx["vout"]:
                s = bytes.fromhex(o["scriptpubkey"])
                paid.setdefault(s,h)
                if o["scriptpubkey_type"] == "p2pk":
                    for alias,kind in key_aliases(s[1:-1]):
                        remember(alias,h,kind)
                if o["scriptpubkey_type"] == "multisig":
                    for alias,kind in embedded(o["scriptpubkey_asm"]):
                        remember(alias,h,kind)
            for v in tx["vin"]:
                if not v["prevout"]:
                    continue
                prev = previous(v)
                if prev is not None:
                    # Attribute only the explorer's actual hashed prevout to
                    # own. Other script/key aliases can establish exposure.
                    own.add(bytes.fromhex(v["prevout"]["scriptpubkey"]))
                for s,kind in disclosures(v,prev):
                    remember(s,h,kind)
    return paid,shown,own


def tables(chosen):
    paid,shown,own = observation_maps()
    years = {r["height"]:datetime.fromtimestamp(r["time"],timezone.utc).year for r in MANIFEST}
    result = {name:defaultdict(lambda:[0,0]) for name in ("exposed-hashed","hashed-all","p2pk","by-type")}
    for cls in TYPES:
        result["by-type"][cls,] = [0,0]
    for h,tx,i in chosen:
        o = tx["vout"][i]
        s = bytes.fromhex(o["scriptpubkey"])
        typ = o["scriptpubkey_type"]
        cls = NAMES.get(typ,{"v1_p2tr":"p2tr"}.get(typ,typ))
        def add(name,*keys):
            cell = result[name][tuple(map(str,keys))]
            cell[0] += 1
            cell[1] += o["value"]
        add("by-type",cls)
        if cls == "p2pk":
            add("p2pk",years[h],"yes" if tx["vin"][0]["is_coinbase"] else "no",key_kind(s[1:-1]))
        if cls in NAMES.values():
            add("hashed-all",cls,"yes" if s in shown else "no",years[h])
            if s in shown:
                add("exposed-hashed",cls,years[paid[s]],shown[s][1],OWN if s in own else AWAY,years[h])
    return result
