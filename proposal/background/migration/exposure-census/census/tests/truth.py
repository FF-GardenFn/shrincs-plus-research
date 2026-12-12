"""Explorer-side oracle. Intentionally imports no code from the census."""
import hashlib
import json
import os
from pathlib import Path

INPUTS = Path(os.environ.get("CENSUS_INPUTS", Path(__file__).resolve().parents[3] / "inputs"))
MANIFEST = json.loads((INPUTS / "blocks/MANIFEST.json").read_bytes())
NAMES = {"p2pkh": "p2pkh", "v0_p2wpkh": "p2wpkh", "p2sh": "p2sh", "v0_p2wsh": "p2wsh"}


def sample(height):
    return json.loads((INPUTS / f"txjson/{height}.json").read_bytes())["txs"]


def h160(value):
    return hashlib.new("ripemd160", hashlib.sha256(value).digest()).digest()


def key_kind(key):
    if len(key) == 33 and key[0] in (2, 3):
        return "compressed"
    if len(key) == 65 and key[0] in (4, 6, 7):
        return "uncompressed" if key[0] == 4 else "hybrid"
    raise ValueError("explorer did not identify a public key")


def script_kind(asm):
    words = asm.split()
    if words[:2] == ["OP_0", "OP_PUSHBYTES_20"]:
        return "wrapped-p2wpkh"
    if words[:2] == ["OP_0", "OP_PUSHBYTES_32"]:
        return "wrapped-p2wsh"
    if words and words[-1] == "OP_CHECKMULTISIG" and words[0].startswith("OP_PUSHNUM_"):
        m, n = (int(words[i].split("_")[-1]) for i in (0, -2))
        keys = [bytes.fromhex(x) for x in words[2:-2:2]]
        if 1 <= m <= n == len(keys):
            family = "all-compressed" if all(key_kind(k) == "compressed" for k in keys) else "not-all-compressed"
            return f"multisig-{m}-of-{n}-{family}"
    return "other"


def previous(vin):
    """Ground truth: exact hash bytes come from the spent output, never the unlock."""
    prev = vin.get("prevout") or {}
    cls = NAMES.get(prev.get("scriptpubkey_type"))
    if cls is None:
        return None
    sc = bytes.fromhex(prev["scriptpubkey"])
    if cls == "p2pkh":
        return cls, sc[3:23], key_kind(bytes.fromhex(vin["scriptsig_asm"].split()[-1]))
    if cls == "p2wpkh":
        return cls, sc[2:], key_kind(bytes.fromhex(vin["witness"][-1]))
    if cls == "p2sh":
        return cls, sc[2:22], script_kind(vin.get("inner_redeemscript_asm", ""))
    return cls, sc[2:], script_kind(vin.get("inner_witnessscript_asm", ""))
