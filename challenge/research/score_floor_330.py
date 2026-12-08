"""Size floors for two unchanged wire layouts; no assumption about signer reachability."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import re
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from sparsejoint.wire import PAY


def main():
    pin = json.loads((ROOT / "sources/PROMOTION-2897-330.json").read_text())
    archive = ROOT / "sources" / pin["archive"]
    assert sha256(archive.read_bytes()).hexdigest() == pin["archive_sha256"]
    with tarfile.open(archive) as tar:
        base = "shrincs.golf-" + pin["promoted"] + "/"
        params = tar.extractfile(base + "submission/ShrincsGolfCandidate/Bgs4/Params.lean").read().decode()
        claim = json.load(tar.extractfile(base + "submission/claim.json"))
        rules = tar.extractfile(base + "RULES.md").read().decode()
    assert claim == pin["claim"]

    def literal(name, args=""):
        return int(re.search(r"^def " + name + args + r"\s*:\s*Nat := (\d+)\s*$", params, re.M)[1])

    def rule(name):
        return int(re.search(r"\| `" + name + r"` \| ([\d,]+) ", rules)[1].replace(",", ""))

    public = literal("PUB_BYTES")
    assert public == claim["S"]
    target = public - 1
    cap = target * rule("VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR") // rule("VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR")
    slots, chains, merkle = (literal(s + "_SLOTS") for s in ("STEP1", "CHAIN", "MERKLE"))
    raw = literal("R_BITS") + sum(n * literal(s + "_WIRE_LO") for n, s in zip((slots, chains, merkle), ("STEP1", "CHAIN", "MERKLE")))
    hi = literal("STEP1_HI") ** slots * literal("WIRE_HI") ** (chains + merkle)
    radix = literal("htWireRadix", r" \(_l : Nat\)")
    counters = radix ** literal("D_LAYERS")
    needed = raw + (hi * counters - 1).bit_length()
    permitted = 2 ** (8 * target - raw) // hi
    assert permitted < counters and needed == 8 * public
    equal_radix = isqrt(isqrt(permitted))
    assert equal_radix ** 4 <= permitted < (equal_radix + 1) ** 4
    replay = json.loads((ROOT / "sparsejoint/vectors/receipt.json").read_text())
    observed = {n: v["verify"]["blocks"] for n, v in replay["vectors"].items()}
    assert PAY > 8 * target and min(observed.values()) > cap
    return {
        "command": "python3 -B research/score_floor_330.py",
        "promoted_revision": pin["promoted"], "promoted_bytes": public,
        "strict_target_bytes": target, "target_compression_ceiling": cap,
        "sparsejoint": {
            "unchanged_authentication_bits": PAY,
            "bytes_even_if_counters_were_free": (PAY + 7) // 8,
            "prefix_bits_over_target": PAY - 8 * target,
            "measured_compressions": observed,
            "scope": "Fixed prefix as serialized and the two saved verifier runs."
        },
        "promoted_wire": {
            "raw_bits": raw, "radix_141_digits": slots, "radix_67_digits": chains + merkle,
            "counter_radix": radix, "declared_counter_tuple_count": counters,
            "bits_for_full_cartesian_product": needed, "minimum_bytes": (needed + 7) // 8,
            "max_counter_tuples_at_target_with_original_node_digits": permitted,
            "max_equal_radix_for_four_counters_at_target": equal_radix,
            "scope": "Lossless encoding of all declared field combinations; does not assert every tuple is signed or rule out a new scheme."
        }
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
