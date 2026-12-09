"""Rebuild the draft's stateful figures, including SHA-256 padding."""
from pathlib import Path
import re


SPEC = Path(__file__).resolve().parents[2] / "spec/SHRINCS.md"
PARAM = {k: int(v) for k, v in re.findall(
    r"<!-- CONST START (\w+) -->(\d+)<!-- CONST END \1 -->", SPEC.read_text())}
N = 16
L = PARAM["WOTS_C_CHAIN_COUNT"]
W = 1 << PARAM["WOTS_C_CHAIN_BITS"]
HEIGHT = PARAM["FXMSS_HEIGHT"]
INDEX = PARAM["FXMSS_INDEX_BITS"]
SUM = (L * (W - 1) + 1) // 2  # this parameter set has no partial digit
assert L * PARAM["WOTS_C_CHAIN_BITS"] == 8 * N


def blocks(message_bytes):
    """SHA-256 block count (0x80 padding, 8-byte length). Also works after a midstate."""
    return (message_bytes + 9 + 63) // 64


BOUND = 2 + N + 32  # empty context, sl_root, 32-byte caller message
POS = 1 + INDEX // 8
MSG = blocks(3 * N + POS + BOUND) + blocks(2 * N + 32 + POS)
ADRS = 22
TIPS = blocks(ADRS + L * N)
STEP = blocks(ADRS + N)
JOIN = blocks(ADRS + 2 * N)
GRIND = blocks(10 + 32 + 8 + 2)
VERIFY_STEPS = L * (W - 1) - SUM
LEAF = L * (STEP + (W - 1) * STEP) + TIPS  # PRF and F each cost one


def size(d):
    return 1 + N + (min(d, INDEX) + 7) // 8 + 2 + N * L + N * d


def verify(d):
    return MSG + GRIND + VERIFY_STEPS * STEP + TIPS + d * JOIN


if __name__ == "__main__":
    assert SUM == PARAM["WOTS_C_CONSTANT_SUM"]
    print(f"n={N} w={W} chains={L} sum={SUM} chain_bytes={N * L}")
    print(f"verify: H_msg_sf={MSG} H_grind={GRIND} F={VERIFY_STEPS * STEP}"
          f" T_sf={TIPS} H={JOIN} per level; full keygen WOTS leaf={LEAF}")
    for suffix, d in [("MIN", 1), ("MAX", HEIGHT)]:
        assert size(d) == PARAM["SHRINCS_SF_SIGNATURE_SIZE_" + suffix]
        assert verify(d) == PARAM["STATEFUL_VERIFY_COMPRESSIONS_" + suffix]
        print(f"depth={d} size={size(d)} verify={verify(d)} C/B={verify(d)/size(d):.6f}")
    print(f"growth: path={N * (HEIGHT-1)} index={(INDEX+7)//8-1}"
          f" total={size(HEIGHT)-size(1)} verify={verify(HEIGHT)-verify(1)}")
