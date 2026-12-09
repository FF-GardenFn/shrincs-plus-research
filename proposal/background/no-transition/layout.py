"""Read the draft parameters, walk its wire layout, and check the published sizes."""
from pathlib import Path
import re

SPEC = (Path(__file__).resolve().parents[2] / "spec/SHRINCS.md").read_text()


def constant(name):
    return int(re.search(r"<!-- CONST START " + name + r" -->([0-9]+)<!--", SPEC)[1])


N = int(re.search(r"\| — \| `n` \| (\d+)", SPEC)[1])
K, A = map(constant, ("SPHX_FORS_COUNT", "SPHX_FORS_HEIGHT"))
D, H = map(constant, ("SPHX_LAYER_COUNT", "SPHX_XMSS_HEIGHT"))
LGW = constant("WOTS_TW_CHAIN_BITS")
M = (8 * N + LGW - 1) // LGW
C = ((M * ((1 << LGW) - 1)).bit_length() + LGW - 1) // LGW


def layout():
    cursor = 0

    def field(name, size):
        nonlocal cursor
        print(f"{cursor:4d}:{cursor+size:<4d}  {size:4d}  {name}")
        cursor += size

    field("SHRINCS indicator", 1)
    field("R", N)
    for i in range(K):
        field(f"FORS {i}: secret leaf input", N)
        field(f"FORS {i}: {A} siblings x {N}", A * N)
    for i in range(D):
        field(f"XMSS {i}: {M} message-chain values x {N}", M * N)
        field(f"XMSS {i}: {C} checksum-chain values x {N}", C * N)
        field(f"XMSS {i}: {H} siblings x {N}", H * N)
    fors = K * (A + 1) * N
    ht = D * (M + C + H) * N
    assert (fors, ht, cursor - 1, cursor) == tuple(map(constant, (
        "FORS_SIGNATURE_SIZE", "HYPERTREE_SIGNATURE_SIZE", "SPHX_SIGNATURE_SIZE",
        "SHRINCS_SL_SIGNATURE_SIZE")))
    print(f"FORS={fors}; hypertree={ht}; bare SLH={cursor-1}; SHRINCS={cursor}")
    sfn = constant("WOTS_C_CHAIN_COUNT") * N
    def sf(depth):
        return 1 + N + (min(depth, constant("FXMSS_INDEX_BITS")) + 7)//8 + 2 + sfn + depth*N
    limits = sf(1), sf(constant("FXMSS_HEIGHT"))
    assert limits == tuple(map(constant, ("SHRINCS_SF_SIGNATURE_SIZE_MIN",
                                          "SHRINCS_SF_SIGNATURE_SIZE_MAX")))
    print(f"FXMSS wrapped={limits[0]}..{limits[1]}")
    category = int(re.search(r"targeting NIST security category (\d+):", SPEC)[1])
    budget_bits = int(re.search(r"reduces this to 2<sup>(\d+)</sup>", SPEC)[1])
    assert "work-in-progress security proof" in SPEC
    print(f"draft targets (transcription only): category {category}, stateless budget 2^{budget_bits}")


if __name__ == "__main__":
    layout()
