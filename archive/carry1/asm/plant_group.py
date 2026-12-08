"""Planted defects for test_group.py: five mutants of the group test image, each must make the tests fail.

    python3 -B plant_group.py [--work DIR]       (default DIR: ./work/carry1-asm/plant)

Mutants: the donor's V and nhalf constants with the leader's tables expected; check_hwots_carry accepting
q = K*T on the direct path; nhalf = floor(V/2) on layers 0, 1 (the parity hazard); unrank_half1's shift reading
the wrong byte; the DP build capping rows at V - 1. Last line: ALL 5 PLANTED DEFECTS CAUGHT.
"""
from pathlib import Path
import argparse, subprocess, sys
import rv, fragments as F, build as B, leanwords as L

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", default="./work/carry1-asm/plant")
    work = Path(ap.parse_args().work)
    work.mkdir(parents=True, exist_ok=True)
    A, G = B.group_image(F.LEADER)
    words, lab = list(A.words), A.labels
    gend = lab["wots_unrank"] + 4 * F.sizes(G)["wots_unrank"]

    def find(lo, hi, text):
        for i in range((lo - B.BASE) // 4, (hi - B.BASE) // 4):
            if rv.text(words[i], B.BASE + 4 * i) == text or (text == "bgeu*" and rv.decode(words[i], 0)[0] == "bgeu"):
                return i
        raise SystemExit(f"{text} not found")

    def mut(i, w):
        m = list(words)
        m[i] = w
        return m

    muts = {
        "donor_V_nhalf": list(B.group_image(F.DONOR)[0].words),
        "check_no_late_reject": mut(find(lab["chc_ge"], lab["chc_ok"], "bgeu*"), 0x00000013),
        "nhalf_floor": mut(find(lab["wots_unrank"], gend, "addi s6, zero, 261"), rv.enc_i(260, 0, 0, rv.REG["s6"], 0x13)),
        "uh1_shift": mut(find(lab["unrank_half1"], lab["wots_unrank"], "lbu t2, -1(t1)"),
                         rv.enc_i(0, rv.REG["t1"], 4, rv.REG["t2"], 0x03)),
        "build_V_minus_1": mut(find(lab["wots_build_dp"], lab["divmod128_64"], "addi s2, zero, 521"),
                               rv.enc_i(520, 0, 0, rv.REG["s2"], 0x13)),
    }
    caught = 0
    for name, ws in muts.items():
        assert ws != words
        d = work / name
        d.mkdir(exist_ok=True)
        L.write_image(ws, b"", d / "group")
        p = subprocess.run([sys.executable, "-B", str(HERE / "test_group.py"), "--img", str(d), "--work", str(work / "w"),
                            "--n", "120", "--stress", "0"], capture_output=True, text=True, cwd=HERE)
        ok = "ALL GROUP TESTS PASSED" in p.stdout
        caught += not ok
        print(f"{name:22s} {'NOT CAUGHT' if ok else 'caught'}: {(p.stderr.strip().splitlines() or ['?'])[-1][:120]}")
    assert caught == len(muts), "a planted defect was not caught"
    print(f"ALL {caught} PLANTED DEFECTS CAUGHT")


if __name__ == "__main__":
    main()
