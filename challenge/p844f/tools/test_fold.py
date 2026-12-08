"""Changed from submission ecd2db1d: check both folded decoder images against the logical rank model.

Run with python3 -B tools/test_fold.py. Calls include the original entry jump and return.
"""
import json
import math
import random
import re
import struct
import subprocess
import tempfile
from pathlib import Path

import fold_images as gen
import dense_ref as model
import unit_dense as unit

CYCLES = (7445, 8447, 9729, 13095)


def check_tables(data, lay):
    # Coefficient of x^j in (1 + x + ... + x^(w-1))^i by inclusion-exclusion,
    # independent of both the model's recurrence and the generator's fold.
    def count(w, i, j):
        return sum((-1)**k * math.comb(i, k) * math.comb(j-w*k+i-1, i-1)
                   for k in range(min(i, j//w)+1))

    base = lay["data_base"]
    def read(addr, size=8):
        assert base <= addr and addr + size <= lay["tables_hi"] and addr % 8 == 0
        return int.from_bytes(data[addr-base:addr-base+size], "little")

    probes = prefixes = desc = 0
    for sh, b in zip(model.LAYERS, lay["layers"]):
        cb, sb = b["count_base"], b["split_base"]
        end = cb + 32 * sh.b
        for i in range(1, sh.b+1):
            v = cb + 32*i
            hi, mid, forward, back = (read(v-32+8*f) for f in range(4))
            row, z = end, i*(sh.w-1)
            end += 8*(z//2+1)
            assert (hi, mid, forward, back) == (v+8*z, v+8*(z//2), row-v, row+v+8*z)
            desc += 1
            for j in range(max(sh.U, z)+2):
                q = v + 8*j
                if q > hi:
                    got = 0
                else:
                    p = forward + q if q <= mid else back - q
                    assert row <= p < end
                    got = read(p)
                assert got == count(sh.w, i, j), (b["layer"], i, j)
                probes += 1
        assert end == sb
        h = 0
        for k in range(sh.m):
            u = sh.u0+k
            h += count(sh.w, sh.a, u) * count(sh.w, sh.b, sh.s-u)
            if k+1 < sh.m:
                assert read(sb+16*k, 16) == h
                prefixes += 1
        assert h == sh.C and sb+16*(sh.m-1) == base+b["split_off"]+b["split_bytes"]
    print(f"{desc} descriptors, {probes} logical count probes and {prefixes} physical prefixes checked")


def check_costs(legacy):
    # Apply the proof's instruction costs to the fields read by the program.
    oracle = 130
    layer_steps, layer_cycles, blocks = [], [], 0
    sign_steps, sign_cycles = 200, 200
    for l, depth in enumerate((9, 9, 9, 10)):
        fields = struct.unpack_from("<16Q", legacy, 128*l)
        h, n, length, w = fields[:4]
        m, target, cap = fields[9] >> 32, fields[10], fields[13]
        assert m <= 1 << depth
        steps = 683 + 12*depth + 20*(length-2) + 14*target
        cycles = steps + 18
        assert cycles == CYCLES[l]
        chains = length*(w-1)-target
        layer_steps.append(2340 + steps + 27*chains)
        layer_cycles.append(5170 + cycles + (35+oracle)*chains)
        blocks += 7 + chains + h
        leaf_st = 250 + length*(120+27*w)
        leaf_cy = 300 + 6*oracle + length*(140+(36+oracle)*w)
        tree_st = n*(leaf_st+25+120) + 20
        tree_cy = n*(leaf_cy+25+120+oracle) + 20
        win_st, win_cy = leaf_st+60*cap+steps, leaf_cy+200*cap+cycles
        sign_steps += win_st+tree_st+100
        sign_cycles += win_cy+tree_cy+100
        if l == 3:
            assert (win_st+500, win_cy+800) == (251711727, 839107655)
    assert (sign_steps, sign_cycles) == (1844001446, 6338282512)
    ht_verify_steps = sum(layer_steps)+28
    assert (ht_verify_steps, sum(layer_cycles), blocks) == (94958, 346166, 1803)
    assert sum(layer_cycles) <= 360000
    # Unpack through H_MSG, gate hook through BGS, then the HT call and exit.
    verify_steps = (4+43000+1+25+1) + (1+11+16+1+1+6500+1+26000) + (1+ht_verify_steps+3)
    assert verify_steps == 170524
    through_hash = 4 + 51000 + 1 + 25 + oracle
    through_bgs = through_hash + 1 + 11 + 16 + 1 + 1 + 7000 + 1 + 100000
    total = through_bgs + 1 + 365000 + 3 + 1  # HT call, contract, exit, HALT
    assert total == 523196 <= 568800
    # Sign fuel before HALT: table build, PRF, salt walk, BGS, HT, pack.
    cap = 1 << 25
    st_stages = [4+10240000, 20+1, 12+48*cap+4, 5+1+6500+1+73000000,
                 1+sign_steps, 1+1+38000+2]
    cy_stages = [4+59700000, 20+oracle, 12+183*cap+4, 5+1+7000+1+350000000,
                 1+sign_cycles, 1+1+42000+2]
    assert [sum(st_stages[i:]) for i in range(6)] == [
        3537898735, 3527658731, 3527658710, 1917045958, 1844039451, 38004]
    assert sum(cy_stages) == 12888492750 and sum(cy_stages)+1 < 1 << 36
    print(f"Verifier layers {layer_cycles}, sum {sum(layer_cycles)}/360000; including HALT {total}/568800")


def run(exe, *args):
    p = subprocess.run([str(arg) for arg in (exe, *args)], capture_output=True, text=True, check=True)
    return json.loads(p.stdout.strip().splitlines()[-1])


def check_shim(exe, code, data, dest, work):
    snap = work/"shim.snap"
    r = run(exe, "bare", code, data, "-", "--snap", dest, 0, 0, snap, "--stop-pc", dest+4, "--max-cycles", 8)
    assert r["status"] == "stop" and r["pc"] == dest+4
    call, cycles, ra, sp, *_ = snap.read_text().split()
    assert (int(call), int(cycles), int(ra, 16), int(sp, 16)) == (0, 4, 0x1004, gen.P.LEGACY_BASE)


def batch(exe, work, words, data, entry, dense, rng, l, vecs):
    sh = model.LAYERS[l]
    assert len(vecs) >= 4000
    start = 0x1000+4*len(words)
    code = work/"driver.code"
    code.write_bytes(gen.packed(words + unit.driver(start, entry)))
    blob = bytearray(struct.pack("<Q56x", len(vecs)))
    digests = set()
    for layer, x, flag, t, _ in vecs:
        digest = unit.answer_for(rng, x)
        digests.add(digest)
        blob += digest + struct.pack("<4Q", layer, flag, t, unit.SENT)
    assert len(digests) == len(vecs)
    assert unit.VEC + len(blob) <= unit.OUT and unit.OUT + len(vecs)*unit.STRIDE < 0xfec200
    inp, out, measure, writes = (work/name for name in ("input", "output", "measure", "writes"))
    inp.write_bytes(blob)
    r = run(exe, "bare", code, data, "-", "--pc", start, "--load", unit.VEC, inp, "--dump", unit.OUT,
            unit.STRIDE*len(vecs), out, "--measure", entry, unit.CLOB, measure, "--wlog", dense, start, writes,
            "--max-cycles", 100_000_000)
    assert (r["status"], r["exit"], r["open_measures"]) == ("halt", 0, 0)
    assert writes.read_text().split() == ["1500", f"{0x1500+8*sh.L:x}"]
    results, timing = out.read_bytes(), measure.read_text().splitlines()
    assert len(results) == len(vecs)*unit.STRIDE and len(timing) == len(vecs)
    valid = good_max = bad_max = 0
    for i, ((layer, x, flag, t, kind), line) in enumerate(zip(vecs, timing)):
        ok, label, digits = model.decode(layer, x % (1 << 64), x >> 64)
        if flag and label != t:
            ok = False
        expected = (int(ok), label if ok else 0, t)
        expected += tuple(digits) + (unit.SENT,)*(32-sh.L) if ok else (unit.SENT,)*32
        assert struct.unpack_from("<35Q", results, i*unit.STRIDE) == expected, (l, kind, x, flag, t)
        cyc, steps, regs = map(int, line.split())
        assert regs == 0 and cyc <= (CYCLES[l] if ok else 47) and steps <= (CYCLES[l]-18 if ok else 38)
        if ok:
            valid += 1
            good_max = max(good_max, cyc)
        else:
            bad_max = max(bad_max, cyc)
    return valid, good_max, bad_max


def main():
    outputs, _, data, lay = gen.generate()
    for name, contents in outputs.items():
        assert (gen.SUB/gen.M/name).read_text() == contents, name
    image_file = gen.SUB/gen.M/"Images.lean"
    images = gen.leanwords.word_lists(image_file)
    addr = gen.leanwords.autolayout_abbrevs(gen.SUB/gen.M/"AutoLayout.lean")
    reference = gen.leanwords.word_lists(gen.ROOT/"ref/folded"/gen.M/"AutoLayout.lean")["CODE_dense_eval"]
    assert len(reference) == 157
    assert all(images[p+"Code"][gen.PREFIX[p][1]:] == reference for p in ("sign", "verify"))
    claim = json.loads((gen.SUB/"claim.json").read_text())
    assert (claim["S"], claim["C"], claim["A"]) == (2844, 568800, lay["A"])
    assert claim["layout"] == {"message": 48, "secret_key": 0, "public_key": 32, "signature": 80}
    legacy = gen.leanwords.byte_list("rodataBytes", image_file)
    assert legacy == data[-gen.P.LEGACY_BYTES:]
    assert data[lay["tables_hi"]-lay["data_base"]:-len(legacy)] == bytes(256)
    check_tables(data, lay)
    check_costs(legacy)
    frames = {key: int(value, 16) for path in (gen.SUB/gen.M).glob("*.lean")
              for key, value in re.findall(r"(?:abbrev|def) (\w+_SP_FRAME) : Word := 0x(\w+)#64", path.read_text())}
    assert len(frames) == 8 and all(lay["stack_lo"] <= x < lay["stack_hi"] for x in frames.values())
    assert min(frames.values()) == frames["WL_SP_FRAME"] == lay["stack_hi"]-240
    print(f"{len(frames)} stack-frame constants inside the reserved bytes; minimum clearance {min(frames.values())-lay['stack_lo']}")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        exe, dat = work/"f5run", work/"data"
        dat.write_bytes(data)
        subprocess.run(["cc", "-O2", "-Wno-deprecated-declarations", "-o", str(exe), str(gen.ASM/"f5run.c")], check=True)
        total = 0
        for prog, seed in (("sign", 2844), ("verify", 568800)):
            p, _ = gen.PREFIX[prog]
            words = images[prog+"Code"]
            code = work/(prog+".code")
            code.write_bytes(gen.packed(words))
            check_shim(exe, code, dat, addr[p+"_PC_"+("gc_tb" if prog == "sign" else "unpack_sig")], work)
            rng = random.Random(seed)
            vectors = unit.vectors(rng, n_random=2000)
            for l in range(4):
                vecs = [v for v in vectors if v[0] == l]
                valid, hi, lo = batch(exe, work, words, dat, addr[p+"_PC_wots_eval_digest"],
                                      addr[p+"_PC_dense_eval"], rng, l, vecs)
                total += len(vecs)
                print(f"{prog} layer {l}: {len(vecs)} calls, {valid} accepted; max cycles {hi} accepted, {lo} rejected", flush=True)
        print(f"{total} calls passed; both entry shims passed")


if __name__ == "__main__":
    main()
