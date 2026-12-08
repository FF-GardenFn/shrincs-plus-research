#!/usr/bin/env python3
"""Independent check: execute the *accepted verifier's* literal RV64 image on each Wide wire.

The interpreter knows the instructions used by this one image and RULES' HASH/HALT ABI.
It does not implement any signature algorithm, codec or frame constructor.
"""
import hashlib
import json
from pathlib import Path
import re
from time import perf_counter

from fixtures import INPUTS, VECTORS
import ref

IMAGE = (Path(__file__).resolve().parents[2] / "leader-2832/submission/ShrincsGolfCandidate/"
         "M167_2832/Machine/ImagesData.lean")
MASK = (1 << 64)-1


def image_data():  # Machine/Images.lean:18-23; Machine/ImagesData.lean:7-99,165-396
    src = IMAGE.read_text()
    def literals(name, bits):  # Machine/ImagesData.lean:99,396: chunks listed in increasing order
        chunks = re.findall(r"private def "+name+r"_(\d+)\s+:[^=]+:=\s*(.*?)(?=\n(?:private )?def )", src, re.S)
        parts = {int(i): [int(x, 16) for x in re.findall(r"0x([0-9a-f]+)#"+str(bits), body)] for i, body in chunks}
        order = re.search(r"\ndef "+name+r" :[^\n]*:= ([^\n]+)", src).group(1)
        return [v for i in re.findall(name+r"_(\d+)", order) for v in parts[int(i)]]
    code, data = literals("verifyCode", 32), bytes(literals("rodataBytes", 8))
    assert len(code) == 1580 and len(data) == 1040
    return code, data


def sext(n, bits):  # ShrincsGolf/Riscv.lean:76-107 (RV64 sign extension)
    return (n ^ (1 << (bits-1))) - (1 << (bits-1))


def image_verify(image, pk, msg, sig, answer):  # ShrincsGolf/Riscv.lean:126-159,164-181,204-223
    code, data = image
    mem = bytearray(1 << 24)
    base = (len(mem)-len(data)) & ~15
    mem[base:base+len(data)] = data
    assert (len(pk), len(msg), len(sig)) == (16, 32, 2832)
    mem[32:48], mem[48:80], mem[80:2912] = pk, msg, sig
    reg, pc = [0]*32, 0x1000
    reg[2] = base
    for _ in range(566400):  # accepted C bounds ordinary instructions as well
        assert pc % 4 == 0 and 0 <= (pc-0x1000)//4 < len(code)
        w = code[(pc-0x1000)//4]
        nxt, op, rd, f = pc+4, w & 127, (w >> 7) & 31, (w >> 12) & 7
        a, b, f7 = reg[(w >> 15) & 31], reg[(w >> 20) & 31], w >> 25
        imm = sext(w >> 20, 12)
        if op == 0x37:  # LUI
            reg[rd] = sext(w & 0xfffff000, 32)
        elif op == 0x6f:  # JAL
            offset = ((w >> 31) << 20 | (w & 0xff000) | ((w >> 20) & 1) << 11 |
                      ((w >> 21) & 1023) << 1)
            reg[rd], nxt = nxt, pc+sext(offset, 21)
        elif op == 0x67:  # JALR
            reg[rd], nxt = nxt, (a+imm) & ~1
        elif op == 0x63:  # BEQ/BNE/BGE/BLTU/BGEU
            offset = ((w >> 31) << 12 | ((w >> 7) & 1) << 11 |
                      ((w >> 25) & 63) << 5 | ((w >> 8) & 15) << 1)
            take = {0: a == b, 1: a != b, 5: sext(a, 64) >= sext(b, 64), 6: a < b, 7: a >= b}[f]
            nxt = pc+sext(offset, 13) if take else nxt
        elif op == 0x03:  # LD, LBU
            size = {3: 8, 4: 1}[f]
            addr = (a+imm) & MASK
            assert addr % size == 0 and addr+size <= len(mem)
            reg[rd] = int.from_bytes(mem[addr:addr+size], "little")
        elif op == 0x23:  # SD
            assert f == 3
            addr = (a+sext((w >> 25) << 5 | rd, 12)) & MASK
            assert addr % 8 == 0 and addr+8 <= len(mem)
            mem[addr:addr+8] = b.to_bytes(8, "little")
        elif op == 0x13:  # immediate ALU
            if f == 0: val = a+imm
            elif f == 1: val = a << (imm & 63)
            elif f == 4: val = a ^ imm
            elif f == 5: val = a >> (imm & 63)
            elif f == 6: val = a | imm
            elif f == 7: val = a & imm
            else: raise ValueError(hex(w))
            reg[rd] = val
        elif op == 0x33:  # register ALU and unsigned multiply/divide
            if (f7, f) == (0, 0): val = a+b
            elif (f7, f) == (32, 0): val = a-b
            elif (f7, f) == (0, 1): val = a << (b & 63)
            elif (f7, f) == (0, 3): val = int(a < b)
            elif (f7, f) == (0, 5): val = a >> (b & 63)
            elif (f7, f) == (0, 6): val = a | b
            elif (f7, f) == (1, 0): val = a*b
            elif (f7, f) == (1, 3): val = (a*b) >> 64
            elif (f7, f) == (1, 5): val = a//b if b else MASK
            elif (f7, f) == (1, 7): val = a % b if b else a
            else: raise ValueError(hex(w))
            reg[rd] = val
        elif w == 0x73:
            if reg[5] == 1:
                return reg[10] == 0
            assert reg[5] == 0
            src, n, dst = reg[10:13]
            assert src % 8 == dst % 8 == n % 64 == 0 and n and src+n <= len(mem) and dst+32 <= len(mem)
            mem[dst:dst+32] = answer(bytes(mem[src:src+n]))
        else:
            raise ValueError(f"unexpected instruction {w:x} at {pc:x}")
        reg[rd] &= MASK
        reg[0] = 0
        pc = nxt & MASK
    raise AssertionError("image did not halt")


def check_image(image, v, pk, msg, raw, sig_wide, backend, want):  # Machine/VerifyProof.lean:613-650
    expected, actual = [], []
    def recording(tape):  # RULES.md:69-79; compare full frames in order, including repeats
        def answer(frame):
            tape.append(frame)
            return backend(frame)
        return answer
    assert ref.verify(v, pk, msg, raw, recording(expected)) == want
    assert image_verify(image, pk, msg, sig_wide, recording(actual)) == want
    assert expected == actual
    return len(actual), sum(len(f)//64 for f in actual)


def main():  # docs/SPEC.md:59; Machine/VerifyProof.lean:613-650
    image, start = image_data(), perf_counter()
    for name in [*INPUTS, "constant-zero"]:
        zero = name == "constant-zero"
        obj = json.loads((VECTORS / ((name if zero else "sha256-"+name) + ".json")).read_text())
        msg = bytes.fromhex(obj["message"])
        backend = (lambda _: bytes(32)) if zero else (lambda frame: hashlib.sha256(frame).digest())
        for variant, rec in obj["variants"].items():
            raw, pk = bytes.fromhex(rec["signature"]), bytes.fromhex(rec["public_key"])
            # Expand the pilot with the SIGNER's original quotient byte. No reference decoding here.
            wide = (raw if variant == "accepted" else raw[:2565] +
                    bytes([rec["sign"]["authTopRem"] & 255]) + raw[2565:])
            assert hashlib.sha256(wide).hexdigest() == rec["sign"]["wide_sha256"]
            assert check_image(image, variant, pk, msg, raw, wide, backend, True) == (2302, 2322)
            bad_pk = bytes([pk[0] ^ 1]) + pk[1:]
            assert check_image(image, variant, bad_pk, msg, raw, wide, backend, False) == (2302, 2322)
        print(name + ": both verifier transcripts match the accepted image")
    print(f"Image differential: {perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
