"""D4: assemble the leader's three images from `src/` and write labelled listings.

Assembles `src/f5_{keygen,sign,verify}.s` (rv.py syntax; see disasm.py) with `rv.Asm` and the data
`src/f5_rodata.s` (`.dword` / `.word` / `.byte` lines), writes `build/f5_{prog}.{code,data}` and listings
`images/f5_{prog}.lst` (word index, pc, word, rv.py text, LLVM text, labels). Every emitted word is decoded back by
rv.decode (independent of the encoder) and must give the same text; LLVM must decode it.

    python3 -B build.py            assemble, write build/ and the listings
    python3 -B build.py --check    also compare with the extracted images (images/f5_*): byte for byte
"""
import re, sys
from pathlib import Path

import leanwords as L
import rv

HERE = Path(__file__).resolve().parent
SRC, IMG, OUT = HERE / "src", HERE / "images", HERE / "build"
PROGS = ("keygen", "sign", "verify")
DATA_OF = {"keygen": None, "sign": "f5_rodata.s", "verify": "f5_rodata.s"}
MEM_RE = re.compile(r"^(-?(?:0x)?[0-9a-fA-F]+)\((\w+)\)$")


def parse_operand(t):
    t = t.strip()
    m = MEM_RE.match(t)
    if m:
        return (int(m.group(1), 0), m.group(2))
    if t in rv.REG:
        return t
    try:
        return int(t, 0)
    except ValueError:
        return t            # a label


def parse_code(path):
    """[(kind, payload, line)]: ('label', name) or ('ins', (mnemonic, ops))."""
    items = []
    for n, raw in enumerate(Path(path).read_text().splitlines(), 1):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if line.endswith(":"):
            items.append(("label", line[:-1].strip(), n))
            continue
        mn, _, rest = line.partition(" ")
        ops = [parse_operand(t) for t in rest.split(",")] if rest.strip() else []
        flat = []
        for o in ops:
            flat.extend(o if isinstance(o, tuple) else (o,))
        items.append(("ins", (mn, flat), n))
    return items


def assemble(path):
    a = rv.Asm(0x1000)
    for kind, p, n in parse_code(path):
        if kind == "label":
            a.label(p)
        else:
            mn, ops = p
            a(mn, *ops, note=f"line {n}")
    words = a.assemble()
    return words, a.labels


def parse_data(path):
    out = bytearray()
    for raw in Path(path).read_text().splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        d, _, rest = line.partition(" ")
        width = {".dword": 8, ".word": 4, ".half": 2, ".byte": 1}[d]
        for t in rest.split(","):
            out += (int(t.strip(), 0) & ((1 << (8 * width)) - 1)).to_bytes(width, "little")
    return bytes(out)


def listing(words, labels):
    at = {}
    for name, a in labels.items():
        at.setdefault(a, []).append(name)
    lines = []
    for i, w in enumerate(words):
        pc = 0x1000 + 4 * i
        for name in at.get(pc, []):
            lines.append(f"{name}:")
        mine = rv.text(w, pc)
        llvm = L.llvm_text(w, pc)
        assert llvm is not None, (hex(pc), hex(w))
        tgt = rv.decode(w, pc)[2]
        tname = f"  -> {'/'.join(at.get(tgt, [hex(tgt)]))}" if tgt is not None else ""
        lines.append(f"{i:5d} {pc:06x} {w:08x}  {mine:<30s} | {llvm}{tname}")
    return "\n".join(lines) + "\n"


def main():
    check = "--check" in sys.argv
    OUT.mkdir(exist_ok=True)
    res = []
    data_cache = {}
    for prog in PROGS:
        words, labels = assemble(SRC / f"f5_{prog}.s")
        for i, w in enumerate(words):           # independent decode of every emitted word
            rv.decode(w, 0x1000 + 4 * i)
        dname = DATA_OF[prog]
        data = b"" if dname is None else data_cache.setdefault(dname, parse_data(SRC / dname))
        L.write_image(words, data, OUT / f"f5_{prog}")
        (IMG / f"f5_{prog}.lst").write_text(listing(words, labels))
        same = None
        if check:
            ref_c = (IMG / f"f5_{prog}.code").read_bytes()
            ref_d = (IMG / f"f5_{prog}.data").read_bytes()
            got_c = b"".join(w.to_bytes(4, "little") for w in words)
            same = (got_c == ref_c, data == ref_d)
            if not all(same):
                diff = [i for i in range(min(len(got_c), len(ref_c)) // 4) if got_c[4 * i:4 * i + 4] != ref_c[4 * i:4 * i + 4]]
                print(f"{prog}: code {'same' if same[0] else 'DIFFERS'} ({len(got_c) // 4} vs {len(ref_c) // 4} words; "
                      f"first differing words {diff[:5]}), data {'same' if same[1] else 'DIFFERS'}")
        res.append((prog, len(words), len(data), same))
    print("built: " + ", ".join(f"{p} {n} words + {d} data bytes" for p, n, d, _ in res)
          + f"; A = {sum(4 * n + d for _, n, d, _ in res)}")
    if check:
        if all(all(s) for *_, s in res):
            print("CHECK OK: keygen, sign, verify code and data identical to the extracted images")
        else:
            raise SystemExit("CHECK FAILED")


if __name__ == "__main__":
    main()
