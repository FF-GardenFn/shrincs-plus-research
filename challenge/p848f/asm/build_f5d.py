"""E3/E4: assemble the 2,848-byte dense images and list every patched word.

    python3 -B tables.py        (first: the tables, the patched legacy bytes, images/f5d_layout.json)
    python3 -B build_f5d.py     writes build/f5d_{keygen,sign,verify}.{code,data}, images/f5d_*.lst, fills the
                                patch list of LAYOUT.md, checks (last line BUILD_F5D OK)

Sources: keygen = the leader's src/f5_keygen.s (unchanged); sign = src/f5d_sign.s + src/f5d_dense.s; verify =
src/f5d_verify.s + src/f5d_dense.s. Data of sign and verify = build/f5d_tables.bin + alignment pad + STACK_ROOM zero
bytes + src/f5d_rodata.s (1,200 bytes). Checks: every word decodes (rv.py, LLVM); the leader's words are unchanged except
on lines marked PATCH in the source (each listed with its reason); every leader label keeps its address; no control
transfer in the leader's code targets word 0 (so the entry shim runs exactly once); the appended dense_eval words are
the same in both images; keygen is the leader's byte for byte; the data layout matches images/f5d_layout.json.
"""
import json, re
from pathlib import Path

import build as B
import leanwords as LW
import rv

HERE = Path(__file__).resolve().parent
SRC, IMG, OUT = HERE / "src", HERE / "images", HERE / "build"


def words_of(path):
    b = Path(path).read_bytes()
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


def assemble_concat(parts):
    text = "\n".join((SRC / p).read_text() for p in parts)
    tmp = OUT / ("_" + "_".join(p.replace(".s", "") for p in parts) + ".s")
    tmp.write_text(text)
    return B.assemble(tmp), tmp


def patch_reasons(path):
    """word index -> reason, from the `# <idx> <pc>  PATCH: <reason> (was `...`)` comments."""
    out = {}
    for line in Path(path).read_text().splitlines():
        m = re.search(r"#\s+(\d+) 0x[0-9a-f]+\s+PATCH: (.*)$", line)
        if m:
            out[int(m.group(1))] = m.group(2)
    return out


def fill_sections(sections):
    """Replace the text between `<!-- BEGIN name -->` and `<!-- END name -->` of LAYOUT.md."""
    lm = HERE / "LAYOUT.md"
    if not lm.exists():
        return
    t = lm.read_text()
    for name, rows in sections.items():
        b, e = f"<!-- BEGIN {name} -->", f"<!-- END {name} -->"
        if b in t and e in t:
            t = t[:t.index(b) + len(b)] + "\n" + "\n".join(rows) + "\n" + t[t.index(e):]
    lm.write_text(t)


def main():
    lay = json.loads((IMG / "f5d_layout.json").read_text())
    leader = json.loads((IMG / "labels.json").read_text())
    tables = (OUT / "f5d_tables.bin").read_bytes()
    legacy = B.parse_data(SRC / "f5d_rodata.s")
    assert len(tables) == lay["tables_bytes"] and len(legacy) == lay["legacy_bytes"]
    data = tables + bytes(lay["pad"] + lay["stack_room"]) + legacy
    assert len(data) == lay["data_bytes"] and 16 * (((1 << 24) - len(data)) // 16) == lay["data_base"]
    res, patches, dense = {}, [], {}
    for prog in ("keygen", "sign", "verify"):
        parts = ["f5_keygen.s"] if prog == "keygen" else [f"f5d_{prog}.s", "f5d_dense.s"]
        (words, labels), tmp = assemble_concat(parts)
        for i, w in enumerate(words):
            rv.decode(w, 0x1000 + 4 * i)
            assert LW.llvm_text(w, 0x1000 + 4 * i) is not None, (prog, i)
        old = words_of(IMG / f"f5_{prog}.code")
        reasons = patch_reasons(SRC / parts[0])
        for i, w in enumerate(old):
            if words[i] != w:
                assert i in reasons, (prog, i, rv.text(w, 0x1000 + 4 * i), rv.text(words[i], 0x1000 + 4 * i))
                patches.append((prog, i, 0x1000 + 4 * i, rv.text(w, 0x1000 + 4 * i), rv.text(words[i], 0x1000 + 4 * i),
                                w, words[i], reasons[i]))
            else:
                assert i not in reasons, (prog, i, "marked PATCH but unchanged")
        for name, a in leader["labels"][prog].items():           # every leader label at its address
            assert labels.get(name) == a, (prog, name, hex(a), labels.get(name))
        dec = {s["name"]: s for s in leader["slices"][prog]}.get("wots_eval_digest")
        for i, w in enumerate(old):                              # nothing in N's code jumps to word 0, or into the
            t = rv.decode(w, 0x1000 + 4 * i)[2]                  # old decoder body except its entry (its own words aside)
            assert t != 0x1000, (prog, i)
            if dec and t is not None and not (dec["word"] <= i < dec["word"] + dec["len"]):
                assert not (dec["addr"] < t < dec["addr"] + 4 * dec["len"]), (prog, i, hex(t))
        d = b"" if prog == "keygen" else data
        LW.write_image(words, d, OUT / f"f5d_{prog}")
        (IMG / f"f5d_{prog}.lst").write_text(B.listing(words, labels))
        res[prog] = dict(words=len(words), data=len(d), labels=labels)
        if prog != "keygen":
            a = labels["dense_eval"]
            dense[prog] = (a, words[(a - 0x1000) // 4:])
            res[prog]["appended"] = len(words) - len(old)
        else:
            assert words == old, "keygen changed"
    assert dense["sign"][1] == dense["verify"][1], "dense_eval differs between the images"
    nd = len(dense["sign"][1])
    A = sum(4 * r["words"] + r["data"] for r in res.values())
    # the layout record gains the code facts
    lay["code"] = {p: dict(words=r["words"], bytes=4 * r["words"] + r["data"]) for p, r in res.items()}
    lay["dense_eval"] = {p: dict(addr=dense[p][0], word=(dense[p][0] - 0x1000) // 4, words=nd) for p in dense}
    lay["new_labels"] = {p: {n: a for n, a in res[p]["labels"].items() if n not in leader["labels"][p]}
                         for p in ("sign", "verify")}
    lay["A"] = A
    lay["patches"] = [dict(image=p, word=i, pc=hex(pc), old=o, new=n, old_hex=f"{ow:08x}", new_hex=f"{nw:08x}", why=y)
                      for p, i, pc, o, n, ow, nw, y in patches]
    (IMG / "f5d_layout.json").write_text(json.dumps(lay, indent=1) + "\n")
    # LAYOUT.md patch list
    rows = ["| Image | Word | pc | Old | New | Why |", "|---|---|---|---|---|---|"]
    for p, i, pc, o, n, ow, nw, y in patches:
        rows.append(f"| {p} | {i} | {pc:#x} | `{o}` ({ow:08x}) | `{n}` ({nw:08x}) | {y} |")
    rows.append("")
    rows.append(f"Appended: `dense_eval` and its labels, {nd} words, at sign word {lay['dense_eval']['sign']['word']} "
                f"({dense['sign'][0]:#x}) and verify word {lay['dense_eval']['verify']['word']} ({dense['verify'][0]:#x}); "
                f"the same {nd} words in both images.")
    rows.append("")
    rows.append("| Legacy data offset | Address | Layer | Field | Old | New |")
    rows.append("|---|---|---|---|---|---|")
    for c in lay["legacy_changes"]:
        field = c["field"].replace("|", "&#124;")
        rows.append(f"| +{c['offset']} | {lay['legacy_base'] + c['offset']:#x} | {c['layer']} | {field} | {c['old']} | {c['new']} |")
    img = ["| Image | Code | Data | Bytes |", "|---|---|---|---|",
           f"| keygen | {res['keygen']['words']} words, the leader's, byte for byte | none (sp = 2^24) | "
           f"{4 * res['keygen']['words']:,} |"]
    for p in ("sign", "verify"):
        n0 = res[p]["words"] - res[p]["appended"]
        img.append(f"| {p} | {res[p]['words']:,} words = the leader's {n0:,} "
                   f"({sum(1 for x in patches if x[0] == p)} words patched) + `dense_eval` {nd} at word {n0:,} "
                   f"({dense[p][0]:#x}) | {len(data):,} | {4 * res[p]['words'] + len(data):,} |")
    sizes = " + ".join(f"{4 * r['words'] + r['data']:,}" for r in res.values())
    img += ["", f"A = {sizes} = **{A:,}**; every image is below 2^20 bytes."]
    dat = ["| Range | Bytes | Content |", "|---|---|---|",
           f"| [{lay['tables_lo']:#x}, {lay['tables_hi']:#x}) | {lay['tables_bytes']:,} | the dense tables, layers 0, 1, 2, 3, each: count block, then split block |",
           f"| [{lay['pad_lo']:#x}, {lay['stack_lo']:#x}) | {lay['pad']} | zero (pad) |",
           f"| [{lay['stack_lo']:#x}, {lay['stack_hi']:#x}) | {lay['stack_room']:,} | zero: the stack room |",
           f"| [{lay['legacy_base']:#x}, 0x1000000) | {lay['legacy_bytes']} | the leader's legacy bytes at their old address, "
           f"{len(lay['legacy_changes'])} dwords changed (section 4) |",
           "", f"D = {lay['data_bytes']:,} bytes; data base {lay['data_base']:#x}.", "",
           "| Layer | Rows | Stored columns in row i | count_base | Stride | split_base | u0..u1 (stored prefixes) | Bytes |", "|---|---|---|---|---|---|---|---|"]
    for b in lay["layers"]:
        dat.append(f"| {b['layer']} | {b['rows']} (i = 1..{b['rows']}) | 0..⌊i·{b['w'] - 1}/2⌋ | "
                   f"{b['count_base']:#x} | {b['stride']:,} | {b['split_base']:#x} | {b['u0']}..{b['u1']} ({b['m'] - 1}) | "
                   f"{b['count_bytes']:,} + {b['split_bytes']:,} = {b['count_bytes'] + b['split_bytes']:,} |")
    fill_sections({"patches": rows, "images": img, "data": dat})
    print(f"keygen {res['keygen']['words']} words (the leader's); sign {res['sign']['words']} words "
          f"(+{res['sign']['appended']}), verify {res['verify']['words']} words (+{res['verify']['appended']}); "
          f"data {len(data)} bytes at {lay['data_base']:#x} each; dense_eval {nd} words; "
          f"{sum(1 for x in patches if x[0] == 'sign')} sign and {sum(1 for x in patches if x[0] == 'verify')} verify "
          f"words patched, {len(lay['legacy_changes'])} legacy dwords; A = {A}")
    print("BUILD_F5D OK")


if __name__ == "__main__":
    main()
