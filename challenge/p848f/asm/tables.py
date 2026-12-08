"""Folded count rows and split prefixes for the 2,848-byte dense images.

Each layer starts with one four-word descriptor per row, followed by the
64-bit counts through its midpoint. Split prefixes are 128-bit little-endian;
the last logical prefix is implicit. The legacy rows follow the stack room.

    python3 -B tables.py
"""
import json
from pathlib import Path

import dense_ref as D
import params as PR

HERE = Path(__file__).resolve().parent
MEM = 1 << 24
LEGACY_BASE = PR.LEGACY_BASE
LEGACY_BYTES = PR.LEGACY_BYTES
STACK_ROOM = PR.STACK_ROOM


def layer_tables(sh, cb):
    desc, body = bytearray(), bytearray()
    for i in range(1, sh.b + 1):
        z = i * (sh.w - 1)
        v = cb + PR.FOLD_STRIDE * i
        r = cb + PR.FOLD_STRIDE * sh.b + len(body)
        for x in (v + 8*z, v + 8*(z//2), r - v, r + v + 8*z):
            desc.extend(x.to_bytes(8, "little"))
        for j in range(z//2 + 1):
            body.extend(sh.n(i, j).to_bytes(8, "little"))
    return bytes(desc + body), b"".join(x.to_bytes(16, "little") for x in sh.H[:-1])


def layout():
    blocks, size = [], 0
    for l, sh in enumerate(D.LAYERS):
        nc = PR.FOLD_STRIDE * sh.b + 8 * sum(i * (sh.w - 1) // 2 + 1 for i in range(1, sh.b + 1))
        ns = 16 * (sh.m - 1)
        blocks.append(dict(layer=l, count_off=size, count_bytes=nc, split_off=size + nc,
                           split_bytes=ns, rows=sh.b, cols=sh.U + 1, stride=PR.FOLD_STRIDE, u0=sh.u0,
                           u1=sh.u1, m=sh.m, a=sh.a, b=sh.b, L=sh.L, w=sh.w, s=sh.s, P=sh.P, TC=sh.T * sh.C))
        size += nc + ns
    PAD = (-(size + STACK_ROOM + LEGACY_BYTES)) % 16
    total = size + PAD + STACK_ROOM + LEGACY_BYTES
    base = MEM - total
    assert base % 16 == 0 and base + size + PAD + STACK_ROOM == LEGACY_BASE
    parts = []
    for b, sh in zip(blocks, D.LAYERS):
        b["count_base"] = base + b["count_off"]
        b["split_base"] = base + b["split_off"]
        c, s = layer_tables(sh, b["count_base"])
        assert (len(c), len(s)) == (b["count_bytes"], b["split_bytes"])
        assert b["count_base"] % 8 == b["split_base"] % 8 == 0
        parts.extend((c, s))
    tables = b"".join(parts)
    lay = dict(pad=PAD, data_base=base, data_bytes=total, tables_lo=base, tables_hi=base + len(tables), tables_bytes=len(tables),
               pad_lo=base + len(tables), stack_lo=base + len(tables) + PAD, stack_hi=LEGACY_BASE,
               stack_room=STACK_ROOM, legacy_base=LEGACY_BASE, legacy_bytes=LEGACY_BYTES, layers=blocks)
    return lay, tables


# legacy layer row fields (dword index in the 128-byte row) taken over by the dense decoder
ROW_FIELDS = {4: "T*C low word", 5: "T*C high word", 6: "count table base address", 7: "split table base address",
              8: "count descriptor stride (bytes)", 9: "u0 (low 32 bits) | m << 32", 10: "S (target sum)",
              11: "P (dense label width)"}


def patched_rodata(lay):
    """The leader's src/f5_rodata.s with the dense fields replaced; returns (text, bytes, list of changes)."""
    src = (HERE / "src/f5_rodata.s").read_text().splitlines()
    out, changes, data = [], [], bytearray()
    for line in src:
        s = line.strip()
        if not s.startswith(".dword"):
            out.append(line.replace("rodataBytes` of Images.lean", "rodataBytes` of the leader's Images.lean, patched by "
                                    "tables.py for the dense decoder,") if "rodata: the 848" in line else line)
            continue
        val = int(s.split()[1], 0)
        off = int(line.split("+")[1].split()[0])
        new = val
        if off < 512:
            l, f = off // 128, (off % 128) // 8
            b = lay["layers"][l]
            vals = {4: b["TC"] & ((1 << 64) - 1), 5: b["TC"] >> 64, 6: b["count_base"], 7: b["split_base"],
                    8: b["stride"], 9: b["u0"] | b["m"] << 32, 10: b["s"], 11: b["P"]}
            if f in vals:
                new = vals[f]
        if new != val:
            changes.append((off, val, new, ROW_FIELDS[(off % 128) // 8], off // 128))
            line = (f"    .dword {new:#018x}    # +{off:3d} {LEGACY_BASE + off:#x}  layer {off // 128} "
                    f"{ROW_FIELDS[(off % 128) // 8]}   # PATCH: was {val:#x}")
        out.append(line)
        data += new.to_bytes(8, "little")
    assert len(data) == LEGACY_BYTES
    return "\n".join(out) + "\n", bytes(data), changes


def main():
    lay, tables = layout()
    (HERE / "build").mkdir(exist_ok=True)
    (HERE / "build/f5d_tables.bin").write_bytes(tables)
    text, legacy, changes = patched_rodata(lay)
    (HERE / "src/f5d_rodata.s").write_text(text)
    lay["legacy_changes"] = [dict(offset=o, layer=l, field=f, old=hex(a), new=hex(b)) for o, a, b, f, l in changes]
    (HERE / "images/f5d_layout.json").write_text(json.dumps(lay, indent=1) + "\n")
    print(f"data base {lay['data_base']:#x}, {lay['data_bytes']} data bytes: tables [{lay['tables_lo']:#x}, "
          f"{lay['tables_hi']:#x}) {lay['tables_bytes']} B, pad {lay['pad']}, stack room [{lay['stack_lo']:#x}, "
          f"{lay['stack_hi']:#x}), legacy [{LEGACY_BASE:#x}, {MEM:#x})")
    for b in lay["layers"]:
        print(f"layer {b['layer']}: {b['rows']} folded rows at {b['count_base']:#x} (stride {b['stride']}), "
              f"splits u = {b['u0']}..{b['u1']} ({b['m']-1} stored) at {b['split_base']:#x}; {b['count_bytes'] + b['split_bytes']} B")
    print(f"{len(changes)} legacy dwords patched")
    print("TABLES DONE")


if __name__ == "__main__":
    main()
