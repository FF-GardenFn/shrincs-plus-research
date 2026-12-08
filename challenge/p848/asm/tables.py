"""E2: the dense decoder's table data, the data layout of the 2,870-byte sign and verify images, the patched legacy
data bytes.

Writes
  build/f5d_tables.bin      the 230,264 table bytes ("Half" form of the study, f5/SPEC.md section 5)
  src/f5d_rodata.s          the leader's 848 legacy bytes with the dense fields of the four layer rows patched
  images/f5d_layout.json    every address and size below (read by build_f5d.py, the tests and emit_lean.py)
and prints the layout. LAYOUT.md states the same facts in words.

Per layer l (in order 0, 1, 2, 3, each block right after the previous one, from the image's data base):
  counts  n(i, j) = cnt w i j for i = 0..b and j = 0..U, U = min(s, b (w - 1)): row-major (i outer), one
          little-endian 64-bit word each; entry (i, j) at count_base + 8 ((U + 1) i + j); row stride 8 (U + 1).
  splits  H(u) = splitPrefix l u for u = u0..u1: one little-endian 128-bit value each (low word first);
          entry u at split_base + 16 (u - u0).
Then 8 zero bytes (pad), STACK_ROOM zero bytes (the stack below 0xfffcb0), then the 848 legacy bytes at 0xfffcb0.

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
STACK_ROOM = PR.STACK_ROOM   # 4,096 bytes (the lead's ruling of 2026-12-05); the deepest frame chain is 240 bytes


def layer_tables(sh):
    counts = b"".join(sh.n(i, j).to_bytes(8, "little") for i in range(sh.b + 1) for j in range(sh.U + 1))
    splits = b"".join(h.to_bytes(16, "little") for h in sh.H)
    return counts, splits


def layout():
    blocks, tables = [], b""
    for l, sh in enumerate(D.LAYERS):
        c, s = layer_tables(sh)
        blocks.append(dict(layer=l, count_off=len(tables), count_bytes=len(c), split_off=len(tables) + len(c),
                           split_bytes=len(s), rows=sh.b + 1, cols=sh.U + 1, stride=8 * (sh.U + 1), u0=sh.u0,
                           u1=sh.u1, m=sh.m, a=sh.a, b=sh.b, L=sh.L, w=sh.w, s=sh.s, P=sh.P, TC=sh.T * sh.C))
        tables += c + s
    PAD = (-(len(tables) + STACK_ROOM + LEGACY_BYTES)) % 16      # keeps the data a multiple of 16 bytes
    total = len(tables) + PAD + STACK_ROOM + LEGACY_BYTES
    assert total % 16 == 0, total
    base = 16 * ((MEM - total) // 16)
    assert base + total == MEM and base + len(tables) + PAD + STACK_ROOM == LEGACY_BASE
    for b in blocks:
        b["count_base"] = base + b["count_off"]
        b["split_base"] = base + b["split_off"]
    lay = dict(pad=PAD, data_base=base, data_bytes=total, tables_lo=base, tables_hi=base + len(tables), tables_bytes=len(tables),
               pad_lo=base + len(tables), stack_lo=base + len(tables) + PAD, stack_hi=LEGACY_BASE,
               stack_room=STACK_ROOM, legacy_base=LEGACY_BASE, legacy_bytes=LEGACY_BYTES, layers=blocks)
    return lay, tables


# legacy layer row fields (dword index in the 128-byte row) taken over by the dense decoder
ROW_FIELDS = {4: "T*C low word", 5: "T*C high word", 6: "count table base address", 7: "split table base address",
              8: "count row stride (bytes)", 9: "u0 (low 32 bits) | m << 32", 10: "S (target sum)",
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
        print(f"layer {b['layer']}: counts {b['rows']} x {b['cols']} at {b['count_base']:#x} (stride {b['stride']}), "
              f"splits u = {b['u0']}..{b['u1']} ({b['m']}) at {b['split_base']:#x}; {b['count_bytes'] + b['split_bytes']} B")
    print(f"{len(changes)} legacy dwords patched")
    print("TABLES DONE")


if __name__ == "__main__":
    main()
