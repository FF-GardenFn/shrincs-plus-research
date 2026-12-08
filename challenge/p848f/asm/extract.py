"""D1: extract the accepted leader's three program images and its labels.

Reads `F5_2871/Machine/Images.lean` (keygenCode, signCode, verifyCode, rodataBytes) and every abbrev and routine
slice of `F5_2871/Machine/AutoLayout.lean` (the leader tree, read only), checks them, and writes
`images/f5_{keygen,sign,verify}.{code,data}` (little-endian words; raw data bytes) and `images/labels.json`.

Checks (p852: N, the 2,854 leader): the counts 208 / 1,654 / 1,208 words and 848 data bytes; the data lists named by each `Image`; the
lengths and data bases the tree proves (`*_length`, `dataBase_*`); `dataBase = 16 floor((2^24 - D) / 16)` =
0xfffcb0 = AutoLayout's `DATA_BASE`; every code label inside its image and word aligned; every `codeAt` slice's
word list equal to the image's words at its offset and its address = 0x1000 + 4 * offset; `A` of claim.json.

usage: python3 -B extract.py
"""
import json
from pathlib import Path

import leanwords as L
import rv

HERE = Path(__file__).resolve().parent
OUT = HERE / "images"
WORDS = {"keygen": 211, "sign": 1665, "verify": 1211}
DATA_BYTES = 1200
DATA_BASE = 0xfffb50
MEM = 1 << 24


def data_base(n):
    return 16 * ((MEM - n) // 16)


def main():
    lists = L.word_lists()
    names = L.image_data_names()
    lens, bases = L.lean_facts()
    rodata = L.byte_list("rodataBytes")
    assert len(rodata) == DATA_BYTES == lens["rodataBytes"], (len(rodata), lens.get("rodataBytes"))
    images = {}
    for prog, n in WORDS.items():
        code = lists[L.CODE_LIST[prog]]
        assert len(code) == n == lens[L.CODE_LIST[prog]], (prog, len(code))
        data = b"" if names[prog] is None else L.byte_list(names[prog])
        db = data_base(len(data))
        assert db == bases[prog], (prog, hex(db), hex(bases[prog]))
        for i, w in enumerate(code):      # every word inside the subset rv.py emits (independent decoder)
            rv.decode(w, 0x1000 + 4 * i)
        images[prog] = (code, data)
    assert names["keygen"] is None and names["sign"] == names["verify"] == "rodataBytes"
    assert data_base(DATA_BYTES) == DATA_BASE == bases["sign"] == bases["verify"]
    assert bases["keygen"] == MEM

    ab = L.autolayout_abbrevs()
    assert ab["DATA_BASE"] == DATA_BASE
    labels = L.labels_by_prefix(ab)
    for prog, pre in L.PREFIX.items():
        n = len(images[prog][0])
        for a, name in labels[pre].items():
            assert a % 4 == 0 and 0x1000 <= a < 0x1000 + 4 * n, (pre, name, hex(a))
    al_lists = L.word_lists(L.AUTOLAYOUT)
    slices = L.autolayout_slices()
    img_of = {v: k for k, v in L.IMAGE_NAME.items()}
    slice_out = {p: [] for p in WORDS}
    for pre, name, img, addr, first, ln, lst in slices:
        prog = img_of[img]
        assert L.PREFIX[prog] == pre, (pre, img)
        assert addr == 0x1000 + 4 * first, (pre, name)
        assert al_lists[lst] == images[prog][0][first:first + ln], (pre, name, lst)
        assert labels[pre].get(addr) == name, (pre, name, hex(addr), labels[pre].get(addr))
        slice_out[prog].append({"name": name, "addr": addr, "word": first, "len": ln, "list": lst})
    for prog in slice_out:
        s = sorted(slice_out[prog], key=lambda d: d["word"])
        assert s[0]["word"] == 0 and s[-1]["word"] + s[-1]["len"] == len(images[prog][0]), prog
        for a, b in zip(s, s[1:]):
            assert a["word"] + a["len"] == b["word"], (prog, a["name"], b["name"])     # the slices tile the image
        slice_out[prog] = s

    A = sum(4 * len(c) + len(d) for c, d in images.values())
    claim = json.loads(L.CLAIM.read_text())
    assert A == claim["A"] == 14748 and claim["S"] == 2849, (A, claim)

    OUT.mkdir(exist_ok=True)
    for prog, (code, data) in images.items():
        L.write_image(code, data, OUT / f"f5_{prog}")
    doc = {
        "source": "F5_2871/Machine/{Images,AutoLayout}.lean of organizer master de9b7034946b (read only)",
        "data_base": {p: data_base(len(images[p][1])) for p in WORDS},
        "words": {p: len(images[p][0]) for p in WORDS},
        "data_bytes": {p: len(images[p][1]) for p in WORDS},
        "A": A,
        "claim": claim,
        "addr": {k: v for k, v in sorted(ab.items(), key=lambda kv: kv[1]) if k.startswith("ADDR_")},
        "labels": {p: {name: a for a, name in sorted(labels[L.PREFIX[p]].items())} for p in WORDS},
        "slices": slice_out,
    }
    (OUT / "labels.json").write_text(json.dumps(doc, indent=1) + "\n")
    nl = sum(len(v) for v in labels.values())
    print(f"extracted: keygen {len(images['keygen'][0])} / sign {len(images['sign'][0])} / verify "
          f"{len(images['verify'][0])} words, data {len(rodata)} bytes at {DATA_BASE:#x} (keygen none, sp 2^24); "
          f"{len(ab)} abbrevs ({len(doc['addr'])} ADDR, {nl} code labels), {len(slices)} slices; A = {A}")


if __name__ == "__main__":
    main()
