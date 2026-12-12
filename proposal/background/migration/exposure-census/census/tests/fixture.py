"""Build sparse, shuffled real-block fixtures. No imports from the tool."""
import collections
import struct
import sys
from pathlib import Path

if __package__:
    from .truth import INPUTS, MANIFEST, sample
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from tests.truth import INPUTS, MANIFEST, sample

MAGIC = bytes.fromhex("f9beb4d9")


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, size in ((253,2),(254,4),(255,8)):
        if n < 1 << (8*size):
            return bytes([prefix])+n.to_bytes(size,"little")
    raise ValueError(n)


def vi(n):
    result = [n & 127]
    while n >= 128:
        n = (n >> 7)-1
        result.insert(0,128+(n & 127))
    return bytes(result)


def compressed_sats(n):
    if n == 0:
        return 0
    e = 0
    while not n%10 and e < 9:
        n //= 10
        e += 1
    if e == 9:
        return 10*n
    return 1 + 10*(9*(n//10) + n%10-1) + e


def compressed_script(s):
    if len(s)==25 and s.startswith(bytes.fromhex("76a914")) and s.endswith(bytes.fromhex("88ac")):
        return b"\0"+s[3:23]
    if len(s)==23 and s.startswith(bytes.fromhex("a914")) and s[-1]==0x87:
        return b"\x01"+s[2:22]
    if len(s)==35 and s[0]==33 and s[1] in (2,3) and s[-1]==0xac:
        return s[1:-1]
    if len(s)==67 and s[:2]==b"\x41\x04" and s[-1]==0xac:
        x,y=int.from_bytes(s[2:34],"big"),int.from_bytes(s[34:66],"big")
        prime=(1<<256)-(1<<32)-977
        if x<prime and y<prime and (y*y-x**3-7)%prime==0:
            return bytes([4+y%2])+s[2:34]
    return vi(6+len(s))+s


def write_snapshot(path, base, outputs):
    groups = collections.defaultdict(list)
    for height,tx,i in outputs:
        groups[bytes.fromhex(tx["txid"])[::-1]].append((height,tx,i))
    with path.open("wb") as f:
        f.write(b"utxo\xff\x02\0"+MAGIC+base+struct.pack("<Q",len(outputs)))
        for tid,group in sorted(groups.items()):
            f.write(tid+compact(len(group)))
            for h,tx,i in sorted(group,key=lambda row:row[2]):
                v = tx["vout"][i]
                script = bytes.fromhex(v["scriptpubkey"])
                f.write(compact(i)+vi(2*h+tx["vin"][0]["is_coinbase"])+vi(compressed_sats(v["value"]))
                        +compressed_script(script))


# Stable explorer sample positions, not transaction IDs. Different script classes,
# creation years and repeat uses; the explorer oracle computes every expected cell.
PICKS = {
    170: [(0,0),(1,0),(1,1)], 100000:[(0,0),(1,0),(2,0)],
    200000:[(9,0),(100,1),(103,0)], 300000:[(38,0),(102,8),(107,7)],
    481824:[(111,1),(4,27),(0,0)], 500000:[(0,0),(2,0)],
    600000:[(134,0),(75,1),(17,1)], 709632:[(23,1),(1,0)], 800000:[(20,0),(6,1),(1,0)],
}


def build(folder):
    folder.mkdir(parents=True)
    raw = {r["height"]:(INPUTS/f"blocks/{r['height']}.bin").read_bytes() for r in MANIFEST}
    heights = folder/"heights.csv"
    heights.write_text("height,hash,time\n"+"".join(f"{r['height']},{r['hash']},{r['time']}\n" for r in MANIFEST))
    # Separate stale hash, same valid transactions, and an extra identical frame.
    stale = bytearray(raw[200000])
    stale[79] ^= 0x80
    groups = [[raw[800000],raw[170],raw[300000]], [raw[500000],stale,raw[100000],raw[600000]],
              [raw[709632],raw[200000],raw[481824],raw[170]]]
    for name, key in (("plain", b""),("xor",b"\x97\x00\x08\x11\x04\x55\x32\x01")):
        d = folder/name
        d.mkdir()
        if key:
            (d/"xor.dat").write_bytes(key)
        for i,g in enumerate(groups):
            buf = b"".join(MAGIC+struct.pack("<I",len(b))+b for b in g)
            if i==1: buf += bytes(137)  # logical zeros (encoded)
            if key:
                cycle = (key*((len(buf)+7)//8))[:len(buf)]
                buf = (int.from_bytes(buf,"little") ^ int.from_bytes(cycle,"little")).to_bytes(len(buf),"little")
            if i==0: buf += bytes(208)  # physical preallocation
            (d/f"blk{i:05d}.dat").write_bytes(buf)
    chosen = []
    for h,pairs in PICKS.items():
        txs = sample(h)
        chosen.extend((h,txs[j],i) for j,i in pairs)
    write_snapshot(folder/"utxo.dat",bytes.fromhex(MANIFEST[-1]["hash"])[::-1],chosen)
    return chosen


if __name__ == "__main__":
    print(f"fixture: {len(build(Path(sys.argv[1])))} coins, 9 selected blocks, 11 frames, 3 files per encoding")
