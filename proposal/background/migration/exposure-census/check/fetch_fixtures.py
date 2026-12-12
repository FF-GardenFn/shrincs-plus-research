"""Fetch the nine real blocks and sampled transaction details the census tool's tests read (about 10 MB).

    python3 -I -B fetch_fixtures.py <directory>     writes <directory>/blocks and <directory>/txjson

A public block explorer's API, public chain data only. Each raw block's header hash is checked against the hash
asked for, and the SHA-256 of each file against the required fixtures-MANIFEST.json beside this file.
Run the tool's tests with CENSUS_INPUTS=<directory>.
"""
import hashlib, json, pathlib, sys, time, urllib.request

API = "https://blockstream.info/api"
HEIGHTS = [170, 100000, 200000, 300000, 481824, 500000, 600000, 709632, 800000]


def get(url, binary=False):
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "public-block-sample/1.0"})
            data = urllib.request.urlopen(req, timeout=40).read()
            return data if binary else data.decode()
        except Exception as error:      # retried, then raised
            last = error
            time.sleep(1.5 * (attempt + 1))
    raise last


def main():
    out = pathlib.Path(sys.argv[1])
    (out / "blocks").mkdir(parents=True, exist_ok=True)
    (out / "txjson").mkdir(parents=True, exist_ok=True)
    pins = pathlib.Path(__file__).resolve().parent / "fixtures-MANIFEST.json"
    pinned = {m["height"]: m["raw_sha256"] for m in json.loads(pins.read_text())}
    manifest = []
    for h in HEIGHTS:
        bh = get(f"{API}/block-height/{h}").strip()
        raw = get(f"{API}/block/{bh}/raw", binary=True)
        assert hashlib.sha256(hashlib.sha256(raw[:80]).digest()).digest()[::-1].hex() == bh, (h, "header hash")
        digest = hashlib.sha256(raw).hexdigest()
        if pinned[h] != digest: raise ValueError(f"block {h} differs from manifest")
        (out / "blocks" / f"{h}.bin").write_bytes(raw)
        meta = json.loads(get(f"{API}/block/{bh}"))
        n = meta["tx_count"]
        pages = list(range(0, n, 25)) if n <= 60 else sorted({0, 25, 50, 100, (n // 2) // 25 * 25, (n - 1) // 25 * 25})
        txs = []
        for start in pages:
            txs += json.loads(get(f"{API}/block/{bh}/txs/{start}"))
            time.sleep(0.25)
        (out / "txjson" / f"{h}.json").write_text(json.dumps(
            {"height": h, "hash": bh, "time": meta["timestamp"], "tx_count": n, "pages": pages, "txs": txs}))
        manifest.append({"height": h, "hash": bh, "time": meta["timestamp"], "tx_count": n,
                         "raw_bytes": len(raw), "raw_sha256": digest, "sampled_txs": len(txs)})
        print(h, bh[:16], "transactions", n, "sampled", len(txs))
    (out / "blocks" / "MANIFEST.json").write_text(json.dumps(manifest, indent=1))


if __name__ == "__main__":
    main()
