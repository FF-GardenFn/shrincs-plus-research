# Reference implementations: accepted (2,832 bytes) and pilot (2,831 bytes)

[ref.py](ref.py) is an executable reference for key generation, signing and verification. It defaults to SHA-256 and accepts a replacement oracle. The six SHA signatures, including the zero-key/zero-message pair, are checked in: no long generation step is needed to consume them. Source comments beside the functions name the corresponding file and line in M167_2832; references to the pilot are to p831-common.md and the reference gate.

## Run

Python 3.8 or newer; standard library only. From the workspace root:

```sh
cd work/ref
python3 ref.py keygen pilot
python3 ref.py tree pilot --layer 3 --address 0 --order stream
python3 ref.py sign accepted
python3 test_top.py                 # eight keys, every live leaf, compares vectors/top.json
python3 test_top.py --all-layers    # also checks both builders at every signed lower-tree address
python3 test_gates.py               # codec, deterministic search failures, carry bounds, WOTS retries
python3 test_image.py               # replay Wide wires against the accepted RV64 verifier image
python3 make_vectors.py             # regenerate in memory and compare complete JSON with disk
```

The CLI reads hex in memory order. Key and message default to 32 zero bytes; pass `--sk HEX`, `--msg HEX`, or `--oracle zero` as needed. Verification is `python3 ref.py verify pilot --pk HEX --msg HEX --sig HEX`; `decode pilot --sig HEX` only parses the wire. All operations print JSON. To write new fixtures, run the corresponding driver with `--write` (`make_vectors.py`, `test_gates.py` or `test_top.py`). `make_vectors.py --case zero` selects just the SHA zero input. `test_top.py --key HEX --dump-openings paths.jsonl` emits the complete pilot opening of every live leaf for one key. Run gate scripts with Python assertions enabled.

From the workspace root the Python API is also importable:

```python
from work.ref import ref

sk = msg = bytes(32)
h = ref.Oracle()  # or ref.Oracle(function_from_frame_bytes_to_32_bytes)
trace = {}
pk = ref.keygen("pilot", sk, h, trace)
print(pk.hex(), trace["t"], h.counts())

sig = ref.sign("pilot", sk, msg)
v = ref.Oracle()
assert ref.verify("pilot", pk, msg, sig, v)
assert (v.calls, v.blocks) == (2302, 2322)

top = ref.tree(3, 0, sk, variant="pilot", order="heap")
leaf, siblings = top.leaf(384), top.opening(384)   # bottom sibling first, opposite half last
```

Use one counter per operation for separate costs, or reuse it to accumulate across an experiment. The optional `trace` dict also works on sign and verify. Keygen and sign return `None` on failure, including pilot search exhaustion. The tree-only API raises `SearchExhausted` on that condition; a successfully built ordinary tree has `winner is None`, and a successful pilot search can have `winner.t == 0`. Lower trees for both variants are ordinary trees. Their signed output is the ordered *pair* of halves for the next `wireHWots`.

## Oracle and source readings

- Wire.lean:17 puts word 0 in the least significant 64 bits. Riscv.lean:58 reads the lowest-addressed byte as least significant; lines 174–181 read the frame and store the four answer words least significant first. Hash the **entire** 64- or 384-byte frame including zero fill with `hashlib.sha256(frame).digest()`. Following SPEC, interpret those 32 digest bytes as `int.from_bytes(digest, "little")`. Thus byte 0 contains bits 0–7; public key hex is the first 16 digest bytes in their original order. SHA-256 itself is a choice of test oracle: Lean specifies a function on whole frames, without choosing a concrete hash.
- RULES.md:69–79 and Scheme.lean:35–52 charge one call per frame and `len(frame)//64` blocks. They do not charge SHA's implementation padding. Repeated complete frames get the same deterministic answer and count again. Diagnostic hashes of finished vector bytes do not enter program costs.
- Params.lean:93–111 keeps the low 120 or 121 bits plus a high digit **from answer bits 128–191**. The public key uses the raw answer, without that reduction. The low 16 bytes of the secret key are the message PRF key; the high 16 are the tree seed (Params.lean:416).
- **Tree order:** Scheme.lean:680 builds the top heap before the salt, and lines 595–598 sign only the target's WOTS prefixes using that heap. The accepted postorder recursion is used for layers 0–2. For the gate we additionally run that traversal on layer 3, emitting each completed sibling to its opposite live interval. This independently produces all openings without indexing the heap; storing all emitted openings is diagnostic. Actual lower-layer signing saves only the target path and reuses its precomputed bottom sibling.
- **Candidate zero:** the “two joins” in common lines 7–9 are already included in the ordinary build for `t=0`. SPEC:21 explicitly reuses that right half. Winning at `t` costs `2*t` **extra** calls. Total keygen is `392638 + 2*t + 1` blocks; exhaustion costs 458,172 blocks, including 65,534 extra joins, and produces neither a key nor a salt draw. The interval label, its parent and the right half are all frozen; hashing the changed interval label itself would be an extra, incorrect query.
- **Codec and restoration:** Codec.lean:315 puts the quotient's low byte at zero-based offset 2565. The pilot shifts the 266 following bytes. `decoded.authTopRem` is the zero-inserted quotient; the actual quotient is in `verify.restored_top_quotient`. Use signed subtraction or arithmetic modulo 256 for `(99*(x-r)) % 256`; Lean's truncating `Nat.sub` would give a different answer when `x<r`. Compare the unbounded reconstructed sibling with `167*2^120` **before** narrowing. The accepted verifier does its range check before BGS (Scheme.lean:787); the pilot does it only after computing its own top half. The scripted `y=M` case therefore rejects at 1 versus 2,321 blocks.
- WotsCode.lean:988 orders ranks by left-half sum, then count of special left digits (0 then 1), then left and right ranks. The active digit list omits layer 2's unused 22nd coordinate, which Lean sets to zero. Scheme.lean:637 skips bad top leaves and bad (top leaf, layer-2 leaf) pairs, charges failed attempts, and stops on the 20th rejection or after the 2^26 message draws.

## Vectors and checks

| File | Contents |
| --- | --- |
| [sha256-zero.json](vectors/sha256-zero.json), [sha256-ascending.json](vectors/sha256-ascending.json), [sha256-labelled.json](vectors/sha256-labelled.json) | Fixed key and message; both public keys; pilot winner; full wire hex; every decoded field; salt and counters; BGS choices; WOTS ranks, digits, residues, paths and ordered halves; verdict; calls and blocks by phase. |
| [constant-zero.json](vectors/constant-zero.json) | Both complete runs under the zero oracle: zero PK, all-zero wire, acceptance. Keygen/sign/verify use 392,639 / 3,415,137 / 2,322 blocks in both variants. |
| [top.json](vectors/top.json) | Baseline and winning nodes, both PKs, counts, six boundary openings per key, histogram. The digest of all pilot openings is SHA-256 over `leaf_node, sibling[0], …, sibling[8]`, each as 16 little-endian bytes, in live-leaf order. |
| [codec.json](vectors/codec.json) | Patterned Wide wire with SMALL174 = P−1, pilot wire, parsed fields and SHA-256 of each. The same Wide input reproduces SPEC's published 2,828-byte codec digest as an independent control. |
| [scripted.json](vectors/scripted.json) | Last hit at 32,767; exhaustion in both keygen and sign; a repeated identical second join and replay of the miss; revisited bad L2/L3 signing addresses; negative subtraction; restored y=M; SMALL174=P; short and long wires; WOTS rank examples. [test_gates.py](test_gates.py) defines each answer as a function of frame bytes. |

JSON numbers are mathematical integers, including 129-bit nodes; use an arbitrary-precision reader. Byte strings are hex in increasing memory-address order. `t: null` in an accepted record means no search. Inputs are 32 zero bytes, ascending key bytes with descending message bytes, and SHA-256 of the ASCII strings `p831 ref key 2` and `p831 ref message 2`, respectively. For all successful records the generator restores the full Wide encoding, checks it against the signer's SHA-256, and re-encodes every transmitted byte. The top gate also compares the restored Wide bytes directly for every live opening.

| SHA input | Pilot t | Pilot public key | Accepted sign blocks | Pilot sign blocks |
| --- | ---: | --- | ---: | ---: |
| zero | 416 | `5f23898342d62d291e24b12435a9d48e` | 3,636,036 | 3,758,218 |
| ascending | 120 | `0a205e656c9d531dcb186f034b67fe63` | 3,561,084 | 3,561,324 |
| labelled | 242 | `9b62df6766b7f09fe1e66e3de43e1abd` | 3,753,519 | 3,561,842 |

On arm64 with Python 3.15.2, SHA keygen took 0.41–0.42 s, signing 3.85–4.15 s and verification 3.8–4.1 ms. Generating both variants for all three inputs plus both constant-zero runs took about 31 s. The measured counts are individual executions, not tail bounds.

The eight-key top gate took 7.7 s and checked 3,328 live leaves for each variant. Pilot first-hit values were 53, 120, 144, 174, 242, 273, 318 and 416, one key each. Checking all 12,480 lower-tree openings took another 26.0 s. The codec and scripted gates took 14.3 s, including actual WOTS exhaustion/retry runs.

[test_image.py](test_image.py) took 2.2 s. It reads the literal accepted verifier code and data and interprets its RV64 instructions with HASH and HALT. For pilots it inserts the **signer's** saved byte into the wire, independently of the Python decoder. All six SHA runs and both constant-oracle runs matched every verifier frame byte, in order, including repeats, on both acceptance and wrong-key rejection. These are executable reference checks; no new pilot Lean certificate or machine cycle bound is claimed.
