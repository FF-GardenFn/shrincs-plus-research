# Gate16 + Enum15 · three complete 2,889-byte signatures

[Proof of ordinary WOTS digit selection](CALLER.md): from suffix entry, including row selection, threshold and the [inner search](PROBE.md), at most 145 ordinary cycles under the stated entry and runtime-memory contracts. The official #365 comparison now ties this build at 2,889 signature bytes and is smaller on program bytes. No official local score.

[Decoder proofs and commands](PROOFS.md): Lean checked the optimized arithmetic for every valid rank, the fixed-vector/fixed-target hash count and all 38,732 prefix-table entries in both images. Full RISC-V refinement and the challenge certificate remain open.

The [complete RISC-V images](images/manifest.json) generated the three [synthetic signatures](vectors/receipt.json) below. On every accepted and rejected fixture the [independent Python verifier](gateref.py) agreed byte for byte with the RISC-V verifier's ordered public hash inputs. The public RISC-V verifier alone receives a 16-byte key, 32-byte message and 2,889-byte signature. No private service or additional witness is needed.

| Vector | Top sibling | Gate fragment | First accepted message trial (1-based) | Sign compressions | Verify cycles |
| --- | --- | ---: | ---: | ---: | ---: |
| [ascending](vectors/ascending.sig) | right | 31,146 | 13,748 | 3,746,966 | 447,644 |
| [tagged](vectors/tagged.sig) | right | 58,954 | 13,664 | 3,738,041 | 447,770 |
| [opposite](vectors/opposite.sig) | left | 46,567 | 20,223 | 3,576,866 | 447,673 |

Keygen used 392,639 compressions on both distinct synthetic seeds. Each accepted verification used 2,336 hash calls and 2,356 compressions. The declared limits at this size would be 577,800 cycles and 2,369 compressions on **every** input and oracle. The signing budget is an exponential moment, so the first sample's 1,970 compressions above the nominal budget is neither a violation by itself nor evidence of compliance.

We kept #356's top-table signer and message-gate verifier. The four WOTS digest decoders and the signature pack/unpack were replaced; the keygen image is byte-identical to the parent. Each new program embeds its own tables: keygen 1,452 code bytes and no data, sign 10,692 code + 630,448 data, verify 7,896 code + 630,448 data. Total program bytes **1,280,936**. #356's selector remains at its literal address `0xffd630`.

The replay also signs the same inputs with the untouched 2,890-byte parent and requires its original verifier to accept. On every pair, the first **442 public hash inputs** (before the first WOTS digest) and the last top-root hash input match exactly. From that last frame, the independent reference recovers both top child fragments and checks the entire message-trial prefix against the actual chosen position. The `opposite` fixture signs a second, different message with the `ascending` key. Twenty-one modified signed objects reject, as do both stale projections and three boundary cases; the first reserved and final reserved mixed values reject without hashing.

Reproduce from the challenge directory with the local toolchain and pinned sources:

```sh
mkdir -p .cache
python3 -B enum15/gate16/gatereplay.py
python3 -B enum15/gate16/screen.py
```

The first command rebuilds the three images and compares every stored image, signature and receipt. For standalone verification, run `python3 -B enum15/gate16/gateref.py PUBLIC_KEY_HEX MESSAGE_HEX SIGNATURE_FILE`; all three inputs are in the vector receipt. The second command checks the previously isolated wire projection. **No official score.** All-input resources, the adaptive security and correctness certificate, and the unchanged supported checker run remain open.

Public promotion #356 was the organizer's verified 2,890-byte entry. Its signer prepares the top-tree table before message trials, and the top 16 bits of the message-hash gate must match the low 16 bits of the top level-8 sibling selected by the trial position. The verifier recovers that fragment from the accepted hash. The upstream code includes the resulting correctness and security proofs for **its** images.

Enum15's four WOTS-derived fragments refer to node slots 144, 153, 162 and 172. The new message-gate fragment is in slot 180 (Merkle slot 39). The high radix digit is unaffected: `(node / 65536) / 2^105 = node / 2^121`. The shared codebook, D180 selector and rule/interpreter sources were compared byte for byte across the two archived upstream revisions.

[GateWire.lean](GateWire.lean) proves a bijection between the full 23,128-bit Enum15 wire and a 23,112-bit projection **plus the missing 16-bit value**. Bits 0–23004 are preserved, the next 16 are supplied by the new gate and the highest 107 bits stay intact. The [receipt](screen.json) includes both projections as hashes; neither is a new signed vector. For the two earlier 2,891-byte signatures the required node fragments are 46,567 and 58,954, while their existing message gates supply zero. A verifier using those gate values cannot reconstruct the original siblings.
