# Root20: four 2,888-byte signatures

**Question.** Can a public verifier recover an omitted radix-20 digit from the last Merkle sibling?

**Approach.** Root20 retains the common verification prefix and tries up to twenty final hash inputs against the public key.

**Result.** Four 2,888-byte signatures verified. The successful root candidates took 6, 11, 15 and 19 trials, and the RISC-V and Python verifier traces agreed.

**Status.** LOCAL, unfinished.

Root20 keeps #356’s tree, public key, 94-bit salt and message gate. The four WOTS sums are 521, 521, 400, 399, as in #365. Each WOTS digest indexes only legal vectors. This frees enough labels to represent more of four authentication nodes. The signer omits one radix-20 digit from the final sibling. After computing the common verification prefix once, the verifier tries at most twenty final hash inputs against the public key. No private server or secret is needed to select a candidate.

| Deterministic synthetic input | Root candidates tried | Verification compressions | Measured cycles |
|---|---:|---:|---:|
| ascending | 6 | 2,350 | 448,031 |
| tagged | 11 | 2,355 | 449,090 |
| opposite | 15 | 2,359 | 449,580 |
| fresh key and message | 19 | 2,363 | 450,134 |

[Key generation, signing, verification and all negative results](vectors/receipt.json) · [signed bytes](vectors/) · [RV64IM images](images/manifest.json) · [public Python verifier](rootref.py).

The signer generated all four signatures from the public synthetic seeds. The RISC-V verifier and Python reference agreed on every ordered hash input. For every signature the accepting frame also equals the public terminal frame captured independently during key generation. Supplying that authentic, complete sibling to the reference verifier reproduces exactly the common prefix and successful final frame (2,345 compressions). Changed keys on all four original signatures force the whole 20-way search: **2,364 compressions**. The last partially occupied quotient admits only four lifts: 2,348 compressions. We exercised malformed mixed fields, changed salts and messages, and both child positions. The commitment and the public signature are not changed to make a wrong key match.

**Encoding.** Let `M=67·2^121`. For layer `l`, split the low 136 oracle bits into `u,c=divmod(answer,C[l])`. Reject unless `1 ≤ u ≤ 489·N[l]`; decode rank `(u−1)//489`. This gives 489 preimages for each legal vector and carried label in the 136-bit slice; the upper 120 bits are free. The four carry radices are 56,317, 56,317, 54,837, 55,810; counter limits are 1,171,091, 1,171,091, 1,140,304, 1,160,539. For the four corresponding siblings the transmitted quotient is `x//C[l]`. The last node transmits `x//(20·65536)`; the message gate supplies `x%65536`. The verifier tests `(20q+j)·65536+fragment` in order and skips values outside `[0,M)`. The [wire specification](model.py) uses 1,216 mixed bits (38 little-endian 32-bit limbs) and 21,888 raw bits. It rejects reserved mixed values and quotient overflow. Even the rounded high-digit rectangle fits the chosen wire.

**Reproduce** from the challenge directory:

```sh
python3 -B root20/replay.py
```

The runner rebuilds the [freestanding programs](root.c) from the pinned parent, writes into a temporary directory and compares images, signature bytes and the entire saved receipt. It needs local clang/LLVM, a RISC-V linker, a C compiler and OpenSSL. All data and the independent verifier are local. The [diagnostic interpreter adapter](rootlab.py) implements the standard RV64M high unsigned multiply used by the C compiler. The official checker has not been altered or run on this candidate.

[Native Lean component proofs, command and limits](PROOFS.md). The organizer has since verified #370 at 2,888 bytes and 20,320 program bytes. Our measured length ties it; a strict length improvement requires 2,887 bytes.

**Open bounds.** The official ceiling at 2,888 bytes is 2,368 compressions and 577,600 cycles. The proposed all-path bound of 2,364 compressions needs a proof for all inputs and oracles, as does the cycle bound. The programs total 1,275,520 bytes. The complete-scheme signing, security and machine theorems and an unchanged official checker receipt are open. The 2,888 figure is a measured signature length, not a scored entry.
