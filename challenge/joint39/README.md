# Joint39: 3,311 local signature bytes

**Question.** Can the [3,312-byte A39 promotion](https://github.com/Layr-Labs/shrincs.golf/pull/144#issuecomment-7408383349) use a smaller counter field while keeping its authentication nodes?

**Approach.** Joint39 ranks 979 permitted tuples of four counter quotients. The public verifier expands the compact tail and runs the parent verifier.

**Result.** The stateless construction uses 3,311 signature bytes. The three parent images come from the pinned organizer revision.

**Status.** LOCAL, unfinished.

Joint39 has **no official score or security certificate**. Window42 is a separate experiment.

The original code signs one 32-byte message with four forest openings and four hypertree authentications. Joint39 preserves the 128-bit public key, 128-bit randomizer, every authentication sibling, and all 129 bits of each chain value. A public verifier uses only the message, key and 3,311 signature bytes. It expands the last 31 bytes back into the parent's 32-byte tail and runs the ordinary parent verifier. Key generation is unchanged. A Bitcoin node would still need an agreed verification mechanism; the RISC-V challenge ABI is not deployed Bitcoin Script.

**Encoding.** The 3,280-byte prefix is unchanged. In the tail, bits 0–24 transmit the original message counter; bits 25–100 transmit the four 19-bit layer-counter residues in layer order. Bits 101–110 encode the four 4-bit quotients. Bits 111–247 transmit the original 137 high bits of the chain values. All bits are little endian. For quotients `a,b,c,d` in bottom-to-top order, admit `5(a+b+c)+3d ≤ 45`. The 979 eligible tuples are ordered by `(d,c,b,a)`; ranks 979–1023 reject. The signer fails without retrying or sampling a fresh nonce if a formerly successful signature cannot be represented. The [Python codec](codec.py) uses enumeration; the [actual RV adapters](build.py) count blocks arithmetically with the parent's original data and stack pointer.

**Why reject these tuples?** For one fixed bottom key, first condition on all random-oracle answers outside the layer-digest domains. The four strings signed at that key and its three ancestors now have fixed values: the parent proves that they do not read layer-digest answers. Different layers and counters frame different inputs. A high nibble `h` implies at least `h·2^19` leading rejected trials. For one block of trials the exact lower-layer and top-layer rejection probabilities are bounded respectively by `2^-20` and `2^-12`. Multiplying these prefix bounds costs at most `2^-184` for each excluded tuple. Exclusion is tested only after the parent has signed successfully, so all four counters are inside the original 23-bit cutoffs. There are at most 16⁴ tuples per key and 2³⁹ bottom keys, independent of how messages select them. Their union adds at most `2^-129` to the parent's five **unrounded** failure bounds. The resulting bound is strictly below `2^-128` over all 2²⁵⁶ messages for each secret key. This is a mathematical argument with [kernel-checked numerical bounds](kernel.json); its four-domain instantiation in the organizer's probability model remains open. The parent's relevant results are `Spec.layerMessage_local'`, `Spec.counter_injective` `Prob.Sequential.layerDomain` (the layer byte in the ODIG frame), and `Grind.MomentTable.expectedValue_rejectedPrefix`. The existing signing moment proof uses a message-selected path; the new union needs a fixed bottom key and its ancestors.

**Strong unforgeability and honest work.** The wire map is a partial bijection. A simulator forwards each signing query unchanged and applies the deterministic codec to the result; an old signature it withholds cannot expand from any valid new one. An accepted fresh new forgery expands to a fresh old forgery, including after previous signing failures. For a reserved wire rank the simulator can instead return the parent string with a set padding bit: the parent rejects it before any hash, as does the candidate. The verifier never repeats an oracle query for recoding, and the signer performs all the parent's work before the cutoff test. Thus the proposed reduction adds no hash queries, changes no signing/keygen compression charge and preserves the parent's single-user classical random-oracle target. This requires a proof on the actual byte parser and the organizer's interactive experiment. It is not a quantum-security or Bitcoin-activation claim.

**What ran.** [Two synthetic vectors](vectors/receipt.json) reproduce the same parent and candidate ordered queries on sign and verify. Both original and compact executions reach identical complete RAM and register files at verifier word 1. [Every raw adapter control path](resources.json) was audited for all ranks with the 238 other input bits symbolic: 113–186 added cycles on success, 14 cycles on a reserved rank, zero additional hash calls. All four rewritten words agree bit for bit with the reference layout. Combined with the parent's 660,779-cycle bound this gives a **conditional** 660,965 (limit 662,200). The parent bound of 2,185 verification compressions is below the 2,715 allowed; both examples used 2,185. Keygen and signing moment caps remain 395,263 and 3,744,996 compressions, subject to proving unchanged traces on every oracle.

Run from the challenge directory. Requires Python 3.10+, a C compiler and libcrypto for the independent local interpreter. The small Lean runs use the pinned 4.33.1 compiler, one thread and a 540 MB Lean limit; supply `--lean /path/to/lean` to select it. An existing clean checkout needs a `.cache` directory for scratch work (`mkdir -p .cache`).

```sh
python3 -B joint39/build.py
python3 -B joint39/evaluate.py
python3 -B joint39/paths.py
python3 -B joint39/prove.py
python3 -B joint39/image_check.py
python3 -B joint39/reference.py keygen --fixture ascending
```

[Reference CLI](reference.py): `sign --fixture ascending --out .cache/joint39.sig` and `verify --public-key HEX --message HEX --signature FILE`. It calls the original RV cryptographic core and the independent Python codec. The [second implementation](images/manifest.json) performs every operation in the three candidate RV images. SHA-256 on the padded query is the test oracle, not an implementation of the security game. [Image admission and file-policy checks](admission.json) do not prove run-time behavior.
