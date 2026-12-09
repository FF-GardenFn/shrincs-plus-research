**Propose one shared layer (nine bits) for review, with an atomic signing interface.** Fix the ordered inputs and their messages before the device chooses a prefix. Keep that prefix private until the whole group is committed and charged. For a static backup key spending 20 outputs together, the prototype saves **13,293 payload bytes net**. Two layers already cost more than another signature’s worth of work per added input. **CHECKED** below. Without a consensus change the on-chain saving is **0 bytes** (DERIVED: every input still carries its full signature).

**Which bytes repeat.** The route consists of a 36-bit bottom tree number followed by a separate nine-bit leaf number. Match the *high* bits of the tree number. Each matched nine-bit digit selects the same one-time key signing the same deterministic child root. Its 35 chain values (560 bytes) and nine sibling hashes (144 bytes, bottom first) repeat. The certificate signs no second child root. The marker at offset zero is always `ff`. The randomizers, forest openings and lower layers need not match; deeper coincidences are possible.

**CHECKED — price per additional input.** Offsets are zero-based, end excluded, in the wrapped signature. Work counts SHA-256 block compressions. Stock mean signing work is 1,707,228.877. With a 32-byte message, empty context and cached hash states, each trial costs **7**: three for the keyed randomizer and four for the route digest. Reuse the successful trial. With independent draws, mean trials are `2^b`; the 99th percentile (p99) is `ceil(log(.01)/log(1−2^(−b)))`. Added work is seven times the number of failed trials.

| Matched bits | Guaranteed suffix; layers numbered from bottom at 0 | Shared B | Mean trials | p99 trials | Mean added compressions | Added work / one signature, mean / p99 |
|---:|---|---:|---:|---:|---:|---:|
| 9 | [5073,5777); 4 | 704 | 512 | 2,356 | 3,577 | 0.210% / 0.966% |
| 18 | [4369,5777); 3–4 | 1,408 | 262,144 | 1,207,216 | 1,835,001 | 107.48% / 494.98% |
| 27 | [3665,5777); 2–4 | 2,112 | 134,217,728 | 618,095,478 | 939,524,089 | 55,032% / 253,432% |

**CHECKED — same-key group against separate signature payloads.** The device keys a hash over the whole group and a device nonce. Its output seeds private trial inputs. The first message’s natural route sets the target for the rest; an independently prescribed target would require grinding the first input too. The table includes one group hash (4, 6 or 14 blocks), with no credit for caching shared trees. Packet framing is one tag encoding version and depth, a two-byte count, then four bytes per input index in increasing order, all big endian. Send each signature without its suffix, then the common suffix once. Net deducts this framing; outer transaction placement, stack lengths and weight depend on the consensus design.

| Bits | Inputs | Gross B | Net B | Mean added compressions, whole group | Increase over ordinary group signing |
|---:|---:|---:|---:|---:|---:|
| 9 | 2 | 704 | 693 | 3,581 | 0.105% |
| 9 | 5 | 2,816 | 2,793 | 14,314 | 0.168% |
| 9 | 20 | 13,376 | 13,293 | 67,977 | 0.199% |
| 18 | 2 | 1,408 | 1,397 | 1,835,005 | 53.74% |
| 18 | 5 | 5,632 | 5,609 | 7,340,010 | 85.99% |
| 18 | 20 | 26,752 | 26,669 | 34,865,033 | 102.11% |
| 27 | 2 | 2,112 | 2,101 | 939,524,093 | 27,516% |
| 27 | 5 | 8,448 | 8,425 | 3,758,096,362 | 44,026% |
| 27 | 20 | 40,128 | 40,045 | 17,850,957,705 | 52,281% |

**CHECKED — full-parameter experiment.** The [independent implementation](stateless.py) produced 5,777-byte signatures. Its verifier takes only public inputs and follows the [draft’s stateless branch](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#slh_dsa_verify). The ledger recovers the specified 467–2,792 compression range. The [two](vectors/d1-g2-i1.sig) [originals](vectors/d1-g2-i4.sig) sign different 32-byte messages. Their tree numbers `5dbfa3608` and `5def9726a` agree on exactly nine bits (prefix 187). Both slices `[5073:5777]` equal [these literal 704 bytes](vectors/d1-g2.suffix.bin); SHA-256: `9c449ae951ea1a4663e9c747e9b6472eed6d140ac4c4ab63a17cc4efdc95783d`.

| Bits / inputs | Plain → grouped B | Exact originals restored and individually verified | Measured verification compressions |
|---|---:|---:|---|
| 9 / 2 | 11,554 → 10,861 | 2 of 2 | 1,577; 1,532 |
| 9 / 5 | 28,885 → 26,092 | 5 of 5 | 1,457; 1,457; 1,487; 1,577; 1,637 |
| 18 / 2 | 11,554 → 10,157 | 2 of 2 | 1,607; 1,682 |

**CHECKED:** In [256 further full-parameter prefilter runs](vectors/trials.csv), trials for the second message averaged **513.590**, median 327, empirical p99 2,225, range 5–4,108. These runs measured selection only. No reduced heights were needed. Changed messages and changed shared certificates failed verification. [Vectors](vectors/manifest.json) include messages, key, randomizers and file digests.

**CHECKED — lifetime reuse screen, not a security proof.** At `q=2^40` signatures, let `R` count previous visits to a fresh target’s 45-bit forest address. The SPHINCS+ interleaved target-subset calculation used in [lane B](../background/stateless-costs/REPORT.md) gives bits `−log2 E[(1−(1−2^-13)^R)^10]`. This assumes independent private hash trials, suffixes and forest choices. Independent routes give **130.23771822**; the draft’s 16-byte hash output caps its classical target at **128**. With fair groups, each group hits the target prefix with probability `2^-b`; only then do its members draw suffixes from `2^(45−b)` addresses.

| Cap or fixed size | Fair, 9 bits | Fair, 18 bits | Fair, 27 bits | Append after prefix only, fresh target¹ | Append after full signatures, fresh target¹ | Append, target prefix known beforehand¹ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 130.23771822 | 130.23771759 | 130.23739441 | 129.91–129.92 | 129.84–129.92 | 127.71–127.72 |
| 5 | 130.23771822 | 130.23771569 | 130.23642322 | 128.45–128.47 | 128.30–128.47 | 123.84–123.86 |
| 20 | 130.23771820 | 130.23770621 | 130.23157338 | 123.85–123.88 | 123.51–123.88 | 116.52–116.53 |
| 100 | 130.23771810 | 130.23765561 | 130.20587659 | 114.58–114.67 | 114.05–114.67 | 105.65–105.67 |
| 1,000 | 130.23771699 | 130.23708642 | 129.93448325 | 100.58–100.73 | 99.83–100.73 | 91.70–91.73 |

¹ Nine-bit sharing; every starter costs one slot, even on abandonment. Intervals bracket the worst modeled bits, rounded outward. Seeing only prefixes while choosing sizes preserves the fresh-target screen through cap 6; cap 7 fails. If full openings are visible, caps 2 and 5 still pass for a fresh target. A target prefix fixed *before* the requests removes the cost of hitting a favored prefix afterward; even cap 2 then misses. [RUNS](RUNS.md) gives the bounds and assumptions.

**CHECKED — free retries.** Fixing messages before releasing signatures is insufficient if the host gets free prefix previews: even a small cap allows all paid signatures to occupy one prefix. A deterministic anchor reused with new members also breaks fairness. At nine bits, a target in the sole occupied prefix sees 16 prior visits on average: **86.92143 conditional bits**, or **95.92143** for a uniform target (add nine). Counting only broadcast signatures gives no lifetime bound on openings already released. Reserving a fixed capacity before any observable prefix, without refunds, bounds abandoned attempts by the fair-group row. Private rejected randomizers expose no forest leaves.

**For the maintainer.** Use this for several spends from one backup key. A wallet fixes each input’s digest and key before calling the device. The device must select randomizers internally and finish the winning candidates; a signing-only interface must build a full signature per trial. Cap groups at 20 and reserve 20 lifetime slots per attempt across copies of the key. Release the group atomically. Nodes need a versioned transaction witness with defined placement, unique input assignments, key/mode checks, sighash and witness commitments, exact lengths and limits charged per expanded input. Verify every input. Keys, outputs, stateful signing, curve checks and the individual stateless verifier stay stock. A single input or unrelated keys save nothing.

**Open proof obligations.**

- Prove the transcript-derived prefix and all unfiltered bits behave as modeled under adaptive signing and hash queries, including collisions, private trials, partial releases, timeouts and restores.
- Bound all other hash, one-time-signature and multi-key terms, and the quantum case. This classical forest term alone cannot establish the draft’s category target.
- Validate crash-safe reservations, timing leakage and atomic release on a device; obtain independent interoperability vectors and a consensus review of canonical encoding, resource limits and fallback.
