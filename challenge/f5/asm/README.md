# Machine images and tests for F5_2871

Base: the accepted entry, organizer master `de9b7034946b` ("Accept submission 89d567f1-...")
(claim: S 2,871, C 574,200, A 13,192; layout message 48, secret key 0,
public key 32, signature 80). Tooling copied and adapted from `../../carry1/asm/`. No Lean is
compiled here. The routine map is [MAP.md](MAP.md); working notes: [NOTES.md](NOTES.md).

## Files

| File | What it is |
|---|---|
| `rv.py` | RV64IM encoder (labels, one word per mnemonic) and independent decoder; unchanged copy of carry1's |
| `leanwords.py` | reads the leader's word lists, `rodataBytes`, the `*_length` / `dataBase_*` facts (Images.lean), every abbrev and `codeAt` slice of AutoLayout.lean; LLVM disassembler (the Rust toolchain's libLLVM) |
| `extract.py` | D1: writes `images/f5_{keygen,sign,verify}.{code,data}` and `images/labels.json`, with checks |
| `f5run.c` | D2: the test interpreter (copy of `c1run.c`, adapted; section D2) |
| `test_f5.py` | D3: end-to-end test with a reference audit of every verify run |
| `disasm.py` | D4: generated `src/` once from the extracted images (refuses to overwrite without `--force`) |
| `src/f5_{keygen,sign,verify}.s`, `src/f5_rodata.s` | D4: the re-assemblable source (rv.py syntax, AutoLayout labels, generated `<label>__<n>` names elsewhere); the place for later edits |
| `build.py` | D4: assembles `src/` into `build/f5_*.{code,data}`, writes the listings `images/f5_*.lst`, `--check` compares with the extracted images |
| `MAP.md`, `mapdata.py` | D5: the routine map; `mapdata.py` measures and fills its tables (`images/mapdata.json`) |
| `f5format.py` | D6: reference of the wire format, the layer digest decoder, the requests and the hypertree half of the verifier; self-tests and RAM checks |
| `plant_f5.py` | D7: 13 single-word defects of the verify image; each must make `test_f5.py` fail |
| `images/` | extracted images, labels, listings, `mapdata.json` |

## Reproduction commands (from this folder)

Scratch (the compiled interpreter `f5run`, the D3 cache of keys and signatures, snapshots):
`./work/f5-asm/` (`--work DIR` to change). `test_f5.py` compiles
`f5run.c` there (`cc -O2 -Wall`) when the binary is missing or older than the source.

| Component | Command | Last line printed | Time |
|---|---|---|---|
| D1 | `python3 -B extract.py` | `extracted: keygen 208 / sign 1473 / verify 1193 words, data 848 bytes at 0xfffcb0 (keygen none, sp 2^24); 206 abbrevs (22 ADDR, 183 code labels), 39 slices; A = 13192` | 0.2 s |
| D4 | `python3 -B build.py --check` | `CHECK OK: keygen, sign, verify code and data identical to the extracted images` | 0.6 s |
| D2 + D3 | `python3 -B test_f5.py` | `ALL F5 TESTS PASSED` | 16.5 s (4 signatures of 1.7 to 1.9 s each; 972 audited verify runs) |
| D3 again | `python3 -B test_f5.py --reuse` | `ALL F5 TESTS PASSED` | 6.5 s (keys and signatures from the cache) |
| D6 | `python3 -B f5format.py` | `F5FORMAT SELF-TESTS PASSED` | 13.3 s (4 signs with snapshots; 674,773 counters re-searched in Python) |
| D7 | `python3 -B plant_f5.py` | `ALL 13 PLANTED DEFECTS CAUGHT` | 1.3 s |
| D5 | `python3 -B mapdata.py` | `MAPDATA DONE` (after `filled 5 sections of MAP.md`) | 12.8 s |

Order: `extract.py`, `build.py --check`, `test_f5.py` (writes the cache the last three read), then any of the
others. To test edited images: `python3 -B build.py`, then `python3 -B test_f5.py --reuse --code-dir build` (a new
verify image) or `--sign-dir build --code-dir build` (new keygen or sign images; the cache is keyed by them, so it
re-signs).

## D1 · Extraction

`extract.py` reads `keygenCode` (208 words), `signCode` (1,473), `verifyCode` (1,193) and `rodataBytes` (848) from
Images.lean and checks: the counts against the numbers above and the tree's `*_length` theorems; the data list of
each `Image` (keygen `[]`, sign and verify `rodataBytes`); `dataBase = 16 floor((2^24 - D) / 16)` = 0xfffcb0 for
sign and verify (= AutoLayout `DATA_BASE` and the `dataBase_*` theorems), 2^24 for keygen; every word inside rv.py's
decoded subset; all 183 code labels (KG 13, SG 92, VF 78) inside their image and word aligned; each of the 39
`codeAt` slices equal to the image's words at its offset, its address = 0x1000 + 4 x offset and labelled by the
routine's own `*_PC_*` abbrev; the slices tile each image (contiguous, from word 0 to the last); A = 4 x 2,874 + 2 x 848 =
13,192 = claim. `labels.json`: data bases, sizes, the 22 `ADDR_*` RAM addresses, the labels per program, the
slices.

## D2 · The interpreter `f5run.c`

A copy of `c1run.c` (same instruction semantics and costs: 1 cycle per instruction, 4 per M-extension instruction
including the W forms, 130 per compression block for HASH and no instruction charge, HALT 1), adapted:

- Default signature 2,871 bytes. The layout is claim.json's: sk at 0 (32 B), pk 32 (16), message 48 (32),
  signature 80 (2,871, ending at 0xb87); inputs: keygen sk; sign sk ++ msg; verify pk ++ msg ++ sig. Output: keygen
  `--out FILE 16` reads the pk at 32, sign reads 2,871 bytes at 80.
- Code at 0x1000 + 4 i (separate, immutable); data at `16 floor((2^24 - D) / 16)` (0xfffcb0 for sign and verify;
  keygen has no data, so 2^24); sp = that address, pc = 0x1000, other registers zero, memory zero except data and
  inputs (RULES.md "Code and memory", Riscv.lean `dataBase`, `initialMachine`).
- HASH (t0 = 0): a0 input, a1 length (nonzero multiple of 64), a2 output, both 8-aligned, in range; input read
  before the answer is written; HALT (t0 = 1) exit a0; other t0 fails at 1 cycle.
- Counts per run: cycles, compression blocks, HASH calls, steps, M-extension operations, and a SHA-256 of the
  ordered query transcript.
- New options: `--snap PC ADDR LEN FILE` (registers and a RAM window at every arrival at PC; up to 16),
  `--profile FILE` (executions and cycles per code word), `--memmap BOUNDS FILE` (per routine, the bytes read and
  written, HASH input and answer included), `--max-cycles N` (the tests pass C + 1). Kept from c1run: `--measure`,
  `--interval`, `--wlog`, `--rwatch`, `--poison`, `--log-hash`, `--dump`, `--load`, `--stop-pc`, `--batch`, mode
  `bare`.

Decisions where the rules leave room, or where c1run differed from the Lean model:
1. H is the random oracle; SHA-256 (CommonCrypto) stands in for it. Every count is the scheme's and does not depend
   on that choice; the answers do.
2. Failure costs follow Riscv.lean `execute`: a decoded instruction that fails (misaligned or out-of-range load or
   store) and EBREAK cost 1 cycle; invalid HASH arguments and an unknown syscall 1 cycle; an undecodable word or a
   bad fetch 0. c1run charged 0 for a failing load or store and for EBREAK: changed. None of the leader's runs here
   faults, so no measured number depends on it.
3. FENCE.I fails (RULES.md "Faults"); c1run executed every MISC-MEM word as a no-op FENCE: changed. FENCE stays a
   no-op.
4. The termination ceiling is 2^36 cycles (RULES.md CYCLE_LIMIT; Lean counts steps, each at least one cycle).
5. f5run's decoder is the interpreter's, not Lean's: it is not a validator of encodings. The images' words are
   validated separately (rv.py's independent decoder on every word, LLVM in the listings).
6. Keygen's data list is empty: sp starts at 2^24, so its stack writes land below 2^24 (as in the leader).

## D3 · End-to-end test (`test_f5.py`)

Keys `sk_k = SHA-256("f5 test key k")`, messages `SHA-256("f5 test message k/j")`, k, j in {0, 1}.

| k, j | keygen blocks | sign blocks | sign cycles | sign time | verify blocks | verify cycles | counters ctr0..ctr3 |
|---|---|---|---|---|---|---|---|
| 0, 0 | 355,071 | 3,902,078 | 659,708,062 | 1.9 s | 2,349 | 436,978 | 49381, 214003, 1817, 13462 |
| 0, 1 | 355,071 | 3,662,600 | 620,806,498 | 1.8 s | 2,349 | 436,975 | 68545, 40339, 19354, 105391 |
| 1, 0 | 355,071 | 3,599,770 | 604,696,412 | 1.7 s | 2,349 | 436,907 | 52386, 26718, 10016, 19262 |
| 1, 1 | 355,071 | 3,472,004 | 582,499,111 | 1.7 s | 2,349 | 436,992 | 1550, 8302, 15926, 28305 |

Keygen: 355,071 blocks, 353,791 HASH calls (= the tree's KEYGEN_COMPS and KEYGEN_CALLS). Every signature is
2,871 bytes, decodes and re-encodes under `f5format` to the same bytes, and verifies with exactly 2,349 blocks
(VERIFY_COMPS) and at most 436,992 cycles (C = 574,200). One signature takes 1.7 to 1.9 s of machine time. Sign
blocks of (0, 0) = SIGN_DET_COMPS 3,403,900 + 219,511 salt-walk trials + 278,667 digest trials, exactly.

Altered signatures, 50 per signature, 200 in all, all rejected: 34 single-bit flips (one chain node of each field
kind: bgs0, bgsHi, bgs5 guard and edge, bgsLo, bgsL guard and edge, each layer's WOTS chains, uPath0; uPath,
uncarried auth and the four carried auth[l][0] lo bits; chain and Merkle mid bits, carried mids included; six tail
bits), 12 single-field edits re-encoded canonically (each counter + 1, each counter's top bit or, for ctr2, its
base-5 digit + 4, a salt bit, a chain quint, a Merkle quint, the lowest transmitted bit of a carried node), and 4
out-of-range tails (5^179 2^224; that plus the honest quints; 2^640 - 1; top = 2^224 + (top mod 2^222)). Then a
decoder sweep: for each signature and layer, 48 counters ctr_l + 1..48 (a fresh digest at that layer after an
honest prefix): 768 runs, all rejected.

Every verify run (4 honest, 200 altered, 768 sweep) is audited, not just its verdict: it runs with
`--log-hash` on the layer digest's ECALL and `--max-cycles C + 1`, and must halt (no fault), give the verdict of
`f5format.ref_verify` (Spec `verifyStructF` with the BGS root taken from the machine's first digest request), use
exactly the reference's blocks, and issue exactly the reference's layer digest requests. Stopping points seen
(blocks: count over the 200): 0 tail out of range (16), 1 message gate (12), 456 / 859 / 1,284 / 1,783 layer 0..3
digest rejected (58 / 37 / 32 / 24), 2,349 public key (21). These are `1 + 454 + sum_{i<l} (1 + V_l + 6 + h_l) + 1`
with V = 386, 408, 483, 552 and h = 10, 10, 9, 8. Largest on a rejected input: 2,349 blocks and 436,990 cycles on
the altered signatures, 437,001 cycles on the sweep (above the honest maximum 436,992, 137,199 under C).

## D4 · Disassembly and the re-assemblable source

`disasm.py` wrote `src/` once: one instruction per line, the AutoLayout labels where they exist, every other
branch or jump target named `<nearest label above>__<words after it>`, operands of branches and jumps always as
labels; `src/f5_rodata.s` as 106 `.dword` lines. `build.py` assembles with `rv.Asm`, decodes every emitted word back
with rv.py's independent decoder, writes `build/` and the listings `images/f5_*.lst` (word, pc, hex, rv.py text,
LLVM text, labels, branch targets by name), and `--check` compares code and data byte for byte with the extracted
images: identical for all three.

## D5 · MAP.md

Per routine of sign and verify: label, word range, size, purpose, registers, RAM read and written (measured), proof
files; in detail (a) the digest decoder and the counter search, (b) the splice and the clear, the chain step
counts, (c) pack and unpack with the carried widths and the mixed-radix tail, (d) the 848 data bytes, (e) RAM, free
RAM and the stack, (f) measured cycles per routine and the verifier's split by phase.

## D6 · `f5format.py`

The wire format (decode never fails and marks an out-of-range tail; encode asserts the cleared carry and counter
bounds), field names, the digest decoder (`merkle_words`, `carry_digits`, `extract_digits`, `payload`,
`wots_valid`, `wots_accept`, `carry_target/clear/splice`), the requests, and the reference verifier used by D3.
Self-tests: Spec sizes and limits; the four layer rows of the image's data equal the Lean parameters; 525 round
trips (random, all-maximum, all-zero structures; random bytes whose tail is in range); out-of-range tails marked
invalid; every sampled wire bit, and every tail bit, changes the decoded structure or its validity; 8,000 digest
words built from digits and payloads decode back. RAM checks on the 4 D3 signatures (snapshots with `--snap`):
verifier, per layer: the digest request in HBUF = the reference's (lf, ctr, ta; child root = the previous layer's
root), the decoder's verdict and payload (a0, a1) and the L digits in WOTS_DIG = the reference on SHA-256 of the
request, every chain's start digit, step count, node and w0 base at `run_chain_c`, the spliced auth[l][0] =
`carry_splice`; signer, per layer: the target = AUTH0's low P bits, the counter s4 = the signature's, the accepted
digest's digits, and no smaller counter accepts (674,773 counters re-searched in Python), the cleared auth[l][0] =
`carry_clear(AUTH0)` = the signature's node.

## D7 · Planted defects (`plant_f5.py`)

13 single-word changes of the verify image, all caught by `test_f5.py`:

| Defect | Word | Caught by |
|---|---|---|
| decode: q0 < R not checked | 336 | an altered signature stopped at 1,284 blocks, reference 859 |
| decode: q1 < Q1 not checked | 341 | stopped at 859, reference 456 |
| decode: last digit < w not checked | 371 | a run over C + 1 cycles (a negative chain step count) |
| decode: payload Q1 q1 + q0 | 342 | the honest signature rejected |
| splice: not spliced | 1119 | the honest signature rejected |
| splice: every auth node but auth[l][0] | 1118 | the honest signature rejected |
| tail check: none | 488 | out-of-range tail stopped at 1 block, reference 0 |
| tail check: limb 7 not checked | 480 | out-of-range tail stopped at 1 block, reference 0 |
| counter bound: ctr3 read as 20 bits | 536 | the honest signature rejected |
| counter bound: ctr2's base-5 digit dropped | 532 | the edit ctr2 + 4 x 2^20 accepted |
| counter bound: ctr0 read as 24 bits | 521 | the honest signature rejected |
| chain steps w - 2 - d | 1070 | the honest run over C + 1 cycles |
| message gate: w0 >> 37 < 1390 not checked | 183 | a tail bit flip stopped at 456, reference 1 |

The audit (exact stopping points) is what caught the q0, q1, gate and both tail defects: each was first seen as a
run stopping at a different block count than the reference, not as a wrong verdict.

## Surprises and observations

- Verify word 369 (`bltu t1, t6, wed_fail`, sign word 396) is redundant: the unsigned `bgeu t2, a5` at 371 already
  rejects `S - prefix < 0`; D3 passes with it removed (an equivalent mutant, not one of the 13).
- Sign words 67..405 and verify words 40..378 are byte-identical (the shared routines); keygen has its own copies of
  four of them.
- The machine never tests `carryTarget(auth[l][0]) = 0`: unpack shifts the carried value left by P, so it is zero by
  construction (Wire.lean `decode_cleared`); the splice is a plain OR.
- AutoLayout's verify prefix is `VF_` (the 2,881-byte tree used `VR_`).
- Images.lean says it was generated by `asm_f5_2871.py`, which is not in the tree; `src/` stands in for it.
- No label disagrees with the code: every slice's word list equals the image, every slice address carries its own
  label, the slices tile each image.
- The tree's own counts are reproduced exactly: KEYGEN_COMPS 355,071, KEYGEN_CALLS 353,791, VERIFY_COMPS 2,349 on
  every accepted signature, and the signer's blocks = SIGN_DET_COMPS + the two searches' trials.
- No verify run faulted on any input tried (the 972 audited runs of D3 all halted).

## Not done / open

- Paths not taken by these runs (for example a signer whose counter search is exhausted) were not measured; MAP's
  RAM columns and free-RAM list are from honest runs.
- The BGS half of the verifier is checked against the reference only through the honest signatures and the
  rejections it causes (the reference takes the machine's BGS root); a Python BGS verifier is not written.
- Keygen is extracted, assembled and run, not mapped.

## Dense step (f5/SPEC.md step 1: 2,870 bytes)

Contract: `../SPEC.md` sections 2, 4, 5, 6 (the rank order frozen there); design notes `../../radical/d4-f5dense.md`
sections 2 and 3. Layout, patch list and footprint: [LAYOUT.md](LAYOUT.md). Nothing of the leader's files above is
changed by this step (the leader's tests still pass: `build.py --check`, `test_f5.py --reuse`).

| File | What it is |
|---|---|
| `dense_ref.py` | E1: the decoder of SPEC section 2 (counts, split prefixes, unrank, rank, word level) |
| `f5dformat.py` | E1: the 2,870-byte wire (SPEC section 4) and the reference verifier with the dense decoder (`ref_verify`, with a forced-answer option) |
| `tables.py` | E2: the table bytes (`build/f5d_tables.bin`), the patched legacy data (`src/f5d_rodata.s`), `images/f5d_layout.json` |
| `src/f5d_sign.s`, `src/f5d_verify.s` | the leader's sources with the patched lines marked `PATCH: <why> (was ...)` |
| `src/f5d_dense.s` | E3: `dense_eval`, 130 words, appended to both images |
| `build_f5d.py` | E3/E4: assembles `build/f5d_{keygen,sign,verify}.{code,data}`, listings `images/f5d_*.lst`, the patch list of LAYOUT.md, checks |
| `unit_dense.py` | E5: the decoder alone on 5,140 synthetic answers (a driver appended in a test image) |
| `test_f5d.py` | E5: end to end, with the reference audit; runs `unit_dense` first |
| `footprint_f5d.py` | E2 facts: per-routine write footprint, nothing written in the tables or legacy data |
| `plant_f5d.py` | E5: 29 planted defects (code words and data bytes) |
| `emit_lean.py` | E6: `../lean/ShrincsGolfCandidate/F5_2871/Machine/{Images,AutoLayout}.lean`; `--check` |

f5run gained `--pc ADDR` (start address, for test drivers), `--poke PC NTH ADDR HEX` (write bytes at the NTH
arrival at PC: the forced-answer hook) and `sp_min` in its JSON (the lowest value an instruction wrote to sp).
Concurrent runs share `unit.*` and `cache_f5d.json` in the default scratch directory.
The option `--work DIR` selects an isolated directory.

| Component | Command | Last line | Time |
|---|---|---|---|
| E1 | `python3 -B dense_ref.py` | `DENSE_REF SELF-TESTS PASSED` | 0.8 s |
| E1 | `python3 -B f5dformat.py` | `F5DFORMAT SELF-TESTS PASSED` | 1.3 s |
| E2 | `python3 -B tables.py` | `TABLES DONE` | 0.2 s |
| E3/E4 | `python3 -B build_f5d.py` | `BUILD_F5D OK` | 0.5 s |
| E5 | `python3 -B test_f5d.py` | `ALL F5D TESTS PASSED` | 26.3 s (9 signatures of 1.8 to 1.95 s; `--reuse` 6.4 s) |
| E5 | `python3 -B unit_dense.py` | `UNIT_DENSE PASSED` | 0.8 s |
| E2 | `python3 -B footprint_f5d.py` | `FOOTPRINT OK` | 5.2 s |
| E5 | `python3 -B plant_f5d.py` | `ALL 29 PLANTED DEFECTS CAUGHT` | 18.5 s |
| E6 | `python3 -B emit_lean.py` then `--check` | `EMIT_LEAN DONE`, `EMIT_LEAN CHECK OK` | 0.4 s |

### E1 · References

`dense_ref.py`: counts `n(i, j)` row by row; `H(u)` inclusive split prefixes (`H(u1) = C` asserted, and C equal to
the leader's `layerCount` literals); unrank by binary split search, division by `n(b, s - u)`, then each half digit
by digit; `rank_of` its inverse; the word level (flat X, valid `1 <= X <= T C`, label, rank, `X = 1 + t + T r`).
Self-tests: the gate `2^125 < T C < 5 2^125` for the four layers (T C = 3.62, 4.18, 3.63, 3.72 x 2^125); `a, b`,
`u0, u1` equal to DenseRank.lean's values; every count below 2^63, C below 2^113; exhaustive on five small shapes
(`(L, w, s)` = (4, 3, 4), (5, 4, 7), (6, 3, 5), (3, 5, 6), (1, 4, 2)) against brute-force sorted enumeration in the
frozen order, both directions; on the four layers 4,864 ranks (0, C - 1, both sides of every split boundary, 300
random per layer) round-trip with valid tuples; X = 0, 1, T C, T C + 1, 5 2^125 - 1. `f5dformat.py`: encode,
decode, 508 round trips (random, extreme, random bytes with a legal tail), the two integers either side of the cutoff
(5^179 2^223 - 1 decodes and re-encodes to itself, 5^179 2^223 is rejected), other illegal tails, every sampled wire
bit and every tail bit changes the structure or the tail's legality; the Merkle-middle offsets of the carried slots
are 65, 196, 326, 444 (the study's). The study's canonical tail test (after dividing out the quints: limbs 7..19 zero
and bit 31 of limb 6 clear) is exactly `tail < 5^179 2^223` (the quotient is the top; its bit 223 is limb 6's bit
31); it is implemented that way and exercised by the cutoff neighbours in E5.

### E2 · Tables and layout

"Half" form, 230,264 bytes, as LAYOUT.md section 2. Data of sign and verify: tables, 8 pad bytes, a 4,096-byte
stack room, the 848 legacy bytes at 0xfffcb0 (data base 0xfc6930, 235,216 bytes). Decision: the study's layout; the
stack room is 4,096 bytes (a first build used 256; the deepest frame chain is 240 bytes, and
we preferred margin for coarse stack bounds in the proofs to 7,680 bytes of A). LAYOUT.md section 3 gives every
range as first and last byte, the loader's sp, the sp after the shims and the deepest sp measured. The entry
shims keep the leader's initial sp (0xfffcb0) for its code, so every address of the leader's code and proofs is
unchanged. `footprint_f5d.py` measured, over an honest signature, an honest verification and six rejected ones,
that no routine writes the tables, the pad or the legacy bytes (table in LAYOUT.md section 6).

### E3 · The routine

`dense_eval` (`src/f5d_dense.s`): 130 words, appended at sign word 1,473 and verify word 1,193, the same words in
both; the old `wots_eval_digest` entry word is `jal zero, dense_eval`; its next words hold the shims (sign
341..344, verify 314..319), the rest of the old body is dead. Same interface, clobbers (t0..t6, a0, a1, a3..a7) and a
smaller write footprint (the L digits only); no stack, no RAM scratch. Cycles per call, including the entry jump
and return: bound `692 + 12 ceil(log2 m) + 12 (L - 2) + 6 s` = 3,566 / 4,004 / 4,556 / 5,876 (layers 0..3); measured
maxima 3,481 / 3,922 / 4,471 / 5,786 (5,140 answers); a rejected word at most 46 (measured 43). Honest verification
451,302..452,122 cycles (the leader's 436,907..436,992), C = 574,000.

### E4 · Codec and parameter patches

Verify 28 words (entry, decoder entry, two shims, tail offset, canonical-tail shim, 12 top-field shifts and masks,
middle copy count and remMid byte, four carried P), sign 23 words (entry and its shim, decoder entry, four carried P,
middle count and remMid byte, 10 top-field shifts, tail offset), 28 legacy dwords (per layer T C (2), count base,
split base, stride, u0 | m << 32, P). Every one, with its old and new word and why: LAYOUT.md section 4. The
signer's target, its clear and the verifier's splice needed no code change: they read P from the legacy row.

### E5 · Tests

`test_f5d.py` (3 keys x 3 messages, the keys and messages of `test_f5.py`):

| k, j | sign blocks | = 3,403,900 + salt-walk + digest trials | sign cycles | verify cycles | counters |
|---|---|---|---|---|---|
| 0, 0 | 3,676,186 | 219,511 + 52,775 | 612,600,288 | 451,969 | 153, 6392, 29338, 16888 |
| 0, 1 | 3,593,614 | 25,067 + 164,647 | 604,015,501 | 452,021 | 60583, 24554, 76194, 3312 |
| 0, 2 | 3,700,857 | 100,338 + 196,619 | 621,511,733 | 452,055 | 1016, 113897, 22589, 59113 |
| 1, 0 | 3,556,030 | 87,484 + 64,646 | 594,753,813 | 452,122 | 5209, 2079, 52564, 4790 |
| 1, 1 | 3,540,943 | 14,017 + 123,026 | 594,524,246 | 451,938 | 5669, 358, 85502, 31493 |
| 1, 2 | 3,586,831 | 35,526 + 147,405 | 602,422,542 | 451,605 | 2914, 94906, 26425, 23156 |
| 2, 0 | 3,718,117 | 144,356 + 169,861 | 623,123,128 | 451,302 | 48835, 18803, 70407, 31812 |
| 2, 1 | 3,535,011 | 14,205 + 116,906 | 593,409,510 | 451,331 | 35234, 11118, 62366, 8184 |
| 2, 2 | 3,826,085 | 180,826 + 241,359 | 642,128,908 | 451,689 | 32831, 118029, 65800, 24695 |

Every signature: 2,870 bytes, decodes and re-encodes to itself, verifies with exactly 2,349 blocks; key generation
355,071 blocks; the signer's blocks equal SIGN_DET_COMPS plus the two searches' trials exactly (checked per
signature; the salt-walk trials recomputed from the key and the signature's salt). Trials per layer over the 9
signatures (mean vs the expected 1/p, p the exact acceptance probability of a trial, the same as the leader's to a
relative 2^-120): 21,384 vs 45,220 (z -1.58), 43,349 vs 78,383 (-1.34), 54,577 vs 45,142 (+0.63), 22,606 vs 21,997
(+0.08): consistent. Every verify run (9 honest, 306 altered, 36 forced answers, 432 sweep counters) is audited
against `f5dformat.ref_verify` (verdict, exact blocks, every layer digest request) under `--max-cycles C + 1`.
Altered: 24 bit flips per signature over every field kind (BGS chains, WOTS chains, uPath0, uPath, uncarried auth,
the carried nodes' transmitted bits, chain, Merkle and carried mids, eight tail bits), 6 canonical field edits (a
counter + 1, a counter's top bit or base-5 digit, a salt bit, a chain quint, a Merkle quint, a carried node's lowest
transmitted bit), the cutoff neighbours (5^179 2^223 and minus one; the honest quints with top 2^223 and 2^223 - 1).
Forced answers through `--poke` on HOUT at the decoder's entry: X = 0, T C + 1 (rejected at that layer's digest), 1
and T C (valid: rejected at the public key). Stopping points (altered + forced, 342 runs): 0 tail (18), 1 gate (54),
456 / 859 / 1,284 / 1,783 layer 0..3 digest (35 / 25 / 50 / 42), 2,349 public key (118). Largest rejected run:
452,452 cycles (sweep 452,455). Note: with the dense decoder T C / (5 2^125) = 72 to 84 per cent of all digest words are valid,
so a changed counter now often passes its digest and is rejected at the public key: 222 of the 432 sweep runs here,
against 21 of 768 for the leader in D3.

`plant_f5d.py`: 29 defects, all caught: 14 in `dense_eval` (borrow, both range-check branches, label mask, signer
compare, rank shift, split search, split borrow, u0 field, division bit, division steps, row step, last digit, probe
comparison), 7 in unpack and the shims (tail offset, bit 223 check, ctr3 shift, a carried P, middle count, remMid
byte, the stack shim set to 2^24), 3 in pack (remMid byte, ctr0 shift, a carried P; re-signed on one key and
message in a separate work directory), 5 data bytes (a count entry, a split prefix low byte, a split prefix high
word, a legacy T C, a legacy P). Two candidates were not defects and are not counted: copying 171 middle bytes (the
extra byte is overwritten by remMid) and leaving sp at the loader's value (the program still works; the shim exists
only to keep the leader's stack addresses).

### E6 · Lean files (not built here)

`emit_lean.py` writes `../lean/ShrincsGolfCandidate/F5_2871/Machine/Images.lean` and `AutoLayout.lean`.
Images.lean: code lists and the 848 legacy bytes as literals; `denseTables` computed from the ranking package's own
`cnt` and `splitPrefix` (F5d/DenseRank.lean, reached through Spec -> DigitsCarry; the earlier local mirror is gone):
`leBytes`, `denseU`, `denseCountRow`, `denseCountBlock`, `denseSplitBlock`, `denseLayerBlock` (per layer), `denseTables`
(the four layer blocks appended), `denseData = denseTables ++ List.replicate 4104 0 ++ rodataBytes`. A diagnostic
build showed that the kernel constructed the entire 230,264-byte list (13.7 GB). Every statement about the data
is STRUCTURAL: `length_flatMap_const` (a flatMap of equal-length pieces), `leBytes_length`, `denseCountRow_length`,
`denseCountBlock_length`, `denseSplitBlock_length`, `denseLayerBlock_length` (by rewriting), the four layer sizes by
`decide +kernel` on small arithmetic only, `denseTables_length` and `denseData_length` by `omega`; byte sizes and data
bases by `show` + `omega` from the lengths; `algorithm_bytes` likewise; `admission` per image: the byte size, then
`LayoutValid` with `Riscv.dataBase` rewritten to its value, leaving a decision about the four buffers and one number.
The only `decide +kernel` on lists are the literal code and legacy lists' lengths (as in the leader). AutoLayout.lean:
every leader address and label unchanged, 44 slices (the leader's 39 regenerated, `CODE_wots_eval_digest` split into
`SG_`/`VF_` lists, plus the three shims and `CODE_dense_eval`), new data abbrevs; its `codeAt` decisions read only
`image.code`. `--check`: the lists equal the assembled images, every slice equals the image at its offset, every
leader label at its address, the ranking package defines the names used and the import chain reaches it, no
decision on an image or the data list, the table formula's Python value equals `build/f5d_tables.bin`.

Built on the build host (`../tools/vmbuild.sh f-asm <module>`, run from `CH/f5`): `...Machine.Images` `BUILD_EXIT=0 LOG=f-asm-20261206T053133.log` (13.9 s for the whole
remote build), `...Machine.AutoLayout` `BUILD_EXIT=0 LOG=f-asm-20261206T053146.log` (3,396 jobs; the
module 9.3 s), no warnings, no `sorry`. Lessons from the builds on the way (each measured):
- a `show` or `rfl` whose definitional check meets `denseData.length` inside Nat arithmetic makes the elaborator
  evaluate the list (maximum recursion depth); `omega` did the same on a goal holding `rodataBytes.length`;
- `rw` or `generalize` with the four `denseLayerBlock_length_k` facts in a goal holding all four layer lengths cost
  about 140 s per theorem (one Images build took 297 s; one was killed by the memory cap, BUILD_EXIT=143); the same
  step by `simp only` takes well under a second (its discrimination tree never matches one layer against another);
- so the two totals are `simp only`, everything else `rw` with the length lemmas, and no `omega` remains.

A = 832 + 241,628 + 240,508 = **482,968** (with the 4,096-byte stack room; 475,288 with the first build's 256).
