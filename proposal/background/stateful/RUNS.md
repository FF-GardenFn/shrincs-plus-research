# Reproduction and command log

Run from the workspace root with Python 3. All computations were serial, offline and used only the standard library. `-B` suppresses bytecode files. **CHECKED:** below are the exact expected stdout and observed wall/user/system seconds. Timings vary by machine. The file and memory checks are at the end.

## Calibration: wire fields and SHA padding

Reads the parameter constants from the supplied draft. The published endpoints are used only as assertions after independent calculation. A padded SHA-256 message of length `b` takes `ceil((b+9)/64)` blocks; for an address hash the full public-seed block has already been absorbed. The two `H_msg_sf` frames have 107 and 73 bytes; the chain-tip frame has 534 bytes after that seed block. The examples below separately count blocks from real frames.

Command: `/usr/bin/time -p python3 -B baseline.py`. Timing: `real 0.07, user 0.01, sys 0.01` seconds.

```text
n=16 w=16 chains=32 sum=240 chain_bytes=512
verify: H_msg_sf=4 H_grind=1 F=240 T_sf=9 H=1 per level; full keygen WOTS leaf=521
depth=1 size=548 verify=255 C/B=0.465328
depth=255 size=4619 verify=509 C/B=0.110197
growth: path=4064 index=7 total=4071 verify=254
```

## Fixed-sum counts and two independent unrankers

The suffix recurrence counts bounded base-16 strings. An independent inclusion–exclusion coefficient checks the cardinality. The boundary run includes both sides of every split. A probe is one candidate digit, with range/reflection and comparison; there are 30 nonfinal searches plus at most 240 skipped digits. The prefix reflection may require one wide subtraction per lookup. Table sizes count packed data, not code or allocator overhead.

Command: `/usr/bin/time -p python3 -B ranks.py`. Timing: `real 0.14, user 0.13, sys 0.00` seconds.

```text
C=5181241160064611531897369560287267312 count cells=1032 rows=8256 bytes prefixes+C=1936 total=10192 bytes
build rows: 1032 adds 784 subtracts; split: 121 squares 121 adds 1 shift
unrank bounds: 8 split comparisons, 1 divmod, 270 digit probes, 240 skipped digits
checked 780 ranks including both sides of every split; gate OK
no-table alternative: 16 constant bytes, <=511 counts, <=4088 terms, <=89936 small mul/div pairs, <=241 squares, 1 divmod; identical ordering
```

## Prices at the draft parameters

`p99` is for work expended, including an exhausted search. For cap `A` and success `p`, the mean is `[1−(1−p)^A]/p` and the percentile is `min(A,ceil(log(.01)/log(1−p)))`. Numbers assume fresh independent uniform hash outputs; they are not timings or a proof about SHA-256. The independent byte for the raw gate comes from the same SHA-256 call as the original nibbles. The randomizer comparison tries consecutive 128-bit values starting at the draft PRF result. It compares two calls/four blocks per `H_msg_sf` trial with the original two calls/four blocks once plus one block per counter trial.

Command: `/usr/bin/time -p python3 -B prices.py`. Timing: `real 0.07, user 0.02, sys 0.01` seconds (0.03 s before the compact/full-byte comparison).

```text
log2 C=121.962709 sqrt-search exponent=60.981355 whole labels=65 payload=6.037291 bits
128-bit modulo: max fiber=66; min-entropy=121.955606
wide byte label: max fixed-pair mass <=2^(-129.962709)
draft/range/dense6: p=0.0152262993 uncapped=65.676 capped mean=65.676 p99=301 log2(miss)=-1450.696
raw+byte: p=0.0000594777 uncapped=16813.015 capped mean=16472.023 p99=65536 log2(miss)=-5.624
rank+wide byte: p=0.0039062500 uncapped=256.000 capped mean=256.000 p99=1177 log2(miss)=-370.053
dense6 range mass=0.974483; raw+byte P(exhaust)=0.020281
d=1: spare index bits=7; dense6 whole bytes alone/tight=0/1; hypothetical short nodes bytes alone/tight=0/1 verify=256; dense6+short (tight)=1
d=255: spare index bits=0; dense6 whole bytes alone/tight=0/0; hypothetical short nodes bytes alone/tight=31/31 verify=764; dense6+short (tight)=32
centred l=32: sum=240 log2 count=121.962709
centred l=33: sum=247 log2 count=125.940468
centred l=34: sum=255 log2 count=129.919382
34-chain counterless comparison: size delta=30 verify delta=14
compact+dense6 d=1: U min/max=544/546; any max=546
compact+wide byte d=1: U min/max=543/546; any max=546
compact+dense6 d=255: U min/max=4608/4610; any max=4618
compact+wide byte d=255: U min/max=4607/4610; any max=4617
i=1: compact+dense6 mean header bytes=0.374569, marginal saved=0.629889
i=1: compact+wide byte marginal saved=0.641205
one pad, one-join spine: keygen delta mean=255.000 p99=1176 log2(miss)=-185.027; cached signing search=0
uncached example: sign delta mean/p99 calls=497.000/1418 compressions=505.000/1426
doubled nonroot nodes, U255: keygen +510; uncached sign at depth 1/255 +509/+255
grind R instead: extra calls mean/p99=63.676/299; extra blocks=193.028/899; verify -1
paired starts: one leaf 521->505 blocks; U255 KG & uncached sign each save 4096, cached sign saves 16
```

## Canonical compact wire

The known element length selects either the exact old stateless envelope or a stateful depth. The stateful decoder rejects out-of-range indices, nonminimal integers, bad lengths and depth zero. The test exercises all depths, including indices permitted by the shape-blind verifier but not issued by either prescribed signer at that depth. The complete original signature, not just its hash, round-trips.

Command: `/usr/bin/time -p python3 -B wire.py`. Timing: `real 0.07, user 0.06, sys 0.00` seconds.

```text
d=1: i=1 sizes (c=0,1,256)=[544, 545, 546] i=0 size=547 max all indices=547
d=255: i=1 sizes (c=0,1,256)=[4608, 4609, 4610] i=0 size=4611 max all indices=4618
i=1: P(c=0)=0.015226 P(c>=256)=0.019685 mean integer bytes=1.004458; depth-1 mean saved=2.995542
all shapes: size range=544..4618; max C/B at d=1 (0.468750); round trips and rejection cases OK
```

## Signed examples and one deliberately pruned tree

Uses the draft’s SHA-256, HMAC, addresses, message binding, leaf PRFs, chain functions, and ordered joins. The stateless root is a fixed input. No stateless signatures are needed. The three stateful signatures are verified after compact encoding and decoding. The last fixture changes the tree on purpose; the 388 joins are one observation, not an estimate of the mean. The six-bit gate also restores the actual bottom sibling on each unbalanced fixture.

Command: `/usr/bin/time -p python3 -B examples.py`. Timing: `real 0.20, user 0.18, sys 0.00` seconds.

```text
U255 d=1 i=1: 548->545 bytes, 255 verify compressions
U255 d=255 i=1: 4619->4609 bytes, 509 verify compressions
U255 d=255 i=0: 4619->4611 bytes, 509 verify compressions
B2 fixture: 3 live, 1 retired, 388 extra joins, all 3 shortened openings OK
```

## Notes on the price comparisons

- **DERIVED:** the byte savings for `b` omitted bits in otherwise byte-aligned fields are `floor(b/8)`. If the index is packed tightly, add `(−k mod 8)` bits before rounding. A quotient with radix 65 carries at most `log2(65)` bits; it still has to be rounded on the whole signature. The six-bit combination in the report uses the spare high six bits of the first sibling slot to transmit `J mod 64` and sends only the shortest encoding of `J div 64` separately. This lets the verifier recover the index and counter before it needs the label. Canonical decoding in both directions is required.
- **DERIVED:** the capped mean in the one-pad example counts successful or failed work, with trial zero already present. Rebuilding without persistent cache can reuse the signed chain values: finish the 240 remaining steps, hash the tips once (nine blocks), and compute one join to have both ordinary halves. Keep ordinary siblings during this build. Add the search on top. Keygen retains the original base leaf before tweaking, so there is no fictitious credit for a cheaper dummy. If one instead insists on keeping a tweaked WOTS leaf *live*, its secret derivation must change. At the cheapest leaf join, regenerating 255 extra valid WOTS public keys costs `255×521=132,855` mean extra blocks (p99 `1,176×521=612,696`); this is a different design.
- **DERIVED:** the short-node thought experiment uses the full first SHA digest and a distinct stateful address for the second hash. Its 22-byte address plus 32-byte digest fits one padded block after the cached seed. At fixed depth keygen finalizes all nonroot nodes; uncached signing finalizes all except the signing leaf and its ancestors. No quantum or multi-target bound for this counterfactual comes from the [board description](../BOARD-NOTES.md). Packing its labels independently to whole bytes would save nothing.
- **DERIVED:** where a local target has per-draw mass `p`, the classical random-function target-hit bound is at most `q p` after `q` queries (union bound). General security of the composite scheme does not follow. In particular the [rules](https://github.com/Layr-Labs/shrincs.golf/blob/cc25945a7da0bdd6a0287bc165d7e3535871a9e6/RULES.md) prove a different type of claim about a different algorithm. The [proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338) and [discussion](../THREAD-NOTES.md) motivate preserving the standardized algorithm and attention to both block space and validation work.

## Read-only work and setup

Each command below took less than one wall-clock second. For file reads the expected output is the requested source lines, identified here rather than duplicating the sources. Edits used the workspace patch tool; all created files are in `out/`. No installers, network commands or challenge benchmarks were run.

| Command | Expected output |
|---|---|
| `pwd && rg --files --hidden -g '!.git' -g '!.aws' -g '!.codex' -g '!.agents'` | Workspace path and material inventory |
| `cat material/spec/SHRINCS.md` | Draft text |
| `rg -n '^#{2,6} \|WOTS_C_(CHAIN\|TARGET\|SUM\|OFFSET)\|grind.*compress\|prev.?state' material/spec/SHRINCS.md` | Draft headings, parameters and use sites |
| `sed -n '262,333p;379,423p;824,998p;1076,1112p;1145,1206p;1561,1666p' material/spec/SHRINCS.md` | Security rationale, parameter rows, hash frames and grind algorithms |
| `cat material/ours/README.md material/challenge/BOARD-NOTES.md material/challenge/RULES.md` | Research map, board, game definition |
| `cat material/challenge/BOARD-NOTES.md material/spec/THREAD-NOTES.md material/spec/PROPOSAL-first-post.md` | Challenge changes and proposal context |
| `cat material/ours/challenge/f5/SPEC.md` | Gate, rank order, unrank, wire |
| `cat material/ours/challenge/p824/z1/SPEC.md material/ours/challenge/p831/COMMON.md` | Three-site search and one-site pilot contracts |
| `cat material/ours/challenge/p824/k3/REPORT.md` | Floor assumptions, costs and packing |
| `sed -n '618,676p;1806,1878p;2116,2411p' material/spec/SHRINCS.md` | Addresses, tree shapes, joins and path algorithms |
| `rg -n -i 'secur\|random.oracle\|grind\|target\|dense\|proof' material/spec/SHRINCS.md \| rg 'constant\|quantum\|attack\|grind\|one-way\|proof'` | Security, grinding and rationale references |
| `sed -n '875,904p;1003,1050p;1666,1806p' material/spec/SHRINCS.md` | Stateful tip hash, PRF and chain algorithms |
| `mkdir -p out` | No output |
| `cat material/ours/challenge/p844f/tools/dense_ref.py material/ours/challenge/p848f/asm/LAYOUT.md material/ours/KNOWN-ISSUES.md` | Split ordering, folded layout and known caveats |
| `rg -n -i 'two chained\|doubled (levels\|node)\|double[- ]hash\|twice\|two hash calls\|127.bit node\|one bit shorter\|second.hash' material/challenge/BOARD-NOTES.md material/ours --glob '*.md'` | Board description and incidental matches; no transplant bound |
| `sed -n '675,816p;328,378p' material/spec/SHRINCS.md` | Addresses and tree budget |
| `sed -n '1295,1335p' material/spec/SHRINCS.md` | Stateful chain step addresses |

For the three regex commands, the vertical bar is the literal shell/regex character `|`. The initial timing command `/usr/bin/time -lp python3 -B baseline.py` produced the same successful baseline stdout in 0.03 s, then the time utility exited 1 because the system denies its `kern.clockrate` query. The portable `-p` runs above exited 0. Earlier single-script runs of the same commands took 0.02 s (baseline), 0.17/0.21 s (ranks), 0.09/0.08 s (prices), 0.12 s (wire), and 0.23 s (examples). Earlier drafts of ranks/prices lacked the subsequently added comparison lines.

Two one-off, read-only Python commands preceded the finished scripts. The first (0.13 s) was an independent calculation of the coefficient, tails and compact counter widths:

```sh
python3 -B - <<'PY'
from math import comb,log2,log,log1p,ceil
for l,s in ((32,240),(33,247),(34,255)):
    c=sum((-1)**j*comb(l,j)*comb(s-16*j+l-1,l-1) for j in range(s//16+1))
    print(l,s,c,log2(c),2**128/c)
    if l==32:
        p=c/2**128
        for pp in [p,1/256,p/256,p/64,p/16]:
            print(pp, 1/pp, ceil(log(.01)/log1p(-pp)), ceil(log(.001)/log1p(-pp)), (65536*log1p(-pp))/log(2))
        print('width', (1-p)**256,1+p-(1-p)**256)
PY
```

**CHECKED** expected: log counts 121.962709, 125.940468, 129.919382; unbounded mean trials 65.676, 256, 16,813.015, 4,203.254, 1,050.813. The last width line is `width 0.019684714145696322 0.9955415851390633`. These tail quantiles are *uncapped*; the prices script prints capped work instead.

The second (0.13 s) checked draft length and output files:

```sh
python3 -B - <<'PY'
from pathlib import Path
p=Path('out/REPORT.md')
s=p.read_text()
print('words outside tables:',len(' '.join(x for x in s.splitlines() if not x.startswith('|')).split()))
print('file bytes:', [(f.name,f.stat().st_size) for f in sorted(p.parent.iterdir())])
PY
```

Expected: word count and a file-size list. The first draft then had 1,222 words outside tables; the final workspace is checked below.

## Final serial replay

Command: `/usr/bin/time -p python3 -B replay.py`. Expected: five `matches` lines (baseline, ranks, prices, wire, examples), followed by the report word count, total output in KiB, measured process peak in MiB, and `local links OK`. Each script's stdout must match the block above exactly. The high-water mark is for all five in one process. The memory and report-size checks do not rely on `time -l`.

**CHECKED:** full passing replays took 0.36–0.44 s wall (0.33–0.34 user, 0.01–0.02 system) with 20.9 MiB peak RSS. The output directory is about 48 KiB. An earlier 0.38 s replay matched all five outputs but its link checker mistook a coefficient written in inline code for a link; the check now excludes Markdown code.
