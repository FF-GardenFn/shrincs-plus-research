Run from the directory containing `material/` and `out/`, one command at a time. Python 3, standard library only. No network, compiler, worker processes or temporary trees on disk. No program from the specification or earlier lanes was imported or executed. The only machine read of the specification by a program is a regular-expression lookup of four published integer constants in [ledger.py](ledger.py).

All numerical results and parameters below are **CHECKED** by the indicated scripts unless labelled **DERIVED** or **ESTIMATED**. Times and peak memory are observations from one run and will vary. A checked model output is conditional on its stated assumptions.

| Reproduction command | Expected output (exact stdout apart from timing is linked) | Observed wall / CPU; peak RSS |
|---|---|---|
| `python3 -B bench.py ledger > ledger.log` | [Ledger](ledger.log): 5,777 bytes, 467–2,792 verify, 1,707,228.877095 mean sign; three depths × three group sizes | 0.027 / 0.021 s; 19.58 MiB |
| `python3 -B bench.py experiment > experiment.log` | [Experiment](experiment.log): three full-size groups and 256 prefix searches; regenerates [vectors](vectors/manifest.json) | 8.097 / 8.046 s; 23.52 MiB |
| `python3 -B bench.py audit > audit.log` | [Disk-only audit](audit.log): reads both representations, compares every byte, verifies all nine originals after expansion | 0.044 / 0.027 s; 19.30 MiB |
| `python3 -B bench.py security > security.log` | [Security](security.log): independent, fair, adaptive and retry calculations, including bounds at deeper prefixes | 0.250 / 0.244 s; 15.55 MiB |

Each command exits zero with assertions enabled; redirection intentionally leaves the terminal quiet. `bench.py` imports one local entry point in the same process. It uses process CPU time and the OS peak resident set size (RSS). Do not use Python’s `-O`: the evidence includes assertions.

**Signing and verification.** [stateless.py](stateless.py) implements the address format, keyed and public hashes, checksummed chains, forest openings, tree layers, stateless signer and public verifier. The signer builds trees bottom up in memory; it records the siblings beside the selected leaf. The verifier starts from the transmitted preimages and chain values and reads siblings in wire order. It never consults the signer, a tree cache, the prefilter or a saved root other than the public key. The fixture key uses seed bytes 0 through 47 and a real companion root (unbalanced, depth zero). This tests the stateless branch only. [group.py](group.py) implements the private search, packing and expansion. Its pure functions illustrate selection after admission; they do not implement a durable device budget.

**DERIVED layout and count.** The marker occupies `[0,1)`, randomizer `[1,17)`, forest `[17,2257)`. Layer starts in ascending order: 2,257, 2,961, 3,665, 4,369, 5,073. At any such start `s`, `[s,s+560)` holds the one-time signature, `[s+560,s+704)` the siblings. Wire size is `1+16+10×14×16+5×44×16=5,777`. Digest bytes 0:17 supply the first 130 bits for the forest. Read bytes 17:22 as a big-endian number modulo 2^36; read bytes 22:24 modulo 512. The prefilter checks the high bits of the former field. The digest, tree number and leaf number are never additional wire fields.

For a message chain checksum c, the total remaining steps are `c+45−sum(base16_digits(c))`. Enumerating c from 0 to 480 gives 45–510 per layer. Fixed work is `4+10×14+3+5×(10+9)=242`: message digest, forest leaves and joins, forest root hash, then chain-tip hashes and tree joins. Thus `242+5×[45,510]=[467,2792]`. The verifier measures from actual hash argument lengths, counting SHA-256 padding after the cached public seed block. The signing mean in the ledger uses the exact checksum distribution, complete forest and tree builds, less the unused top-root reconstruction. No cross-signature tree caches. Calibration follows the [draft](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#performance) and [review](../background/REVIEW.md).

**DERIVED search cost.** Write B(n)=ceil((n+9)/64), for n bytes following any complete cached blocks. The signed payload is the zero byte, context length, context, companion root and caller message: 50 bytes here. With cached HMAC pads, the draft’s keyed randomizer costs `B(16+50)+B(32)=3`. The public digest hashes 98 bytes then 68 bytes, `B(98)+B(68)=4`. The first route is free relative to stock signing. Each rejected trial costs seven extra blocks. Accepted candidates retain both the randomizer and digest. A different private randomizer generator would need its own cost and security accounting. A black box that returns only complete randomized signatures costs about 512 full signings per nine-bit follower; a deterministic black box repeats its answer.

The example device derives a separate group key once. A keyed hash of the full public key, 16-byte private device nonce, tag, count, context length and context, and all (input index, 32-byte message) pairs produces a 16-byte starting value. XOR distinct fixed-width (slot, trial counter) encodings into it as inputs to the draft’s keyed randomizer function. No hash per counter increment. No host-specified prefix, randomizer or seed. In production the device must choose the nonce; here all fixture nonces are reproducible. A 96-bit exhausted counter fails closed, with no refund. The geometric prices use an unbounded counter; the failure probability at even the deepest listed filter is at most exp(−2^69) under fresh draws.

For g members, the keyed group hash costs `B(68+36g)+B(32)` once after key setup; it is included in every group price. For b matching bits, whole-group extra work is `7(g−1)(2^b−1)+setup`. The gross saving is `(g−1)×704×(b/9)`, net of `3+4g` bytes. Packet = `(0xd0+layers):u8 || g:u16be || indices:u32be[g] || individual heads || one shared tail`. All heads retain the original indicator. Input digests, contexts and keys come from transaction validation, not the packet. The decoder rejects an unknown tag, bad count or length, unsorted/duplicate/out-of-range assignments, mixed key or mode, and mismatched prefixes. The demo recomputes the four-block route digest in the expander; a node can retain it for the subsequent per-input verification. The codec does not choose between competing groups in a transaction; a consensus version would have to define that and prevent multiple assignments across packets.

**Experimental evidence.** The packet, each signature and the raw common suffix are separate binary files. [manifest.json](vectors/manifest.json) supplies their public test key, messages, randomizers, route numbers, SHA-256 values, trial counts and verification costs. For example the nine-bit pair uses these messages:

| Input index | Caller’s 32-byte message (hex, empty context) | Randomizer |
|---:|---|---|
| 1 | `b44384acf7acef091301a3157bf6a26627ee0118c84e79ed7616a737729930a1` | `d76806f0e860b4e1b05e79adc310e325` |
| 4 | `23535cbcc82fddc48d04987770b04e6563b7e62100e2129937ac0f21bac5be6a` | `cbc96449de1144b5a8af398456c1093e` |

The pair nonce was chosen to illustrate an *exactly* nine-bit common route, so its search length is an example, not a statistic. All [256 count measurements](vectors/trials.csv) use successive predeclared run labels, distinct message pairs and device nonces, with no exclusions. Total follower trials 131,479; sample standard deviation 535.741. The empirical p99 is order statistic ceil(0.99×256), not a fit to the theoretical tail. There is no claim of a 27-bit timing experiment. Verification rejects changed messages, context, companion public root, forest values and shared suffix; the packet tests also reject a changed map and trailing bytes. This is a self-produced vector set; agreement with an independent implementation is still open.

**Security calculation.** [security.py](security.py) implements the SPHINCS+ interleaved target-subset resilience expression named by the [specification](https://github.com/SHRINCS/shrincs-bip/blob/f6ec72bce4835a4b881a759c464c34c1aeb6d7a8/SHRINCS.md#fors) and calibrated by [lane B](../background/stateless-costs/model.py). It counts coverage of a fresh random forest query; its negative base-two logarithm is an exponent for this one term, not a measured forgery cost or quantum bound. Assume each new private keyed hash trial gives a uniform route, rejection depends only on the desired prefix, and the remaining address bits and all ten forest marks are independent. Comparing a security exponent to 128 is a screen; the 16-byte hash target still caps the overall claim.

Let q=2^40, P=2^b prefix buckets, S=2^(45−b) suffix addresses per bucket, a=1−1/8192. Conditional on R visits to the target address, all ten target forest marks are covered with probability `f(R)=(1−a^R)^10`. Let G(z)=E[z^R]. Inclusion-exclusion gives coverage `sum_j (−1)^j choose(10,j) G(a^j)`, j=0…10. Independent routes use `G(z)=(1+(z−1)/2^45)^q`. In one fair group of size g the group misses the target prefix, or each of its g members has a 1/S chance of hitting the target suffix. Hence:

~~~
L_g(z) = 1 + ((1+(z−1)/S)^g − 1)/P
G(z)   = L_g(z)^floor(q/g) × L_(q mod g)(z).
~~~

The last partial group is included, without rounding the key budget up. The fair grid agrees at 100 and 145 decimal digits; a separate positive-term sum over binomial visit counts checks the independent row (mass beyond 90 visits negligible, subsequent mass ratio < 1/2). Both nine-bit review calibrations agree to eight decimal places. This calculation does not replace the system-wide proof.

**Adaptive append, paid starter.** A group starts with a fresh uniform prefix. Its first slot is irrevocably charged; the host may spend up to g−1 more on that prefix. No private candidate suffix or randomizer can be previewed for free. The fresh-target columns average over a target drawn independently *after* the signing history. In the prefix-only column, the host may remember all prefixes, but its sizing decisions cannot depend on suffixes or revealed forest marks.

The following bounds explain the intervals; none assumes the single busiest prefix is necessarily the worst policy.

1. **Upper bound on fresh-target coverage, prefix-only decisions.** If n groups started, let n_i be starts in bucket i and y_i paid members there. Then n_i≤y_i≤g n_i and the y_i sum to q. Spending fewer slots can be padded. With ε=√g/2000, a multiplicative binomial tail bound, summed over P buckets and all n from ceil(q/g) to q, gives failure probability at most `2Pq exp(−q ε²/[gP(2+ε)])`, below 2^-330 for the nine-bit caps tested. On the good event all y_i lie in [L,rL], where `L=(1−ε)n/P` and `r=g(1+ε)/(1−ε)`. Conditional on the loads, visits in bucket i are binomial with mean λ=y_i/S. Use `f(R)≤(R/8192)^10`. The binomial factorial moments are at most λ^j; expanding the tenth ordinary moment gives the convex upper polynomial `M(λ)=sum_j partitions(10,j) λ^j`, where the coefficient counts partitions into j nonempty sets. Divide by 8192^10.
2. **Maximization.** For fixed L, convexity moves all loads but at most one to the endpoints while preserving their sum. With the number of high endpoints fixed, the remaining load is affine in L. The resulting objective is again convex in L, so an endpoint of that interval suffices: the last load is also low or high. Enumerate k=0…512 high buckets, low mean `q/[S(P+k(r−1))]`, high mean r times that. Add the failure probability in absolute units before taking bits. This gives the lower endpoints of the prefix-only bit intervals.
3. **Achievable coverage, upper endpoint in bits.** For a designated set of k prefixes use size g there and size one elsewhere. For a fixed number n of starts the count H in that set is binomial with mean μ=nk/P. Choose the greatest n such that `n+(g−1)(μ+√(500μ)+250)≤q`. A binomial exponential tail bounds overspend by exp(−250); actually stop at q. The planned coverage is the k/P weighted mixture of the two fixed-size laws over n starts. Subtract exp(−250) to account for truncation. Unused slots can only increase coverage. At g=20, using 9 favored buckets gives at most 123.88 bits; using just one gives at most 125.48. Both already fail the screen. This is a calculation of exposures, not the production signing rule.
4. **Full past signatures visible, fresh target.** Conditioning on adaptively chosen loads is no longer valid. Pre-sample a stream of private suffix draws for each prefix. After n draws in one stream, let `Y(n)=sum_s R_s(n)^10 / S`, where R_s counts visits at suffix s. Even for the actual revealed forest marks, conditional target coverage in that prefix is at most Y(n)/8192^10: each tree has no more than R_s exposed choices. At fixed n, `E Y(n)≤M_10(n/S)`; `Var Y(n)≤M_20(n/S)/S`, using the analogous twentieth-moment polynomial. Distinct address counts have nonpositive covariance for increasing powers: conditional on one count, the other has a binomial law with *fewer* draws as the first count grows.

   For a bound uniform over all stopping loads, use an integer grid starting at 1, stepping from u to floor((1+η)u)+1, up to the good-event maximum ceil(min(q,g(1+ε)q/P)). Rounding any y>0 up to the next grid point increases it by a factor at most 1+η. The empirical occupancy moment Y is nondecreasing. For one prefix the expected maximum positive deviation of Y from its fixed-load mean across this grid is at most `sqrt(sum_grid Var Y(u))`: the maximum is bounded by the square root of the sum of squared deviations. This additive bound also holds after averaging across prefixes, regardless of how the host stopped the streams. Apply item 2 with every mean increased by 1+η, add that deviation bound, divide by 8192^10, and add the good-event failure probability. The script uses η=0.005 at cap 2, 0.01 at 5 and 6, 0.015 at 7, and 0.02 at the larger caps. At caps 2 and 5 even this full-feedback fresh-target term clears the screen. Item 3 still gives the opposite interval endpoints.
5. **Known target prefix.** For a fixed target bucket, inspect the first `n=floor(qP/(P+g−1))` prospective starts. With probability at least 1−exp(−250), at most `h=ceil(n/P+√(500n/P)+250)` hit it. With ≤n starts the target receives at most gh members. With more, at least n−h slots were spent elsewhere. Its real exposures are a subset of the first `min(q,max(gh,q−n+h))` observations in a pre-sampled stream for that bucket, even with feedback. Use their binomial coverage plus exp(−250). Conversely a target query made *before* signing lets the host choose sizes for that particular prefix. Item 3 with k=1 gives achievable coverage using just its high-load term; there is no 1/P discount. For orientation, **DERIVED** expected target load per suffix is approximately `qg/[S(P+g−1)]`: each start costs on average `1+(g−1)/P` slots. The table uses finite-budget bounds, not this approximation. Choosing a target by public hash search *after* signing must pay for the prefix hit. [security.log](security.log) also gives conservative deeper-prefix fresh-target intervals using this per-bucket count bound and feasible size schedules.

**Retries.** If only accepted members count and a host can see an unlimited number of free prefixes, q members can occupy any one prefix, regardless of group cap. For a fresh target in that bucket use `R~Bin(q,1/S)`. An independent target falls there with probability 1/P. Thus the unconditional exponent is b plus the conditional exponent. For nine bits these are 95.92143480 and 86.92143480. This is not the same as assuming the key always had a 36-bit address space without charging for a target prefix hit.

For prefix-only decisions this concentration is worst at b=9 and b=18. Here is the additional check in the script. For `h(n)=E[f(Bin(n,1/S))]`, its second difference is `S^-2 E[Δ²f(R)]`. The continuous f has positive curvature while `10 a^x>1`; the script lower-bounds that curvature from x=1 to 17,002 and checks Δ²f(0) separately. Even at the higher mean of 8,192 the exponentially bounded tail beyond 17,000 cannot offset those positive terms (|Δ²f|≤2). Thus h is convex up to q and h(0)=0; putting all members in one bucket maximizes summed coverage. The 18-bit result is 24.61460121 unconditional bits. At 27 bits a bucket can saturate. The universal line `f(r)≤r max_i f(i)/i` and a feasible equal division among 142 prefixes give **20.2475–20.2477** bits there. These deeper designs are already expensive to sign.

If every visible preview costs a single starter slot, use the append bounds, not the fair row. If full fixed capacity is charged *before* any preview, imagine privately filling every abandoned or undersized group with independent dummy members; real exposures are a subset of these fair fixed-size groups. This argument also tolerates a host deciding whether to start its next group based on all past signatures. Choose a capacity schedule before the marks (simplest: capacity 20 for every attempt on the key, a partial last reservation or stop). Ordinary uses of the key also draw from the same budget. Never refund after cancellation, replay a reservation with different messages, or lose reservations on restore. A key used on multiple devices needs one aggregate budget. Charging only completions, or only chain confirmations after openings were released, does not enforce q. Private failed prefilter hashes create no FORS openings, but their oracle queries, timing and side effects still need a security argument.

**Development command record.** The four commands at the top reproduce the deliverables. For completeness, the following are the source inspections, preliminary runs and checks used during development. The source-read commands below each took **ESTIMATED <0.5 s**. Edits used workspace patches; the scripting tool also read its clock and collected the exit statuses of running commands. Neither action invokes research code.

<details><summary>Source and output inspection commands, with expected output</summary>

In order, the first three commands list the supplied files, show the review and lane B calculation, and index the draft’s headings, addresses and hash functions:

~~~sh
rg --files --hidden -g '!.git' -g '!.DS_Store'
cat material/review/REVIEW.md material/reports/b/REPORT.md material/reports/b/model.py
rg -n '^(#|```)|\b(compression|ADRS|Hmsg|H_msg|prefix|stripp|SHA-256|security bound|KAT)\b' material/spec/SHRINCS.md
~~~

These commands display the performance tables, encodings, binding rules, tree/forest text and previous work. The third prints lane C successfully, then exits 1 because its final filename does not exist. The next command uses the correct proposal filename.

~~~sh
sed -n '16,178p;180,241p;362,498p;562,607p;628,693p;1010,1075p;1110,1145p;1189,1293p;1335,1475p' material/spec/SHRINCS.md
sed -n '393,465p;1829,1882p;2018,2055p;2413,2518p;2551,2570p;2654,2821p;2829,2866p;2908,2956p;3064,3123p;3158,3217p' material/spec/SHRINCS.md
cat material/reports/c/REPORT.md material/reports/c/layout.py material/reports/c/costs.py material/proposal.md
rg -n -i 'backup|stateless|same key|security|budget|hardware|witness|grind|abandon|signer|batch' material/spec/PROPOSAL-first-post.md material/spec/THREAD-NOTES.md material/reports/a/REPORT.md material/reports/a/RUNS.md material/reports/b/RUNS.md material/reports/c/RUNS.md material/challenge/RULES.md material/ours/README.md
rg -n -i '130\.237|fair batch|fixed.*group|abandon.*(prefix|group)|group.*abandon|adaptive.*(group|prefix)|factorial moments' material
cat material/spec/THREAD-NOTES.md material/reports/a/REPORT.md
sed -n '383,393p;1665,1706p;2141,2219p;2242,2291p;2440,2490p;2570,2593p;2614,2651p' material/spec/SHRINCS.md
mkdir -p out
sed -n '70,96p' material/reports/c/RUNS.md
~~~

The second search includes the independently checked review calibration. The last two reads cover the depth-zero companion root and how lane C obtained its examples; its approach of running draft definitions was not used here. Directory creation prints nothing.

~~~sh
cat out/experiment.log out/vectors/manifest.json
cat out/security.log out/experiment.log out/ledger.log
tail -n 1 out/ledger.log out/experiment.log out/audit.log out/security.log
cat out/security.log
~~~

Expected: fixture results plus public vector metadata; the three calculation logs; resource lines like those in the reproduction table; and the final tightened feedback intervals. The first inspection preceded the final illustrative pair nonce. Output is intentionally summarized for long read-only commands.

</details>

<details><summary>Preliminary computations and fixture selection</summary>

An exploratory rare-visit approximation scanned sizes and fractions of favored prefixes (**ESTIMATED**, 0.4 s wall). This was a diagnostic, not the finite-q bounds in the report. Expected selected lines: cap 2 best of this grid about 129.917 bits at 149 buckets; cap 20 about 123.877 at nine; all in one prefix about 95.921 unconditional.

~~~sh
python3 -B - <<'PY'
import math
def prob(lam):
    pm=math.exp(-lam); s=0
    for r in range(1,200):
        pm*=lam/r
        s+=pm*(-math.expm1(r*math.log1p(-2**-13)))**10
    return s
for g in (1,2,3,4,5,20,100,1000):
    def b(x):return -math.log2(x)
    if g>1:
        x,t=min((b((t*prob(16*g/(512+t*(g-1)))+(512-t)*prob(16/(512+t*(g-1))))/512),t) for t in range(1,513))
        s=b((prob(16*g/(511+g))+511*prob(16/(511+g)))/512)
    else:x,t,s=b(prob(1/32)),512,b(prob(1/32))
    print(g,b(prob(g/32)),s,x,t)
print('unlimited',b(prob(16)/512),'cond',b(prob(16)))
PY
~~~

| Other command or repeat | Expected output at that revision | Observed time |
|---|---|---|
| `/usr/bin/time -l python3 -B experiment.py` | Original pair prefix 481, all positive/negative checks and histogram completed. The OS denied the timing wrapper’s final `sysctl kern.clockrate` read, so the **wrapper** exited 1. Replaced by in-process timing. | 8.44 s wall; 8.12 user + 0.06 system |
| `python3 -B bench.py ledger` | Same byte/work figures as final ledger, stdout to terminal | 0.045 s wall / 0.026 CPU |
| `python3 -B bench.py experiment > experiment.log` | Original pair, 256 counts, all assertions passed | 7.857 / 7.826 s |
| `python3 -B bench.py security` | Initial fair, append and one-prefix rows; the final version also reports the preselected target and free-preview optima | 0.144 / 0.139 s |
| `python3 -B bench.py experiment > experiment.log` | Final illustrative pair, prefix 187, both slices identical; same histogram | 7.824 / 7.792 s |
| `python3 -B bench.py security > security.log` | Full security table before comment/variable-name cleanup; numerical output unchanged | 0.160 / 0.158 s |
| `python3 -B bench.py audit > audit.log` | All files pass before final keyed-pad caching change | ESTIMATED <0.1 s |
| `python3 -B bench.py security > security.log` | Earlier full-feedback intervals from the count bound alone, e.g. 127.71–129.92 for cap 2 | 0.163 / 0.158 s |

The final reruns at the top include a device cap and cached group HMAC pads. These preserve every final vector. The following two literal diagnostic commands picked a boundary example for inspection, outside the 256-run series:

~~~sh
python3 -B - <<'PY'
from sys import path
path.insert(0, "out")
from experiment import SEEDS, label
from stateless import Signer, indices
from group import group_key, select
s = Signer(SEEDS)
items = [(1+3*j, label(f'd1-g2 input {j}')) for j in range(2)]
for name in ('d1-g2 pair nonce','d1-g2 example nonce'):
    cs, trials = select(s, group_key(SEEDS[16:32]), items, label(name)[:16])
    paths = [indices(c[1])[1:] for c in cs]
    print(name, paths, 36-(paths[0][0]^paths[1][0]).bit_length(), trials)
PY
~~~

Expected shared lengths 13 and 10 bits, follower counts 55 and 344; 0.184 s wall.

~~~sh
python3 -B - <<'PY'
from sys import path
path.insert(0, "out")
from experiment import SEEDS, label
from stateless import Signer, indices
from group import group_key, select
s = Signer(SEEDS)
items = [(1+3*j, label(f'd1-g2 input {j}')) for j in range(2)]
for k in range(1, 9):
    cs, trials = select(s, group_key(SEEDS[16:32]), items, label(f'd1-g2 nonce v{k}')[:16])
    paths = [indices(c[1])[1:] for c in cs]
    common = 36-(paths[0][0]^paths[1][0]).bit_length()
    print(k, common, trials)
    if common == 9:
        break
PY
~~~

Expected `1 10 [1, 185]`, then `2 9 [1, 131]`; 0.149 s wall. Only the illustrative pair uses version 2.

This exploratory floating-point calculation picked useful spacings for the full-feedback uniform variance bound (**ESTIMATED** 0.57 s wall). Expected lower bits about 129.850, 128.305 and 123.512 at caps 2, 5 and 20. The actual ledger includes the bad-event probability, builds the integer grid exactly and rounds the final interval outward.

~~~sh
python3 -B - <<'PY'
from math import ceil,floor,log2,sqrt
rows=[[1]]
for t in range(20):
    prev=rows[-1]
    rows.append([0]+[prev[j-1]+(prev[j]*j if j<len(prev) else 0) for j in range(1,len(prev)+1)])
def moment(m,t):
    return sum(n*m**j for j,n in enumerate(rows[t]))
q=2**40;p=512;s=2**36
for g in (2,5,6,7,20,100,1000):
    eps=sqrt(g)/2000; rat=g*(1+eps)/(1-eps)
    ymax=ceil(min(q,g*(1+eps)*q/p))
    def bound(eta):
        y=1; var=0
        while y<ymax:
            var+=moment(y/s,20)/s
            y=floor((1+eta)*y)+1
        var+=moment(ymax/s,20)/s
        ub=max((k*moment(rat*m,10)+(p-k)*moment(m,10))/p for k in range(p+1) for m in [(1+eta)*q/(s*(p+k*(rat-1)))])
        return 130-log2(ub+sqrt(var)),eta,ub,sqrt(var)
    print(g,max(bound(e) for e in (.001,.002,.005,.01,.015,.02,.03,.04,.05)))
PY
~~~

</details>

Final document and disk check (run before and after completing this command record, **ESTIMATED <0.3 s** each). Expected: fewer than 1,200 prose words outside tables, all local links resolve, the two randomizers in the table above, and under 0.25 MiB across the deliverables. The byte total changes when this log is edited.

~~~sh
python3 -B - <<'PY'
import json, re
from pathlib import Path
p = Path('out')
report = (p/'REPORT.md').read_text()
print('report words outside tables:',sum(len(x.split()) for x in report.splitlines() if not x.startswith('|')))
for doc in (p/'REPORT.md',p/'RUNS.md'):
    for target in re.findall(r'\]\(([^) ]+)\)',doc.read_text()):
        assert (doc.parent / target.split('#')[0]).exists(), target
members = json.loads((p/'vectors/manifest.json').read_text())['groups'][0]['members']
print('pair randomizers:',*(m['R'] for m in members))
print('files / bytes:',sum(x.is_file() for x in p.rglob('*')),sum(x.stat().st_size for x in p.rglob('*') if x.is_file()))
PY
~~~
