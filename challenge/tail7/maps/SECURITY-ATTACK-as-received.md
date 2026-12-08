# ATTACK: testing the reduction in `tail7/SECURITY-ROUTE.md`

Produced by Opus 5.5; kept as produced, not compiled in Lean.

All parent line numbers are in the pinned #375 tree
`submission/ShrincsGolfCandidate/Bgs4/` (written `P/`). Every claim is
**FACT** (file:line) or **JUDGMENT**. The threshold-4 result comes from a separate build.

## Verdict

**The route stands.** The analysis found no counterexample to WPT and no break in the three facts (tower, irrelevance, kill).
It is **smaller and lower-risk than the pre-sampling route**. It keeps the detached game and `LazyInv` unchanged,
the weight is the true indicator, and the normalisation `Σ_c Pr[F_c] ≤ 1` is exact. Pre-sampling needed a modified
detached game, a no-merge coupling and a collision estimate.

Six corrections are needed before Lean, none fatal:

- **C1** (§2, OPEN). The wrapper can complete the forgery with its own queries (option B). WPT then
  has to be stated at the trimmed level, which needs a variant of `real_le_trimmed` that charges key generation's
  fixed calls (item 4).
- **C2** (§5). The tail's points are outside `allDomain` (FACT `P/Ext2899/BlindSim2899A.lean:237-245`). Enlarge it by
  one union term.
- **C3** (§5). The message-hash row is not "multiply". `detachedWinSt_eq_env` must be re-proved with the tail's
  outcome in its output. After that it is multiply per environment.
- **C4** (§5). The signer-cap term must carry the weight: unweighted it sums to `12288·2^-145 = 2^-131.4`, which is
  over the slack. The survivor-tail figure in §5 is off by a factor of 128: `12288·2^-159 = 2^-145.4`, not
  `96·2^-159`. It still fits, but `O5_2899_cap`'s hypothesis `ε ≤ 2·ε_PR + 2^-145` then no longer holds as written.
  Weight that term too (survivors are independent of the weight) or re-instantiate O5.
- **C5** (§4). Only `queryBadO_prob_le` and `lazySignStep_pot_eq` are usable as black boxes.
  `lazyQuery_pot_le`, `lazyRunHash_pot_le`, `lazyInteract_pot_le`, `lazyFinal_pot_le` and `inner_finalBadO_le`
  must be re-proved with the weight. Their structure is the same; the count must also be weighted (item 1.6).
- **C6** (§5 OPEN). Mostly already done: the coupling lemmas below `lazyFinal_couple` already keep the cache. Only
  `lazyFinal_couple` discards it (item 3(b)).

---

## 1 · Section 4, fact 3 ("kill") and the per-step claim

1.1 Shape of the check at the two shared sites. Notation: `htH l tree h idx`.
- `htH 3 0 6 3` (h field 6, leaves 384..511) has parents `htH 3 0 5 6` (s6) and `htH 3 0 5 7` (the handle).
- `htH 3 0 7 1` (= `l3Top1Site`) has parents `htH 3 0 6 2` (s7) and `htH 3 0 6 3`.

With the threshold at 4, all four parents satisfy `Disclosed2899` for every `(sd, sw)` (clause at
FACT `P/Security/WaveD/WotsPatch2899.lean:496-497`; one tree at layer 3, `htTreeBits 3 = 0`, FACT
`P/Params.lean:63-67`).
- FACT: `UndisclosedParentsMatch` requires an undisclosed parent (`P/Ext2899/BlindSim2899B1.lean`, definition
  before `recordBadDet`), so it is false at both sites.
- FACT: `queryBadO` on a frame query is `UndisclosedParentsMatch ∨ matchesSite v s y`
  (`P/Ext2899/BlindProjO2SiteCost.lean:512-516`). So the check is bad iff `matchesSite v s y`.
- FACT: `matchesSite v s x` for `s ≠ topRootSite` is `siteRed s x = siteRed s (v.raw s)`
  (`P/Security/Circuit.lean:4049-4050`), with `siteRed (.htH ..) = merkleNodeOf` (`:1171-1179`) and `raw = av`
  (`zeroSite` false, `:1453-1456`).
- The `v` in `pot` comes from `sampleRem`, which keeps disclosed labels unchanged (FACT `vAgreeOn_of_mem_support_
  sampleRem`, `P/Ext2899/BlindProjO2Factor.lean:101`). `revealStep` only writes labels newly disclosed by a
  signature (`Factor.lean:32-44`), so `v.av s` is `v0`'s value.
- JUDGMENT: so badness is a deterministic test on `y`, the same for every disclosure state. **Confirmed.**

1.2 Canonical inputs are always allowed. FACT: `allowedAns` returns `some (ω.v.av s)` when `frame q = (s, xs)`,
`xs` = planted parent labels and every parent is disclosed (`BlindSim2899B1.lean:395-412`). `lazyAllowed` is
`allowedAns` on `(ls.v, reconstructDet ls 0 ls.v)` (`P/Ext2899/BlindProjO2Couple.lean:177-179`), and `ls.v` agrees
with `v0` on the unconditional labels. JUDGMENT: **confirmed**; a canonical query there is never a check, in any
state. The same holds for the handle's canonical query (`wireH 3 0 7 5 kl kr`): its parents are at h field 4.

1.3 Handle words `j ≥ 1`. FACT: `frameFromFields` for `KIND_H_HT` needs `word1 < 2^htTreeBits 3 = 1`
(`P/Security/Circuit.lean:661-671`), so `frame = none`. `queryBadO` with `frame = none` and tag 0 is `False`
(`SiteCost:517-527`: not `TAG_PRF`, not `TAG_PRF_MSG`, `wotsFrame = none`). `badNowStep` agrees
(`Couple.lean:58-71`). **Confirmed.**

1.4 No other dependence of a recorded check on a tail-shaped cache entry. FACT:
- `reconstructDet` builds `badNow := checks.any (badNowStep · sk v)` and `tag4Ans := checks.filterMap (tag4Step · v)`
  (`Couple.lean:84-93`).
- Each check is evaluated on its own snapshot `(sd, sw, q, y)`. `tag4Step` is non-`none` only for `wotsFrame`
  queries (tag `H_WOTS`), never tail shapes (tag 0) (`Couple.lean:73-81`).
- `honestH` is not read by `finalBadO` (`BlindSim2899C.lean:98-104`). `prSearch` queries only `wireHMsg`
  (`BlindSim2899B1.lean:262-271`).
- `seenCase2` only decides whether a query is new, and the tail runs after the game. The final verification uses
  `lazyRunHash` = `lazyQuery` (`Couple.lean:234-239`), so it is covered by the same per-step analysis.

JUDGMENT: **none found**.

1.5 `finalBadO_reconstructDet_imp` (FACT `Couple.lean:112`) is pointwise in `(ls, sk, v)`: "finalBadO ⇒ some
recorded check is bad". JUDGMENT: it survives the weight, because the tail is independent of `(sk, undisclosed v)`
given `ls`. So `E[1_finalBadO · w | ls] ≤ pot ls · Ω(ls.cache)`. The tail reads only `v0` and the cache.

1.6 The per-step claim. JUDGMENT: **correct, with one addition.** At a fresh query `lazyQuery` changes only
`seenCase2`, `cache` and `checks` (FACT `Couple.lean:197-203`), so the old terms of `pot` do not depend on `y` and
tower applies. For the new check:
- Not a tail shape: irrelevance, then `queryBadO_prob_le`.
- Shared shape: `E_y[1[ms(y)]·Ω(c[q↦y])] ≤ Pr_y[ms]·Ω(c)` by kill. Note `Pr_y[ms] ≤ mA ≤ c2899` already
  (`probEvent_matchesSite_le`, `siteRedBound_le_mA`, `mA_le_c2899`, `SiteCost:324, 291, 217`).
- Handle shape: 0.

The addition: the count must be weighted the same way. Use `Φ = pot·Ω` against `c2899·n·Ω` (`n` = number of
checks). By tower, `E_y[(n+1)·Ω(c[q↦y])] = (n+1)·Ω(c)`. In ENNReal, write it without subtraction:
`E[pot'·Ω'] + c·n·Ω ≤ pot·Ω + c·E[n'·Ω']`.

Kill itself: for each assignment of the tail's other coins, whether the tail reaches `q` is the same in both
caches. If reached with a matching `y`, the candidate's node equals the planted node:
- at `htH 3 0 6 3`, the tail's next query is the canonical `(s7, t6)`, answered planted `xR`, which matches under
  `match(v0)`;
- at `l3Top1Site`, it matches at once.

So the run fails; runs that do not reach `q` are unchanged. Hence `Ω(c[q↦y]) ≤ Ω(c)` pointwise. **Confirmed**,
provided `match(v0)` is inside the weight (it is).

## 2 · Section 4, facts 1 and 2; Ω depends only on (v0, cache)

- FACT: every tail answer is either planted at a site whose parents are unconditionally disclosed (`htH 3 0 6 3`,
  `l3Top1Site`; the canonical inputs are labels of h-field-5 and h-field-6 sites in `v0`) or a base answer (handle
  words, non-canonical frames). `circuitOverlay` plants exactly on canonical inputs, independent of disclosure
  (`Circuit.lean:1633-1644`); handle words fall to `base` (`frame = none`, `prfFrame = none`).
- JUDGMENT: so the tail needs only `v0` and the cache, never the disclosure state or an undisclosed value.
  **Confirmed.**
- Tower: FACT the fresh answer is `$ᵗ BitVec 256`, cached (`Couple.lean:197-203`). `LazyInv.hcache` keeps "cached
  iff seen" for non-message queries (`Couple.lean:99-103`). If the tail would answer `q` planted, caching `y` at `q`
  changes nothing. JUDGMENT: **confirmed**.
- Irrelevance: JUDGMENT, **confirmed**, with the tail shapes read as three families:
  1. `wireH 3 j 7 5 kl kr` for `1 ≤ j ≤ c`;
  2. `wireH 3 0 3 6 s6 p` for **any** `p`;
  3. `wireH 3 0 1 7 s7 q` for any `q`.

  Families 2 and 3 are large sets, because the tail can reach any right input.
- FACT: `lazySignStep` never writes `cache` (`Couple.lean:202-232`; the updates touch `honestH`, `sd`, `sw`,
  `sigPt`, `log`, `v`), and `lazySignStep_pot_eq` is an equality (`Main.lean:236-238`). FACT: the signer's honest
  trace is `queriedOn baseH (prSearch …)`, message-hash queries only. In the pure detached game the signer is pure
  (`signStepDetPure`, `Factor.lean:178-185`). JUDGMENT: no interaction with tail positions.

## 3 · Section 5, row by row

(a) `trimmed_eq_realOnSecrets` (FACT `BlindSim2899A.lean:429`) runs through `fullOverlay_law`, whose continuation is
arbitrary (`OverlayLaw.lean:860-866`). JUDGMENT: **available**, but do not append a querying recomputation to the
counted or trimmed game: its queries would enter the count. Express `F_c` as a function of the overlaid table
inside `k`. Under the overlay it evaluates to the tail of §4 (canonical h6/h7 planted, everything else base). The
same function feeds `realOnSecrets_le_detached` (FACT `B4:155`, per `(base, ω)`), so multiply.

(b) FACT: `allDomain` (`BlindSim2899A.lean:237-245`) is the trimmed-game footprint ∪ interaction and verify
footprints ∪ one representative per Site/Seed/WotsLeaf ∪ `hmsgDomain` ∪ the signer footprint. Tail queries are
not included (handle words `j ≥ 1`, arbitrary right inputs at the two frames).

Lemmas tied to `allDomain` (FACT): `detachedWinSt` (`BlindSim2899C.lean:110`); `detached_finalBadO_le` via
`mem_listSite_allDomain`/`mem_listSeed_allDomain` (`Main.lean:589-592`); `footprint_detachedFinal_subset_allDomain`
(`Factor.lean:328`); `trimmed_eq_realOnSecrets`; `detached_le_family_explicit` (`Close:402-405`);
`detachedWinSt_eq_env` (`Close:234`); `sampleEnv` callers.

JUDGMENT: add one union term (the three tail families, finite via `finsetUniv Node`) to `allDomain`. All subset
lemmas are monotone and `hSite`/`hSeed` hold for supersets. 50–150 lines.

(c) FACT: `Env = (e : Sec, gN : Query → BitVec 256, fib, tp)` (`BlindProjHLock2899.lean:40-44`). `e` holds `v`, hence
`v0`; `gN` is the eager non-message table. `detachedWinSt_eq_env` is a law identity on `DetState` only
(`Close:234-238`).

JUDGMENT: the weight is a function of `(e.v, gN)`, but multiplication requires first extending the identity to
output `(DetState, tail outcome)`. The tail is deterministic under the fixed oracle `Hof E`. After that,
`detached_projH_explicit`'s per-environment step (`ev_le_support`, `Close:374-380`) and `hcnt` take the weight as a
constant per `E`. 300–700 lines.

(d) FACT: `detached_le_family_explicit` consumes `hO` as `rw [← hcnt]; exact hO adv Q h1 h2` after
`detachedWin_le_split` (`Close:402-421`). JUDGMENT: the weighted form plugs into the same place, but all three
pieces must be weighted against the **same** joint law:
- `E[w·1_finalBadO] ≤ c2899·E[w·otherCount]`;
- `E[w·otherCount] = E_Env[w(E)·E[#other | detGameO]]`;
- `E[w·1_finalBadH] ≤ E_Env[w(E)·Pr[detBadH]]`.

The O part's `w` (lazy tail) and the H part's `w(E)` (eager tail on `gN`) are the same random variable only
through the two extended identities (`detachedWinSt_eq_factor` + `lazyFinal_couple` with the tail, and
`detachedWinSt_eq_env` with the tail).

C6: FACT `lazyRunHash_couple` and `lazyInteract_couple` already state the coupling with the cache
(`.run ls.cache` against `res.2.cache`, `Couple.lean:642-650, 668-677`; also `lazyQuery_couple` `:429-438`). Only
`lazyFinal_couple` uses `.run' ∅` (`:723-735`). JUDGMENT: restate that one lemma to keep the cache, 60–200 lines.

Rest of the table:
- trim (`Trim.lean:445`): per fixed oracle via `shared_event_le`. JUDGMENT: weighted version in eager form,
  100–250 lines.
- signer cap: per fibre `glo` of tag < 3 answers (`CapReduce2899.lean:933ff`); tail positions are tag 0, so the
  weight is `glo`-measurable once (b) puts them in `D`. **Must** be weighted (C4).
- per-environment cost: pointwise. JUDGMENT: weight the survivor term by independence: `wotsRaw` and `(v, gN)` are
  sampled independently in `sampleEnv`/`sampleSecNoPm` (`Close:177-183`). Then O5 is unchanged.

## 4 · Section 2: the swap and the copy verifier

4.1 Queries with the handle's header (`KIND_H_HT`, layer 3, idx1 7, idx2 5).
- Key generation: `keygenIdeal` runs `treehashM` over the whole tree (FACT `P/Scheme.lean:592-594, 438-469`), so
  exactly one such query, tree word 0, canonical inputs.
- Signing: `signIdeal`/`signIdealPlain` run `buildL3CacheM` once per call (FACT `Scheme.lean:548-549, 713-731`), so
  one per signature. The route's wording "the builder makes exactly one" is right per build, not per game.
  Layer-3 signing reads the cache (`htLayerSignM`, `sibNodeM`, `Scheme.lean:553-581`); `leafSkipM` is F frames.
  `prSearch` is message-hash only.
- Verifier on any input: positions come from a `GoodDigest`, whose layer-3 leaf is `< 416` (FACT
  `P/Codebook.lean:2405-2412`). The layer-3 climb queries index `leaf >> (h+1)` at height field `h`
  (`authClimbM`, `Scheme.lean:609-616`), at most 6 at field 5. The layer-3 tree word is `pos / 2^37 = 0`.
  Layers 0..2 have a different layer field; BGS and PRF frames have a different kind or tag.

JUDGMENT: **no other query has that header.** The swap must change word 1 only and leave word 0 alone. Word 0
carries `hiMask`, which depends on the payload (FACT `Wire.lean:123-131, 221-226`). Then it is an involution for
every payload and length.

4.2 The copy verifier (OPEN). JUDGMENT: two options.
- **Option A** (prove WPT for the copy verifier). Every verification lemma is stated for `verifyIdeal` inside
  `progWith` (FACT `BlindSim2899Sign.lean:57-60`), across about 15 files (`B4`, `NoForgery`, `B3`, `Couple`,
  `Circuit`, `A`, `Main`, `Sign`, `C`, `B1`, `Factor`, `Lock`, `Core`, `CapReduce`, `B2`), and `localize_forgery`
  (`Circuit.lean:5746`) follows `verifyIdeal`'s structure step by step. A fixed-oracle identity
  `verifyParent' x ≡ verifyIdeal (complete_h x)` with the same queries carries the fixed-oracle uses. The
  OracleComp-level uses (`detachedRunHash`, `cut`) need `verifyIdeal` split into prefix and suffix. 500–1,200 lines.
- **Option B** (wrapper completes with its own queries). Under fixed `h'`, `verifyParent'(m, pk, s++[0])` and
  `verifyIdeal(m, pk, complete_{h'}(s++[0]))` make the same computation, so only an output-equality lemma is needed.
  Freshness transfers because completion only touches bits in the last byte. Cost: the contract-level reduction
  fails, since the parent's count can exceed Tail7's (extra ≈ verification prefix, but saved only `3(c+1)` per
  build). So WPT must be stated for the parent's trimmed game, entered through a `real_le_trimmed` variant that
  charges key generation's fixed `K0 = 392,639` calls (`treehashM`'s query count does not depend on answers):
  `Pr[won ∧ calls ≤ Q] ≤ Pr[trimmed(Q − K0)]`. The wrapper's prefix is at most the verifier's 2,367 blocks, well
  under `K0`. 300–700 lines, and the parent's proof stays verifier-agnostic.

**Recommendation: B.**

## 5 · Anything else that could make WPT false or unprovable

- Large `Q`: JUDGMENT, no issue. For `Q > 2^127` the bound is trivial per `c` and in sum
  (`Σ Pr[F_c] ≤ 1 ≤ Q/2^127`), mirroring `ideal_secure_2899_of_O`'s second branch (`IdealSecure2899Final.lean:690`).
  `BlindProjOCount`'s `Q ≤ 2^127` hypothesis is unchanged (`BlindProjH2899.lean:50`).
- Additive terms: C4. Unweighted signer-cap term = `2^-131.4` > slack `2^-136.48` (FACT computed). It must be
  weighted, which per fibre it can be. The survivor and `e^-255` terms may stay unweighted (`2^-145.4` total) only
  if O5 is re-instantiated.
- `v0` size: with the threshold at 4, `v0` holds every top-tree node with h field ≥ 4 (16 + 8 + 4 + 2 + 1 = 31
  sites), not only the six named. JUDGMENT: sound (the attacker gets more) and, in the reported build, nothing
  depends on three entries. The source check found no code enumerating `initReveal`'s sites (`Factor.lean:92` filters by the
  predicate).
- Normalisation: JUDGMENT, exact. `swapQ c` preserves the uniform table, so
  `Σ_c Pr_{h'}[F_c(h')] = Σ_c Pr_h[W(h) = c] ≤ 1`. No collision estimate is needed, because the tail uses true
  overlay answers (planted at canonical points), unlike pre-sampling.
- Program equality on `W(h) = c`. JUDGMENT: holds at cache level. The parent's build on `h'` queries the handle
  (word 0 → `h` at word `c`) and then the two frames from it; Tail7 overwrites exactly those three entries. The
  stale root entry is never read (`authPath`, `leftChild`, `rightChild`; SPEC). This is the main Lean work in
  "Static" (R2 in the pre-sampling analysis).

## 6 · Revised line estimates (JUDGMENT)

| Package | Content | Lines |
|---|---|---|
| 1 Disclosed4 | threshold edit in the overlay + receipt | 10–40 |
| 2 Static | `swapQ` involution and header lemmas 80–200; cache-level program equalities on `W(h)=c` 300–800; decomposition over `c`, wrapper (swap, truncation, completion = option B), trimmed-level `real_le_trimmed` variant with `K0` 400–900 | 800–1,900 |
| 3 Tail | tail on the lazy oracle, `Ω`, facts 1–3 | 300–700 |
| 4 WPot | weighted `lazyQuery`/`RunHash`/`Interact`/`Final` pot lemmas 450–1,000; `inner_finalBadO_le` weighted 100–250; `lazyFinal_couple` with cache + tail 60–200; `detachedWinSt_eq_factor` with tail 150–400 | 760–1,850 |
| 5 WChain | `allDomain` term 50–150; trim weighted 100–250; CapReduce weighted 150–350; overlay law with weight 100–250; `detachedWinSt_eq_env` + projection weighted 300–700; assembly, survivors by independence 150–350 | 850–2,050 |
| 6 Secure7 | sum over `c`, completion output lemma, `IdealSecure` for `idealProgram7`, contract assembly | 250–700 |

Total about 3,000–7,200 lines, similar in size to the pre-sampling estimate, with less risk. There is no new
probability estimate beyond facts 1–3. Remaining risks:
- **R1'**: the two extended law identities (O and H) agreeing on the same tail outcome;
- **R2**: the cache-level program equalities in package 2.
