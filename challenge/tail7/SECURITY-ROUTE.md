# Tail7 security reduction

Every parent reference is to the pinned #375 tree (`submission/ShrincsGolfCandidate/Bgs4/`), file names relative to `Ext2899/` unless a folder is given. Statements are marked CHECKED (checked in source or by execution), ARGUMENT (mathematical reasoning not formalized in this note), or OPEN.

## 1 · What has to be proved

Contract: for every adversary and `Q ≥ 1`, `Pr[won ∧ calls ≤ Q] ≤ Q / 2^127`, every hash call counted. The parent proves it with `0.998597 · 2^-127` per query, so about `2^-136.5` per query is left (CHECKED in the security map, sections 3 and 7). No additive error term of ordinary size is affordable; what follows has none.

## 2 · Fixed-oracle reduction to the parent (ARGUMENT)

For a fixed oracle `h` let `W(h)` be the counter at which the search stops. Let `swapQ c` swap tree words `c` and 0 in every query whose header is the handle's (`KIND_H_HT`, layer 3, node index 7, height field 5), whatever its payload. It is an involution on queries, so `h ∘ swapQ c` is uniform when `h` is.

- If `W(h) = c`: Tail7's key generation, signer and verifier on `h` are the parent's on `h' = h ∘ swapQ c`, up to the dropped byte. The parent's builder makes exactly one query with that header, tree word 0; the parent's verifier never makes one (the leaf index comes from the message hash and is below 416, `Codebook.lean` 2410).
- In the parent's coordinates the event `W(h) = c` reads: the parent's own tree matches (`f7 xR = f7 xL`), and the candidates at tree words `1 … c` all fail. Call it `F_c(h')`.
- The verifier with the copy accepts `(m, s)` exactly when the parent's verifier accepts the completed signature (seven bits filled from the computed child), and completion is injective on signer outputs, so a fresh forgery stays fresh.

So `Pr[win7 ∧ calls ≤ Q] ≤ Σ_c Pr[winParent(adv_c) ∧ calls ≤ Q ∧ F_c]`, where `adv_c` applies `swapQ c` to its queries, drops the last byte of signing answers and completes its forgery. What is needed is the parent's theorem with a weight:

> **WPT.** For every adversary, `Q` and `c`: `Pr[winParent ∧ calls ≤ Q ∧ F_c] ≤ (Q / 2^127) · Pr[F_c] + (terms that sum over c to far less than the slack)`.

Then `Σ_c Pr[F_c] = Pr[the search stops] ≤ 1`: the normalisation is exact, no collision estimate is needed for it.

OPEN in this section: completing the forgery needs the seven bits of the on-path child, which the wrapper adversary does not have without hashing. One proposed route applies WPT directly to the copy verifier (the parent's `localize_forgery`, `Security/Circuit.lean` 5746, applied to the completed signature: same verification queries), while the other charges the wrapper's verification queries against key generation's 392,639 uncharged calls. Section 7 gives the revised argument.

## 3 · The one change to the parent (CHECKED by a build)

`Disclosed2899` (`Security/WaveD/WotsPatch2899.lean` 497) treats top-tree nodes with height field at least 7 as known to the attacker from the start. Change the threshold to 4. Then `kl`, `kr` (height field 4), `s6` and the handle (5), `s7` and the handle's parent (6) are all in the initial reveal `v0`, with the root children and the root as before.

- In the build, 32 modules compiled with no error and the parent's `Solution.lean` still checks. The parent's whole security proof is generic in that threshold.
- Sound: it gives the attacker more. It is a threshold, so sibling pairs and upward closure hold as before.
- Consequence used below: at the two shared frames (sites `htH 3 0 6 3` and `htH 3 0 7 1`) every parent is disclosed from the start, so `UndisclosedParentsMatch` is false there and `queryBadO` is `matchesSite v s y` alone, a deterministic test on the answer.

## 4 · The weight in the parent's lazy game (ARGUMENT, against CHECKED definitions)

Parent structure (CHECKED): `inner_finalBadO_le` (`BlindProjO2Main.lean` 526) holds for every `v0`. Its proof couples the detached game to a lazy game (`lazyFinal_couple`, `BlindProjO2Couple.lean` 723) with state `LazySt` (`cache`, `checks`, `sd`, `sw`, `v`; 41). `lazyQuery` (181): allowed query → planted value; message-hash frame → fixed table `baseH`; cached → cached; else a fresh coin, cached, and one check recorded. Undisclosed secrets are sampled only at the end (`sampleRem`, `BlindProjO2SiteCost.lean` 487). `pot ls` (`Main` 37) sums, over recorded checks, the probability under `sampleRem` that the check is bad; `lazyQuery_pot_le` (277) adds at most `c2899` per new check; a signature leaves `pot` unchanged in expectation (236); a signing step does not touch the cache.

The tail. Define `tail c v0`, a computation on the same lazy oracle that evaluates candidates `1 … c`: query `wireH 3 j 7 5 kl kr`, reduce, query `wireH 3 0 3 6 s6 ·`, reduce, query `wireH 3 0 1 7 s7 ·`, test `f7`. Each query is answered as the overlay would: the canonical query of a disclosed site returns the planted value, a cached point its cached value, otherwise a fresh coin that is cached. No check is recorded. The weight `w` is "all `c` fail" and `match(v0)`. Because of section 3 every position is a function of `v0` and of answers, never of an undisclosed secret. Let `Ω(cache)` be the probability that the tail succeeds from `cache` (for the fixed `v0`, `c`).

Three facts about `Ω`:

1. **Tower.** For an uncached non-message-hash `q`: `E_y[Ω(cache[q ↦ y])] = Ω(cache)`. (Sampling a point of a lazy oracle earlier does not change the law.)
2. **Irrelevance.** If `q` is not one of the three tail shapes for this `v0`, `Ω(cache[q ↦ y]) = Ω(cache)` for all `y`.
3. **Kill.** If `q` has one of the two shared shapes and `matchesSite v s y` holds, then `Ω(cache[q ↦ y]) ≤ Ω(cache)`. Reason: runs of the tail that never touch `q` are the same in both caches; a run that touches `q` receives an answer whose node equals the planted one, so at the handle's parent it continues to the canonical right-child query, gets the planted right child, which matches, and fails; at the right child it matches at once and fails.

Weighted potential: `wpot ls = pot ls · Ω(ls.cache)`. Per step:

- Fresh query `q`, answer `y`: old checks' terms are multiplied by `Ω(cache[q ↦ y])`, whose mean is `Ω(cache)` by fact 1. The new check's term is `newterm(y) · Ω(cache[q ↦ y])`. If `q` is not a tail shape, fact 2 gives `Ω(cache) · newterm(y)` and the parent's `queryBadO_prob_le` gives `≤ c2899 · Ω(cache)`. If `q` has a shared shape, `newterm(y)` is the indicator of `matchesSite` (section 3) and fact 3 gives the same bound. If `q` is a handle-shaped query with tree word `j ≥ 1`, its frame is `none` and `queryBadO` is false (`SiteCost` 512 to 527; `Security/Circuit.lean` 662).
- Signature: `pot` is preserved in expectation and the cache is unchanged.

Summing: `E[1_finalBadO · w] ≤ c2899 · E[otherCount · w]`. This is the parent's `BlindProjOCount` with the weight inside both expectations, for the same adversary, which is the form the rest of the parent's proof consumes.

No estimate of hit probabilities, no collision bound and no change to any numeric constant enters.

## 5 · The rest of the chain with the weight

| Step | Parent | With the weight |
|---|---|---|
| trim | `real_le_trimmed` (`BlindGame2899/Trim.lean` 445), per fixed oracle | multiply by the indicator; key generation's extra calls only shrink the event |
| signer cap | `trimmed_ideal_le_plain` (`CapReduce2899.lean` 1044), per fibre of low-tag answers | the weight is a function of those answers |
| overlay law | `trimmed_eq_realOnSecrets` (`BlindSim2899A.lean` 429) through `fullOverlay_law`, which takes any continuation | extend the game by the honest recomputation of the search |
| detach | `realOnSecrets_le_detached` (`BlindSim2899B4.lean` 155), per `(base, ω)` | multiply by the indicator, then `shared_eager` for the game followed by the tail (its footprint must be inside the domain: check how `allDomain` is used, or work over a larger domain) |
| split | `finalBad = finalBadO ∨ finalBadH` (`BlindSim2899C.lean`) | unchanged |
| non-message part | `inner_finalBadO_le` | section 4 |
| message part | `detached_projH_explicit` (`BlindProjHClose2899.lean` 367), per environment, the environment holds the non-message table | the weight is a function of the environment; multiply |
| per-environment cost, tail | `r97Cost_Pfam_le_beta`, `r97Cost_le_two`, survivor tail `2^-160` (`IdealSecure2899Final.lean` 641, 612, 463) | the first two pointwise; the tail term without the weight (it sums over `c` to `96 · 2^-159`) |
| numbers | `O5_2899_cap` | unchanged |

OPEN: whether the coupling lemmas in `BlindProjO2Couple.lean` (429 to 825) are stated so that a continuation reading the final cache can be appended, or must be restated with the cache kept (`run` in place of `run'`).

## 6 · Proof components

1. `Disclosed4`: the experimental build checks the threshold change in a patched parent file; the reduction requires the same change in the overlay.
2. `Static`: section 2 in Lean (`swapQ`, the three program equalities for a fixed oracle, the decomposition over `c`).
3. `Tail`: the tail computation, `Ω`, facts 1 to 3.
4. `WPot`: the weighted versions of `lazyQuery_pot_le`, `lazySignStep_pot_eq`, `lazyRunHash_pot_le`, `lazyInteract_pot_le`, `lazyFinal_pot_le`, `inner_finalBadO_le`, and the coupling with the tail.
5. `WChain`: section 5's table, top to bottom, ending in the weighted `IdealSecure`-type statement for the parent.
6. `Secure7`: WPT summed over `c`, the verifier completion, `IdealSecure` for `idealProgram7`.

## 7 · Corrections to the reduction

The analysis in [maps/SECURITY-ATTACK-as-received.md](maps/SECURITY-ATTACK-as-received.md) found no break in WPT or the three facts. It assessed this route as smaller and lower in risk than pre-sampling. The resulting argument has six corrections:

1. **Copy verifier.** The wrapper adversary completes the forgery with its own queries (the verification prefix, at most 2,367). WPT is therefore stated for the parent's trimmed game, entered through a trim step that charges key generation's fixed 392,639 calls. The parent's proof stays unchanged on the verifier side.
2. **Domain.** The tail's points are outside `allDomain` (`BlindSim2899A.lean` 237 to 245); add one union term.
3. **Message part.** Not a plain multiplication: `detachedWinSt_eq_env` (`BlindProjHClose2899.lean` 234) must also output the tail's result; after that it is pointwise per environment.
4. **Additive terms.** Section 5's "sums to `96 · 2^-159`" was wrong by a factor of 128 (an unweighted term is summed over 12,288 counters with no `2^-7`). The signer-cap term (`2^-145`) must carry the weight (unweighted it sums to `2^-131.4`, over the slack); the survivor term is weighted by independence or the final numeric lemma is restated.
5. Only `queryBadO_prob_le` and `lazySignStep_pot_eq` are black boxes; the per-step potential lemmas are re-proved, and the check count carries the weight too.
6. The coupling lemmas below `lazyFinal_couple` already keep the cache.

Two compiled modules define the weight and the games: `Tail7/Security/Weight.lean` (`swapQ`, `swapHash`, `winner`, `Fpar`, `fparM`) and `Tail7/Security/WeightGame.lean` (`fparGame`, `gameTrimmedW`). The common inequality is

    Pr[= true | (simulateQ shared (gameTrimmedW idealProgram Q adv c)).run' ∅]
      ≤ (Q / 2^127) * Pr[= true | (simulateQ shared (fparGame c)).run' ∅]

for every adversary, `1 ≤ Q ≤ 2^127` and `c < SEARCH_CAP`.
