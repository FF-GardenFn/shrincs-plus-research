# Compression budgets and completeness in the parent certificate

Produced by Opus 5.5; kept as produced, not compiled in Lean.

C below means `submission/ShrincsGolfCandidate/`.

**1. The contract**
- FACT `ShrincsGolf/Statements.lean:22-24`: Completeness says that for every secret key, Pr[`everyMessageSucceeds sk` = true] ≥ 1 − 2^-128 under one lazy random oracle that starts empty.
- FACT `ShrincsGolf/Programs.lean:107-113`: `everyMessageSucceeds` runs `honest` once per message (all 2^256) on that same oracle.
- FACT `Programs.lean:93-94`: if keygen outputs nothing, `honest` returns success=false. So a keygen failure makes completeness fail for that oracle.
- FACT `Statements.lean:29-35`: CompressionBudgets says, for every key and every program with a budget, E over a uniform message and the lazy oracle of 2^(16·N/B) ≤ 2^16.
- FACT `Programs.lean:85-89`: a failed program stays charged; a program never reached costs 0, so it contributes 2^0 = 1. FACT `ShrincsGolf/Oracle.lean:45`: cache hits are charged too.

**2. Parent keygen budget**
- FACT `C/Bgs4/Budgets.lean:127-140`: the proof bounds each outcome separately. Keygen's charge is exactly `KEYGEN_PAD_BLOCKS` (`Budgets.lean:89-93`, via `compBlocks_keygenIdeal`, `Scheme.lean:1476`), then `moment_of_bound` (`:110`) and `keygen_pad_blocks_le` (`Scheme.lean:1409`) close it.
- FACT: lemmas that assume a constant cost: `Scheme.lean:1407`, `:1409`, `:1476`, `:1514` (`compBlocks_buildL3CacheM`); `Budgets.lean:89`, `:127-140`, `:170-193` (`submission_keygenBudget`, used nowhere else); `BudgetsSignNum.lean:60-68` (`zL3r`, `zL3_le`); `BudgetsSignMain.lean:416`, `:444-445`.
- FACT: lemmas that assume keygen never fails: `BudgetsCompleteness.lean:142` (`evalWithAnswerFn_keygenIdeal_exists`), used at `:158` and `Budgets.lean:102`. `buildL3CacheM` returns a bare tree, not an option (`Scheme.lean:544`, `:716`). `CompactKeygenBgs4/Certificate.lean:36-38` requires every keygen execution to exit with success (machine side).
- FACT `CompactKeygenBgs4/Transfer.lean:120`: the transfer needs keygen's (output, cost) to be identical to the parent's keygen, so it cannot carry a new keygen over unchanged.

**3. Existing search moments**
- FACT `BudgetsInfra.lean:586-613` (`V_searchLoop`) and `BudgetsSign.lean:33-48` (`V_searchLoop_cont`) cover one query per trial (`hblk`, blocks = 1 in the `_cont` form). They need distinct query inputs for distinct counters (`hinj`), every future input uncached, and success decided by the answer to that one fresh query.
- FACT: `HB` (`BudgetsSign.lean:152`), `fresh_step` (`BudgetsSignNum.lean:178`), the `Sr`/`htSf` values (`:133`) and `V_loop_bound` (`BudgetsSignMain.lean:299`) inherit the same pattern. `V_loop_bound` holds for any top-tree value (it is quantified over every `l3Cache`).
- JUDGMENT: none of this applies to a trial of 3 or 4 queries whose label comes from hash answers further down the chain.
- JUDGMENT, cleanest statement: define a weighted functional VW z w oa c = E[z^blocks · w(result)] and a generic trial-loop lemma. Its premise is a per-trial step E[z^blocks · Φ(next state)] ≤ Φ(state) plus an invariant on the cache. The conclusion is VW ≤ Φ(start state). With z = 1 and w = 1 on failure, the same lemma gives the cap-exhaustion probability. Potential: Φ(S) = z^4 · ∏_{s=|S|}^{159} z^4·q_s/(1 − z^4(1 − q_s)) · p·z^3/(1 − (1 − p)z^3), with q_s = (2^15 − s)/2^15 − ε and p = 160/2^15 − ε.
- JUDGMENT, where it plugs in. Keygen: V(fixed part) · Φ ≤ 2^16, replacing the bound-each-outcome argument at `Budgets.lean:127-140`. Sign: replace `V_of_compBlocks_le` at `BudgetsSignMain.lean:444-445` and the numeric checks `final_num`/`zL3_le`.
- Numeric slack (python, using the parent's figures):
  - FACT: `zL3r·Ujt 0` = 56,231.9 against 65,536, a factor of 1.1655 (0.221 bits, about 51,700 sign blocks).
  - JUDGMENT: the search costs 0.0054 bits at sign's rate (about 1,261 blocks), so sign has plenty of room.
  - FACT: keygen slack in the parent is 2,624 blocks (0.1062 bits). JUDGMENT: the search costs 0.0512 bits (about 1,265 blocks). The new fixed part must therefore stay at or below about 393,998 blocks.

**4. Completeness**
- FACT `BudgetsCompleteness.lean:1982`: the oracle is fixed as an eager table, split into low-tag answers (`glo`, tags < 3) and the rest. `fiber_bound` (`:1762`) gives at most a FAILURE fraction for each fixed `glo`, and the result is the average over `glo`. FACT `:438-445`: the top tree depends only on tag < 2 answers.
- FACT `:1729`: `total_tail` is 4·2^-364 + 2^-150 + 2^-129 ≤ 2^-128. JUDGMENT: the room left is 2^-129.0000007.
- JUDGMENT: a union bound fits. Keygen failure K is a set of `glo` values. Bound the K fibers by 1 and the rest by the existing tail, then add Pr[K] to `total_tail`. Pr[K] ≈ 2^-231.4 (right cap) + 2^-857 (left cap, Chernoff), far inside the room. The bound must be stated per key, as a lazy-oracle probability over the oracle, then carried to the eager split (`hashEager`, `BudgetsInfra.lean:672`).

**5. Keygen and sign on the same oracle**
- FACT `Budgets.lean:156-161`: the sign charge is reduced to `V zSign (signIdeal) ∅` because the two agree for every fixed oracle (`expectedValue_withRandomOracle_congr`, which rests on `hashEager`). The sign charge is a function of the oracle alone, so the shared cache drops out.
- JUDGMENT: nothing requires sign's top-tree cost to be constant beyond the two lines at `:444-445` and the numeric checks. Since keygen can now fail, `:156` needs an inequality version (on failure the sign charge is 0, which is no larger).

**6. Proof obligations and estimated line counts**
- a. Generic weighted trial-loop lemma: 120–250 lines.
- b. **Real obstacle**, per-trial chain lemma. Only the PRF query is guaranteed fresh. The node-hash inputs carry reduced values, so two counters can produce the same value. Bound: Pr[success] ≥ |T|/2^15 − k·M·2^-127.04, where M is the number of cached entries in the frame. This needs a preimage count for `merkleNodeOf` (`Params.lean:616`) and an invariant on the cache. ε ≈ 2^-106. FACT: the existing proofs never face this, because every search puts its counter into the deciding query (`covL_inj`, `wireHMsg_rAt_ne`) and anything else gets a worst-case bound. 250–500 lines.
- c. Potentials, keygen numerics (a keygen version of `zSign`) and cap tails: 150–300.
- d. Keygen: cost of the fixed part, query-tag lemmas, V bound, the branch in `Budgets.lean`: 150–300.
- e. Sign: `V_signIdeal_le` and `final_num`, plus the inequality version of `:156`: 100–200.
- f. Completeness: thread a keygen-success hypothesis through `:142`–`:1762`, split `completeness_core`, bound Pr[K], update `total_tail`: 200–400.
- g. `Scheme.honest_correct` (`:4333`) and the top-tree authentication-path lemmas (`:3072-3330`) for the new tree, which completeness depends on: 300–800.

Total: about 1,270 to 2,750 lines.
