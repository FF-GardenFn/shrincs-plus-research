Working notes from the build of the pilot security proof; kept for their technical detail.

# Security proof for the 2,831-byte pilot

Build helper: `work/build.sh <tag> <Module...>` (short names), logs named `<tag>.log`.

## Compiled modules and proof changes
- SecCircuit: compiles (b2, as dependency of SecFrame). Fixes: `sampleTopRecord_bind` via `bind_map_left`;
  `topTrialsM_congr` explicit `show`+`rw`. Added `openingLabel_none` (simp), `siteHtKey` and the
  site inequalities `topRootSite_ne_l3ParentSite/_l3Top1Site/_l3Top0Site`, `l3ParentSite_ne_l3Top1Site`,
  `l3Top0Site_ne_l3Top1Site` (`decide` on `Site` equality gave kernel deep recursion).
- SecFrame: compiles (b5, BUILD_EXIT=0). Fixes: `frame_topFirst/Last` via `topFirst/Last_eq_siteQuery` and
  `parents_length_htH`; `new_cell_queried` `dsimp only` before `cacheQuery_of_ne`; `first_zero_canonical`
  explicit xor-zero; `circuitOverlay_first/last/root` through query-abstract lemmas
  `circuitOverlay_of_search_frame`, `circuitOverlay_of_root_frame` (any proof mentioning the concrete
  `i.first t` / root query through `unfold circuitOverlay` gave kernel deep recursion).
- SecTransfer: compiles (b9). Keygen floor now from `compBlocks_buildL3HeapM_floor` (the budget abbreviation
  `ordinaryL3` is gone); `keygenIdeal_eq`, `withSigningHeap_eq`, `searchL3SpineM_eq`,
  `searchL3NonzeroM_succ_eq` instead of unfolding the programs.
- SecTopFailure: compiles (b10). `keygen_none_le` ≤ 2^-185 kept; via `none_prob_eq` stated for an abstract
  build; `finishKey` found branch written as a bind; `merkleByte` by explicit `Nat.mod_mod_of_dvd`;
  `mul_le_mul_right'` (absent in this Mathlib) replaced by `mul_le_mul' _ le_rfl`.
- CapReduce: compiles (b10), draft unchanged.
- SecHonest: compiles (b20). Second memory kill (b19) was the three signer theorems: `simp only
  [signIdealPlain, signIdealPlainWithFuel, ...]` at the concrete fuel `M_FTS`; a mismatch makes the unifier
  unroll the 2^26-step loop. New fuel-abstract lemmas `eval_signPlainWithFuel_found/_exhausted`,
  `eval_signMemoWithFuel_found/_exhausted` (proved at a variable fuel); all consumers go through them.
- SecPatch: compiles (b21), draft unchanged.
- SecDisclosed: compiles (b22). `rawEq` casts via `show` + `rw [← first]`; `rejected_row_not_binding`
  by explicit `if_neg/if_pos` with the named site inequalities (no simp over `Site` equality).
- SecOverlay: compiles (b25). `inputs_withRoot`/`initial_withRoot` with the named site inequalities and
  `rw` of explicit `Function.update_of_ne` facts (simp left an occurrence under `.last`).
- SecExtractBgs: compiles (b23), draft unchanged.
- SecExtract: compiles (b33). Kernel deep recursion in `verifyHtLayerM_3_backward` removed by dropping
  the tactic `let`s around the layer-3 climb (see the kernel rule below). Fixes so far: `ClimbBinding` has a `let s` binder (intro it);
  `htVerifyClimbM_l3_top` uses the verifier's own pair `if lf/256 = 0 then (x,y) else (y,x)` (no `% 2`
  simp loop); `clearTopByte` unfolded in `parsedSig_eq_canonical`; `openingLabel_none` in the lower-layer
  auth path; per-layer `hm0..hm3` with `if l = 3` reduced by `have`.
- SecSignSecrets: compiles (b34). Exhausted cases through `eval_signMemoWithFuel_exhausted` /
  `eval_signPlainWithFuel_exhausted` instead of `simp only [signIdeal, ...]`.
- SecOverlayLaw: compiles (b36). Fixes: `dsimp only` before rewriting inside a reduced `match`;
  `rootTable` facts by `funext` (partial application); `extra_withRoot` by `rw`; last step via
  `bind_map_left` with the `follow`/`v` lets unfolded on both sides; no `decide` on `Site`.
- SecDetachedA: compiles (b36), draft unchanged.
- SecDetachedB: compiles (b38). A `∀`-hypothesis (`pub`) cannot rewrite an `if ∀ u ∈ parents s, ...`
  condition in `simp`; use `rw [if_pos pub]`. `dsimp only` before `split_ifs` inside a reduced `match`.
- SecDetachedC: compiles (b43). Memory kill (b39) bisected to `realOnSecrets_le_detached`'s exhausted
  branch; now through `game_keygen_none` (abstract `programs`, so the key generator cannot be evaluated).
  `allowed_binding` with explicit `if_pos/if_neg` on `framedRow`.
- SecR97Eager, SecR97EagerInv: compile (b39), unchanged.
- SecProjO2Site, SecProjHGen: compile (b44), drafts unchanged.
- SecProjHTape: compiles (b45), draft unchanged.
- SecCircuit (later additions): `canonicalQuery_topRoot'` (root query of any trial's spine, `rfl`),
  used by SecProjO2Factor.
- `simp` cannot rewrite the query argument of `QueryCache.cacheQuery` (its value's type depends on it):
  `recordFrom_congr` and `initial_withRoot` use `rw`.
- SecProjO2Factor: compiles (b49). `hhtMid` generalised over the spine argument (lower layers use `none`);
  `selectedCarry_congr` unfolds the locally irreducible `l3CarryWith`; `erase_root_eq` via `List.erase_cons`;
  root case closed by `(if_pos hq).symm` (the two `ite`s carry different decidability instances).
- SecProjHLock: compiles (b49), draft unchanged.
- SecProjO2Couple: compiles (b51). The signer's `FullSecrets.spine` of a literal record is rewritten to
  `recordSpine` (`cases top.outcome`) before the congruence `hsig`.
- SecProjHClose: compiles (b50), draft unchanged.
- SecProjO2Main, SecProjHBound: compile (b52), drafts unchanged.
- **SecFinish: compiles (b52, BUILD_EXIT=0, log sec-20261207T090804, 3,566 jobs).** `ideal_secure_m167 :
  IdealSecure (sizes := M167Sizes) idealProgram` in its accepted statement; `pilot_keygen_failure_le` (2^-185);
  `m167_certificate_of_machine` with `C ≤ 566200` (= `S_BYTES * 200`, `Params.verify_cycle_ceiling`).
- Axiom audit (b54, BUILD_EXIT=0, log sec-20261207T090922): temporary module `SecAxiomCheck` with
  `#guard_msgs` on `#print axioms` of `ideal_secure_m167`, `m167_certificate_of_machine`,
  `pilot_keygen_failure_le`: exactly `[propext, Classical.choice, Quot.sound]`. The temporary module was not retained in the tree. Source check of the security files: no `sorry`, `native_decide`, `axiom`,
  `#eval`, `run_cmd`, `#exit`, new elaborators.

## Proof methods
- `canonicalQuery v s (w : Option L3Spine := none)` kept as drafted; with `none` it unfolds to
  `openingLabel v none`, rewrite with `openingLabel_none`.
- Never `simp` an `ite` over `Site` equality in the new top-search lemmas: explicit
  `unfold; rw [frame_...]; dsimp only; rw [if_pos/if_neg]` (simp gave kernel deep recursion).

- The draft writes `(ordinaryL3Heap h s).freeze w`; the correctness lemmas are stated with `frozenL3Heap h s w`
  (same definition, but `rw` keys do not see through it). SEC files now write `frozenL3Heap` throughout.
- SecHonest memory kill (b11, 22G) bisected with temporary `#exit` (b12-b18): the cause was
  `eval_withSigningHeap_honest` (full `simp [...]` after `unfold withSigningHeap`). Rewritten through
  `withSigningHeap_eq` / `eval_signingFinish_found` and `TopRecord.result_eq_topOutcome` (new, SecCircuit),
  with `generalize r.outcome` and `simp only`. `eval_topSearch_honest` restated through an abstract-heap lemma
  `eval_search_of_inputs` (no evaluation of the ordinary heap possible).
- Never let `rw`/`simp` see `roRun (ordinaryL3BuildM seed) _` with `roRun_bind` in the rewrite set:
  `ordinaryL3BuildM` is `@[reducible]`, so the pattern `roRun (_ >>= _) _` matches it by unfolding
  (max recursion). State such lemmas for an abstract build `B` and instantiate.
- Kernel rule found in `verifyHtLayerM_3_backward` (bisected with truncated copies, b26-b32): the kernel
  must never compare `evalWithAnswerFn h P` with a `P'` that differs from `P` only by tactic `let`
  variables (`generalize`/`rw` with a let-abbreviated program): it evaluates the program (8-level climb) and
  hits deep recursion. Write the abstracted program out in full, exactly as in the hypothesis.

## Statements changed
- None weakened. `ideal_secure_m167` keeps the accepted statement. The certificate takes `C ≤ 566200`
  (pilot `S_BYTES * 200`), as the draft wrote. Draft statements written with `(ordinaryL3Heap h s).freeze w`
  now read `frozenL3Heap h s w` (the name in the correctness lemmas for the same definition). New helper lemmas only (listed above).

## Open
- Nothing failing. Scratch copies `SecHonest.full.lean`, `SecExtract.full.lean`,
  `SecDetachedC.full.lean`, `SecExtract.draft.lean` are bisection backups (the tree holds the final
  versions). This module build alone does not establish a full certificate.
