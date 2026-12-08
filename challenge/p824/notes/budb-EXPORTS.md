Working notes from the build of the 2,822-byte budget theorems; kept for their technical detail.

# Budget exports for the 2,822-byte entry

Names are relative to `ShrincsGolfCandidate.M167_2832`. Import `Budgets` for the submission theorems; import `PRTail` for the survivor law. `Scheme.PadGood h sk` is the single event shared with the correctness and security proofs.

| Name in Budgets | What callers get |
|---|---|
| `padHit (c m : Nat) : ℝ`, `padFactor (p z : ℝ) (c : Nat) : ℝ` | Conditional hit floor and geometric moment for a paid nonzero trial. The zero trial uses the already built spine. |
| `padFootprint sk l u`, `Q_pad (sk : SecretKey) : Finset Query`, `footprint_padProbe` | The first names the footprint of one physical tree; the second covers all reachable tree footprints. The theorem gives the inclusion for each reachable tree. |
| `padGood_congr_on sk agree` | Pointwise invariance of PadGood under agreement on Q_pad sk. |
| `prob_not_PadGood_le sk D cover` | For **any** finite D with Q_pad sk ⊆ D, the probability of ¬PadGood for extend D ∅ g, with g sampled by tableDraw D, is at most ENNReal.ofReal epsPad. No message or adversary parameter. |
| `epsPad : ℝ`, `epsPad_le_json`, `epsPad_lt_pow` | Exact power union over reachable enabled keys; epsPad < (1/2)^157. |
| `padOutcome_congr`, `padGood_congr`, `frozenNode_congr` | Deterministic agreement at query tags < 2 suffices. `htCanonCurPos` and `layerFails` use the totalized frozen children; the bottom carry is ordinary. |
| `eval_signAttemptM_evidence`, `eval_signAttemptM_inl_spec` | Under PadGood fatal structural failure is impossible; an ordinary rejection supplies a real failing layer. |
| `cap_link D sk glo gm gw msg good`, `signIdeal_loop_none h sk msg good hn` | As in the live cap comparison, with the PadGood premise on the **same table**. `fiber_cap_bound` still bounds the unconditioned counting event on each fixed structural fiber. |
| `completeness_failure_le`, `completeness_failure_le_scaled`, `total_comp_tail_pad`, `completeness_core` | Failure of the all-message experiment is at most ofReal epsPad + ordinaryTail; the ordinary tail is 4·2⁻²⁹⁹ + 2⁻¹⁵⁰ + 2⁻¹⁴⁶. |
| `V_keygenIdeal_millionths sk`, `V_signIdeal_millionths sk msg` | Direct stopped moments at most 61,439.350445 and 65,189.516609 respectively. The corresponding `*_product` statements expose the unrounded bound. |
| `zKeygen`, `V_keygenIdeal_le sk` | Eager or lazy ideal keygen may return none. Its cost moment from the empty cache at zKeygen is at most 2¹⁶. |
| `V_signIdealWithFuel_le fuel hf sk msg`, `V_signIdeal_le sk msg` | Moment at zSign from the empty cache, at most 2¹⁶. The top search precedes the salt and is included even at fuel zero. |

`PRTail.survivor_floor` is deterministic; `PRTail.pr_tail_tableDraw D hht seed` and `PRTail.pr_tail_keyOracle D hht` keep the live 2⁻¹⁶⁰ tail. These are applicable to the unconditioned sample; keep PadGood as an indicator, not as a new distribution.

The submission-level signatures are unchanged:

```lean
submission_compressionBudgets {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (hcomp : CompRefines layout image) :
    (m167Sub layout image).CompressionBudgets
submission_verificationCompressionLimit {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefines layout image) :
    (m167Sub layout image).VerificationCompressionLimit
submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) : (m167Sub layout image).Completeness
```

`idealProgram .keygen sk = keygenIdeal sk` directly. Neither keygen nor sign is a pointwise fixed-count assertion. The verification limit is pointwise.
