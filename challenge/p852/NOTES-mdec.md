Working notes from the build of the 2,852-byte machine decoder proof; kept for their technical detail.

# Decoder proofs for 2,852 bytes: `F5d/DenseEvalProof.lean`, `Machine/WotsEvalProof.lean`

Earlier notes: `../f5/NOTES-mdec.md` (statements, layout, lessons).

## State

- The port uses `merge/`, identical to the earlier files because the base did not change `WotsEvalProof.lean`.
  Both files compiled cleanly (build results below).
- Changes against the earlier version (numbers only; the routine is the same 130 words):
  - `WotsEvalProof.lean`: `denseEvalCycles_values` 4088, 4088, 4760, 6032; `denseEvalSteps_values` 4070, 4070,
    4742, 6014; `denseEvalCycles_le l : ≤ 6032`; `denseEvalSteps_le l : ≤ 6014`; `denseSearchDepth` unchanged
    (9, 9, 9, 10; `m` = 417, 417, 471, 527); header text.
  - `DenseEvalProof.lean`: the digit pointer's bound `p + 8 n ≤ 0x10000` (was the old table start `0xfc6930`);
    `denseSplitBase_props` second half `≤ 2^24` from `denseSplit_end` (was a decided `≤ 0xffeca8`); header text.
- Source headers identify submission 23aece34 (F5_2871 tree); the source wording check passed.
- Verifier spare about 73,000 cycles. The rank proofs confirm `cnt_lt_pow63` and
  the other word-size lemmas keep names and statements.
- Exported statements: unchanged (names, shapes, `WotsEvalCode`, `wotsEvalCode_SG/VF`); only the values of
  the cost constants move.

## Bounds (formula proved earlier: accepted `692 + 12·depth + 12·(L−2) + 6·s` cycles, steps 18 fewer)

| Layer | (L, w, s) | a, b | u0..u1 (m) | depth | cycles | steps |
|---|---|---|---|---|---|---|
| 0 | (22, 43, 508) | 11, 11 | 46..462 (417) | 9 | 4,088 | 4,070 |
| 1 | (22, 43, 508) | 11, 11 | 46..462 (417) | 9 | 4,088 | 4,070 |
| 2 | (21, 53, 622) | 10, 11 | 50..520 (471) | 9 | 4,760 | 4,742 |
| 3 | (20, 69, 834) | 10, 10 | 154..680 (527) | 10 | 6,032 | 6,014 |

Rejected word: 46 cycles, 37 steps. Four layers accepted: 18,968 cycles, against the base decoder at 680 each
(2,720): +16,248 on the verifier.

## Proof dependencies

- Rank and unranking: `cnt_lt_pow63 (l) (hi : i ≤ denseB l) (j)`, `cnt_lt_pow64`, `splitPrefix_lt_pow128`,
  `layerCount_lt_pow128`, the bracket and unranking lemmas, names unchanged. On layer 2, `53^11 > 2^63`, so the
  proof through `w^b` must change.
- Table layout: `DenseAt`, `countAddr_bounds`, `denseCountBase_ge`, `denseCount_end`, `denseSplit_end`,
  `DenseAt.of_getMem_eq` with a numeral table start; `denseCountBase`, `denseSplitBase`, `rodataWord_htParam`
  fields 4 to 9 as before.
- Assembly: `CODE_dense_eval` (same words expected), `SG/VF_PC_dense_eval`, `codeAt_SG/VF_dense_eval`,
  `SG/VF_CODE_wots_eval_digest`, `denseU`.

## Build record

| Configuration | Target | Result | Log |
|---|---|---|---|
| Outdated `Images` | both | exit 1, stopped in `Images` | f-mdec-20261206T110555.log |
| Ported dependencies | both | exit 1: three `omega` in `dn_probe_loop` (no window bound in context) | f-mdec-20261206T111859.log |
| Ported dependencies, corrected proof | both | **exit 0**; axioms `[propext, Classical.choice, Quot.sound]` for `dn_main` and `wotsEvalDigest_spec` | f-mdec-20261206T113234.log |

The recorded sources match the successful build (sha256 prefixes `e1702e385dbe` DenseEvalProof,
`6dec03dec84d` WotsEvalProof). The window fix: `dense_window : 0x10000 ≤ DENSE_LO ∧ DENSE_HI ≤ 2 ^ 24` (from
`dense_layout_facts` and one `decide` on the generated constant), destructured into `dn_probe_loop`,
`dn_pos_loop`, `dn_half`'s caller and `dn_mid`, and used in `denseSplitBase_props`.
