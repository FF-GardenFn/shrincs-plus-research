Working notes from the build of the 2,852-byte whole-program proofs; kept for their technical detail.

# Whole-program proofs, certificate, Solution and claim for p852

Drafts: `Certificate.lean`, `Solution.final.lean` (A = 489512), `claim.json`, `MtopFinal.lean` = the Solution text with the
namespace renamed plus `#print axioms` lines, for a probe build under `F5d/`. Scratch overlay builder:
`.../mtop852/prep.sh <drafts>`. Final assembly: `p852/release/assemble.sh`. Limited build: `.../mtop852/tools/limited-build-remote.sh <assembled tree>` (organizer's limits: 24 GiB, no swap, 2 CPUs,
fresh candidate artifacts, memwatch).

## State

| File | State | Build |
|---|---|---|
| `Machine/CommonHelpers.lean` | in `p852/lean`; N's file is the 2,871 one, the earlier change applies | scratch `f-mtop-20261206T111134` (with N's Unrank, DecodeHMsg, Keygen, BgsVerify unchanged): 0 |
| `Machine/VerifyProof.lean` | in `p852/lean` | scratch `f-mtop-20261206T111543`: 0, module 41 s |
| `Machine/SignProof.lean` | in `p852/lean` | scratch `f-mtop-20261206T111812`: 0, module 22 s |
| `Certificate.lean` | draft (570800 -> 570400) | depends on Budgets and the end of the SecFinish chain |
| `Solution.lean`, `claim.json` | drafts (S 2852, A 489512, C 570400; `rw` form) | with Certificate |

The isolated builds used preliminary Base/DenseAt and HtVerifyProof (with a WotsEvalProof stand-in),
HtTree/HtSign/GcL3/GcHtSign, PackSig* and the unpack modules.

## Statements used

- `F5d.verify_entry_shim s hpc : ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = VF_PC_unpack_sig ∧ x1 = 0x1004 ∧
  x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ mem equal`.
- `F5d.sign_entry_shim s hpc : ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_gc_tb ∧ x1 = 0x1004 ∧ x2 = DATA_BASE ∧
  RegsPreserved [.x1, .x2] s t ∧ mem equal`; then N's `gcTb_spec`.
- `htVerify_spec`: + `hdense` after `hro`; fuel/steps 80000, cycles 365000, blocks 1893.
- `htSignG_spec`: + `hdense` after `hro`, before `htbl`.

## Verifier bound

Components ≈ 497,195 (unpack 40,000, decode 6,000, bgs 86,000, ht 365,000 (own sum ≈ 339,470), gc_hook 11,
check_hmsg 16, H_MSG 130, ~38 one-cycle words incl. the shim). Proved: internal ≤ 570,399, `verify_cycles ≤ 570400`.
Interpreter: worst honest verify 451,345 cycles.
