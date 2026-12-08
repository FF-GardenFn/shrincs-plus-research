Working notes from the build of the 2,852-byte security proof; kept for their technical detail.

# Security of dense labels on the 2,854-byte base (target 2,852)

`N` = `submission/ShrincsGolfCandidate/F5_2871`.
Earlier notes (2,871-byte base): `CH/f5/NOTES-sec.md`.

## State

- The inspection of N's security chain is summarized below.
- `F5_2871/SecFinishMid.lean` (in `p852/lean`) is N's file plus the
  typed `rfl` in `signLayer_at`'s `none` branch (N:625 -> `exact (rfl : (none : Option (HtLayerSig l × BitVec 256)) = none)`)
  and a 6-line header. Same reason as at 2,871 (`CH/f5/NOTES-sec.md` section 2). No statement changed.
- Every other Sec*, Salt*, Security, Extraction, FoldScan file builds unchanged from N.
- `SecFinish` (`f5_security`) and `Security` build: see the record.

## Read of N (what the port touches)

- Import order as at 2,871; `GateCarry` (imports `BgsCode`) is imported only by `Spec`.
- Byte-identical to 2,871: SecCarryHit, SecCarryWidth, SecCarrySites, SecCarryEarly, SecCodec, SecBlindGame,
  SecTransfer, Rates, BlindCore, BgsCover, SaltCharge. All other Sec*/Salt*/Security/Extraction files differ.
- Decoder names used: the same set and nearly the same counts as at 2,871 (`extractDigitC`, `wotsValidC`, `payloadC`,
  `wotsAcceptC/Ans`, `carryTarget/Clear/Splice`, the kept lemmas, `receiptZeroInvalid` by `decide +kernel` at
  SecCarrySites:38). No retired name, no `htP`, no `layerCount`, no label width as a number.
- Charge: one fixed `merkleWords` pair (SecCarryHit:130, SecPlantedTransfer:485), `≤ rHi`; unchanged.
- Gate carry: `auth[3][7]` low 16 bits (`gcIdx`, `k.val = 7`); labels at `authZero` (k = 0). Start reveals are
  `xmssAt 3 7 j 0#64` (height 7); the layer-3 label site is height 0. No interaction.

## Build record

| Target and configuration | Result | Log |
|---|---|---|
| SecFinish, Security; Digits `7268a2eb` and SecFinishMid | `BUILD_EXIT=0`, 3,479 jobs, no sorry | `f-sec-20261206T113003.log` |
| **SecFinish, Security** (Digits `c702d466`, DigitsCarry `7c38f2d9`, Spec `d990e86f`, Wire `8ea7be2d`, CarryFacts `274dd60f`, DenseRank `cb9c41c9`, SecFinishMid `e19b76c4`) | **`BUILD_EXIT=0`**, 3,479 jobs, no sorry | `f-sec-20261206T113950.log` |
| **SecFinish, Security**, SecFinishMid with the public header (`63355382`; also Completeness `166c2f25`, Budgets `bbd1839b`) | **`BUILD_EXIT=0`**, 3,479 jobs, no sorry | `f-sec-20261206T115009.log` |
| Axiom check in `F5d/FsecAxioms.lean` on a copy of the same overlay | `BUILD_EXIT=0`; `f5_security` depends on axioms: `[propext, Classical.choice, Quot.sound]` | `f-sec-20261206T114916.log` |

Not run: a build with N's own SecFinishMid to confirm the typed `rfl` is still needed at 2,852 (at 2,871 it was, and N's `signLayer_at` is the same proof). To recheck after any change to DigitsCarry, Spec,
Wire, CarryFacts, Digits or DenseRank: from `CH/p852`,
`tools/vmbuild.sh f-sec ShrincsGolfCandidate.F5_2871.SecFinish ShrincsGolfCandidate.F5_2871.Security`.
