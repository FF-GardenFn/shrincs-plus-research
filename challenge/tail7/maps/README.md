# Proof maps of the parent certificate

These studies examine the parent certificate for Match15 and, where indicated, Tail7. The line references use #370. The cited security files are byte-identical in pinned #375; the five machine files differ slightly, so declaration names identify the corresponding proofs.

| File | What it maps |
|---|---|
| [BUDGETS-as-received.md](BUDGETS-as-received.md) | compression budgets and completeness |
| [MACHINE-as-received.md](MACHINE-as-received.md) | machine refinement, images, wire format |
| Security maps | the security field |

## Source and build checks

- Confirmed at the source: the 5-bit pair-index field (`Bgs4/Wire.lean` 122 to 131), confirmed by two independent source checks; `frameFromFields` range check on the tree word (`Security/Circuit.lean` 662); `merkleNodeOf` keeps answer bits 0 to 119 (`Params.lean` 592); the lazy game and its potential (`Ext2899/BlindProjO2Couple.lean` 37 to 274, `BlindProjO2Main.lean` 37, 277, 526); `sampleRem` and `queryBadO` (`BlindProjO2SiteCost.lean` 487, 512); `realOnSecrets_le_detached` and `trimmed_le_detached` (`BlindSim2899B4.lean` 155, 168); the final assembly (`IdealSecure2899Final.lean` 612 to 720).
- Build result: the security study's route needs more top-tree nodes disclosed from the start. Changing the threshold in `Disclosed2899` from `7 ≤ h` to `4 ≤ h` (`Security/WaveD/WotsPatch2899.lean` 497) rebuilds 32 modules with no error in 3 minutes on the VM, and the parent's `Solution.lean` still checks.
- Not adopted as written: the security study's pre-sampled initial cache, its total-weight estimate `1 + 2^-90`, and the budgets map's 15-block trial. The route taken is in [../SECURITY-ROUTE.md](../SECURITY-ROUTE.md).
- The line estimates in all three maps were not independently checked.
