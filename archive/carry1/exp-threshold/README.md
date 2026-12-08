# Threshold disclosure on the 2,881-byte base

One line of the leader's `Bgs4/Security/WaveD/WotsPatch2899.lean` changed: the start disclosure of the top tree
`Site.htH l tree h idx = topRootSite ∨ (l.val = 3 ∧ h.val + 1 = GC_LEVEL)` (the root and the two top halves) becomes
`l.val = 3 ∧ 4 ≤ h.val` (every top-tree node of 0-indexed merge height 4 and up: what the tail's weight needs).
The experiment tests whether the full parent security chain builds with the wider disclosure. Build command:
`CARRY_OVERLAY=<this dir>/lean ../tools/vmbuild.sh thr ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjO2Main`.

## Result: the chain rebuilds

Across four builds, three proof files required changes because they destructured the old
form of the condition:

| File | What was adapted | Why it stays true |
|---|---|---|
| `Bgs4/Security/WaveD/WotsPatch2899.lean` | the line itself; two steps of the pair-site lemma | two siblings have the same height, so they are disclosed together |
| `Bgs4/Ext2899/BlindGame2899/Disclosed.lean` | `disclosed_topRootSite`; the upward-closure step; `disclosed_htTreeLabel_signed` | the root has height 8; a threshold on height is upward closed; the condition never holds below layer 3 |
| `Bgs4/Ext2899/BlindProjO2Couple.lean` | `gateRelabelV_congr_disclosed` (the two top halves are disclosed) | they have height 7 |

The successful build covered `ShrincsGolfCandidate.Bgs4.Ext2899.IdealSecure2899Final` and `…BlindProjO2Main`, 3,793 jobs, exit 0
(`thr-20261206T011652.log`). The leader's security chain does not depend on the top tree's
interior being hidden below the two halves. These three patched files are the start of package H (the tail).
