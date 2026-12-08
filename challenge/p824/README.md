# Padding searches on the 2,825-byte tree

**Question.** Can a signature omit bytes from three authentication paths while keeping the physical tree indices and meeting the verifier's compression limit?

**Approach.** The 2,824-byte design searches the unused top subtree for agreement modulo 161. The 2,822-byte design also searches two lower subtrees for agreement on the low byte and reduces the chain sums on layers 0, 1 and 3. The verifier restores each omitted field from the half-root it computes.

**Result.** On all 20 primary test vectors the machine signer matched the reference byte for byte. Verification used 2,314 compression blocks and 510,461 to 516,790 cycles on those vectors. `Machine.KeygenProof` and `Machine.AutoLayout` compiled; the notes do not establish a full certificate.

**Status.** PARTIAL BUILD, unfinished. The 2,822-byte design supersedes the 2,824-byte row where they differ.

`COMMON.md` and `COMMON-2822.md` describe the two rows. The independent audits are in `s1/` and `t1/`; `z1/` contains the specification, exact constants and reference program, and `z2/` contains the security argument and its arithmetic checks. `machine-sv/` contains the signing and verification images and tests. `lean2822/` and `notes/` contain proof sources and module build results. `k1/` and `k3/` test further size reductions.
