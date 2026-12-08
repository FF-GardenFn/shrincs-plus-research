# First strictly greater prefix in the Gate16 RV64IM verifier

[ProbeLoop.lean](ProbeLoop.lean) proves `first_strict_machine` on the complete 7,896-byte verifier from signed-image revision `334eef7a430eefcc8ee875b48a5c6cdd01e98e90`. Its actual verifier code SHA-256 is `15e038a1d4768ff51e32fdde9dc196e038b0caeeedd3f78544878462716cf230`. The [receipt](probe-kernel.json) also pins the 630,448-byte data image, the 21 instruction words, the upstream sources and the generated Lean modules.

**Contract.** For a live interval `l < h`, enter at PC `0x2848`. Registers `x20,x25` hold the bounds, `x19` the row base, and `x24,x23` the high and low halves of the threshold. Require `h ≤ cap ≤ 524` and `h − l < 64`. For each indicated index through `cap`, the two loads at `row + 16*i` and `row + 16*i + 8` must be valid aligned reads, and their low/high limbs must spell the specified prefix. The prefix is monotone and the value at `h` exceeds the threshold. When the two bounds already agree, the shared theorem starts at the exit; it does not assume the entry guard executed.

**Result.** The machine reaches PC `0x270c` with both `x20` and `x25` equal to the first index in the interval whose prefix is strictly larger. Every earlier index in the interval is at or below the threshold. Memory is unchanged. The proof contains only ordinary instructions, all charged one cycle here. The bound is **108 cycles**: at most 18 per iteration times at most six midpoint probes. It covers sparse rows with repeated prefix values, including equality on both limbs.

- [ProbeIndex.lean](ProbeIndex.lean): five instructions compute `mid = l+(h-l)/2` and `row+16*mid`; truncation, sign extension and the 32-bit word addition are exact under the bound.
- [ProbeMachine.lean](ProbeMachine.lean) and [four generated path derivations](probepaths.py): compare the high limbs and, only on equality, read and compare the low limbs. The strict-greater case costs at most seven instructions; the at-or-below case at most five.
- [ProbeEdges.lean](ProbeEdges.lean): the two actual update paths set the bounds and the signed branch reaches the loop or its exit. [ProbeIteration.lean](ProbeIteration.lean) joins the address, comparison and update while preserving the row and threshold.
- [ProbeLoop.lean](ProbeLoop.lean) proves the executed loop agrees with the [numerical search](../Search.lean) and applies its first-strict and probe-count theorem.

From the challenge directory, with the same pinned native Lean 4.33.1 toolchain:

```sh
python3 -B enum15/gate16/probeproof.py
```

This replays the receipt from a fresh temporary directory, one module at a time. The [driver](probeproof.py) derives the word list from the full frozen program. Every fetch theorem is checked through the organizer’s decoder; the execution uses the pinned `ordinaryStep`, instruction prices and `Steps` definition. The source archive of the implementation parent #356 and pinned RISC-V semantics are checked by digest. Only Lean’s standard logical axioms can appear in the audited lemmas. No official checker run or score is implied.

**What remains.** The [separate table receipt](language-kernel.json) proves the physical prefix values embedded in both programs. A caller theorem must connect those values to the actual runtime `readsRow` memory and `x19`: select the right layer, suffix length and remaining exceptional-digit allowance; establish threshold subtraction, interval endpoints and the 128-bit residual-rank update; cover the two exceptional/top-digit paths and exits. The independent 43,084/14,988-cycle estimates for unpack/four decoders are still conditional. The all-message correctness and adaptive security games, signer/keygen costs, and unchanged official checker remain open.
