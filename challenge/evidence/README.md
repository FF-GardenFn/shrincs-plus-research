# Local evidence for signature size, execution, and proof claims

**Question.** Which measurements and independent checks support the FixedSum29 construction and its resource bounds?

**Approach.** The receipts record executions of the program images, arithmetic and control-flow checks, symbolic decoder checks, and a build of the individual Lean modules. The overlay and checker records identify which parts of a challenge submission were present.

**Result.** For the 5,232-byte candidate, the valid verification trace uses 1,911 compressions and 320,201 cycles. The separate control-flow bound is 671,000 cycles under its stated premises; the overlay lacks a certificate.

**Status.** LOCAL.

`rv-vectors.json` and `baseline-rv.json` record execution traces. `verify-cfg.json`, `solver.json`, and `decoder-rv-blocks.json` record machine checks; `lean-leaves.json` lists compiled modules. `math.json`, `occupancy.json`, and `rare-tape.json` cover arithmetic and independent-tape estimates. The allocation and wire-floor receipts give bounds for specific designs. `overlay.json`, `source-policy.json`, and `checker-host.json` record the submission contents, format check, and checker preflight.
