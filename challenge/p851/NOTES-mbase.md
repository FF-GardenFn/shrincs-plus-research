Working notes from the build of the 2,851-byte machine memory layout; kept for their technical detail.

# p851 machine memory layout: source changes and compilation

- Changed against 483's text: `Machine/Base.lean` is a clean three-way merge (`diff3 -m`, no conflict) of the p852
  file onto 483's (483 touches only the node-map lemmas and the run_chain_c blocks; the port changes only the loader section,
  the layout names and fields 4 to 9 of `htParamField`; fields 10 and 13 read 483's `htTargetSum` and `htCtrCap`, so
  the sums 507/508/624/834 and caps 22, 22, 17, 13 times 2^18 come from `Digits` with no text here); header names
  submission 5e052658. `F5d/DenseAt.lean`: p852's file with the verify shim ending at `VF_PC_unpack_sig2`
  (483's verify word 0 is `jal ra, unpack_sig2`, 0x22e0), shim jump `jal zero, +3568` from 0x14f0; sign shim
  unchanged (483's sign word 0 is still `jal ra, gc_tb` at 0x2704).
- Image assumptions at the source check: the shim immediates assume the shims remain at 0x1554 (sign, words 341..343)
  and 0x14e8 (verify, words 314..316) with words `jal ra, +1364` / `+1256` at word 0 and `jal zero, +4520` /
  `+3568`; `dense_bounds_val` holds this port's table bounds 0xfc5df0 / 0xffeca8, which change with the new tables
  (layer 0 back to sum 507), so its two numerals must be set from the emitted `AutoLayout.DENSE_TABLES_LO/HI`.
- Most sensitive layout checks: `dense_bounds_val` (the two numerals), then `verify_entry_shim` if the shim words or
  `unpack_sig2`'s address differ; `checkHtParams` if the patch to the legacy rows (fields +32..+88) does not
  match 483's other fields. Everything else is generated-name based and should re-decide.

## Build on 483 (organizer master 76f70a6ac409)

- `Machine.Base`, `F5d.DenseAt` from the shared `p851/lean` overlay: `BUILD_EXIT=0`
  `f-mbase-20261206T130100.log` (3,403 jobs). One fix in place: `dense_bounds_val` / `DENSE_LO_val`
  = 0xfc5e00 (the emitted `DENSE_TABLES_LO`); the verify shim words matched the emitted ones (`jal zero, +3568`). A source-copy failure did not reach Lean.
