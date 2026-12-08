Working notes from the build of the dense table and machine memory interfaces; kept for their technical detail.

# `Machine/Base.lean` and `F5d/DenseAt.lean` on the 2,854-byte base (target 2,852)

Files: `p852/lean/ShrincsGolfCandidate/F5_2871/Machine/Base.lean`,
`p852/lean/ShrincsGolfCandidate/F5d/DenseAt.lean`. Related notes:
`f5/NOTES-mbase.md`.

## State

- Both files BUILT on the p852 tree. The copies PUBLISHED in `p852/lean` have sha256 prefixes Base `de78d809ebd9a8eb…`, DenseAt
  `e8a777e83fcfcfc5…`); `BUILD_EXIT=0` `f-mbase-20261206T112223.log` (full compile `…112007`, 2 min
  13 s). Axioms of the printed lemmas: propext, Classical.choice, Quot.sound.
- The source headers identify submission 23aece34.
- Base: the clean three-way merge (N changed `htWotsBase`/`htAuthBase`) plus the layout re-parameterization below;
  `checkHtParams` passes on the patched legacy words (field +80 = the sum 508).
- Generic proofs were checked first on the f5 tree with its layout (`f-mbase-20261206T105635.log`).

## Every layout number is a generated name

Base (namespace `Machine.Base`): `DENSE_LO := DENSE_TABLES_LO.toNat`, `DENSE_HI := DENSE_TABLES_HI.toNat`,
`DENSE_TABLES_BYTES := DENSE_HI - DENSE_LO`, `DENSE_GAP_BYTES := DATA_BASE.toNat - DENSE_HI`;
`dense_layout_facts` (one `decide`), `denseTables_length_eq`, `IMAGE_DATA_BASE_toNat : IMAGE_DATA_BASE.toNat =
DENSE_LO`; `denseCountBase l := DENSE_COUNT_BASE_l.toNat`, `denseSplitBase l := DENSE_SPLIT_BASE_l.toNat`.
Loader facts over variable lists: `RodataAt.of_writeBytesAsWords_legacy (s) (T Z) (hT : T.length =
DENSE_TABLES_BYTES) (hZ : Z.length = DENSE_GAP_BYTES)`, DenseAt's `loader_word`. DenseAt: `denseLayerOff l :=
denseCountBase l - DENSE_LO`, matched with Images' `denseLayerBlock_length_k` by one `decide` per layer.

## Exported statements (unchanged except for the two bounds and the sign shim)

- `DenseAt s` (same definition); `DenseAt.of_memEq (h) (hm : MemEqOutside ranges s t)
  (hr : ∀ rng ∈ ranges, rng.2 ≤ DENSE_LO ∨ DENSE_HI ≤ rng.1)` (was `0xfc6930` / `0xffeca8`; discharge with
  `by decide`); `DenseAt.of_getMem_eq`, `setReg`, `setPC`, `writeBytesAsWords_below (hb : … ≤ DENSE_LO)`.
- `denseAt_initial_sign`, `denseAt_initial_verify`; Base `initialState_sign_eq`, `initialState_verify_eq`,
  `initialState_{sign,verify}_sp`, `rodataAt_initialState_{sign,verify}` (same statements).
- `sign_entry_shim (s) (hpc : s.pc = 0x1000#64) : ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_gc_tb ∧
  t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = DATA_BASE ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a`
  (CHANGED: N's sign word 0 is `jal ra, gc_tb`; the shim now ends at gc_tb with ra = 0x1004, like verify's).
- `verify_entry_shim`: as before, with `t.pc = VF_PC_unpack_sig`.
- Base `DENSE_LO_val : DENSE_LO = 0xfc5df0`, `DENSE_HI_val : DENSE_HI = 0xffeca8`, `dense_bounds_val` (numeral forms
  for `simp only` before `decide`).
- Removed: `denseU_values` (layout-specific numbers), `denseData_getElem?_rodata` (internal).

## Findings

N's Gc files do not use `initialState`, `dataBase` or the loader's sp; they use `DATA_BASE` / `RodataAt` (848 legacy
bytes, unchanged: N's data did not grow, its +784 bytes are code) and `sp = DATA_BASE` at `ht_sign`; frames down to
0xfffbc0; TBL at [0x20040, 0x24000). DenseAt carries across them with `of_memEq … (by decide)`.

## Build record

| Configuration | Target | Result | Log |
|---|---|---|---|
| f5: generic proofs, old layout | `Machine.Base`, `F5d.DenseAt` | `BUILD_EXIT=0` | `f-mbase-20261206T105635.log` |
| p852 with fixed dependency versions | `Machine.Base`, `F5d.DenseAt` | `BUILD_EXIT=0` | `f-mbase-20261206T112007.log` |
| p852 with comment correction | same | `BUILD_EXIT=0` | `f-mbase-20261206T112223.log` |
