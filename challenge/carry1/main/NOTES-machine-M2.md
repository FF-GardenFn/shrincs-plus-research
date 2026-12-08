Working notes from the build of the Carry1 signature packer and unpacker; kept for their technical detail.

# Machine package M2 (signature pack and unpack): the statements the signer and verifier import

Status: ALL BUILT (exit 0, `m-codec` tree): `SigMem`, `SigCodec`, `SigUnpack`, `SigPack`,
`SignFinal`, `SignPackGen`; `#print axioms` of the main specs: `[propext, Classical.choice, Quot.sound]`. Every
statement below is the proved one. Files (overlay, `carry1/main/lean/ShrincsGolfCandidate/Bgs4/Machine/`), derived from
the 2,881 leader's files of the same names (Apache License 2.0). `SignCompact.lean` needs no change (the leader's
copy builds against `S_BYTES = 2874`) and is not overlaid. `SignFinal` no longer imports `SignStart` (it defines its
own `sbF`), so its proof is independent of changes to that module.

## 1. What M2 needs from the parameter table (M1, `TablesAndCtrs.lean`)

`ctr_radix` reads only the `+64` field of `HT_PARAMS[l]`. M2 states it with its own predicate (in `SigCodec.lean`;
`SigCodec` no longer imports `TablesAndCtrs`):

```lean
def CtrRadixAt (s : MachineState) : Prop :=
  ∀ l < 4, s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64) = BitVec.ofNat 64 (htMaxCtr l)
theorem CtrRadixAt.of_getMem : CtrRadixAt s → (∀ a, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → t.getMem a = s.getMem a) →
  CtrRadixAt t
```
The leader's `HtParamsTableAt s` (`L/TablesAndCtrs.lean:43`, conjunct 9) already gives it (`+64 = htMaxCtr l`);
`cinit` rewrites `+32..+56` and `+112` only. One projection from the post-`cinit` invariant supplies `CtrRadixAt`
for the signer and verifier specifications below.

## 2. `unpack_sig` (verify), `SigUnpack.lean`

```lean
/-- NARR[179] after unpack_sig: the 42 raw bits shifted up by the 16 gate bits (lo1 = hi = 0). -/
def wireTop (ws : WireSigC) : Node := BitVec.ofNat 129 (ws.raw * 2 ^ 16)
/-- The quotient digit sq at HIDIG[178] (0x49b2), one byte. -/
def SqAt (t : MachineState) (sq : Nat) : Prop := (t.getByte (hidigA 178)).toNat = sq

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_unpack_sig) (sig : Bytes S_BYTES)
    (hsig : SigBitsAt s sig) (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t k c, Steps verifyImage s k c t ∧ k ≤ US_STEPS ∧ c ≤ US_CYCLES ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved unpackSigClob s t ∧
      MemEqOutside (usMem (s.getReg .x2)) s t ∧
      (decodeSig sig = none → t.getReg .x10 = 1#64) ∧
      (∀ p, decodeSig sig = some p → k = US_STEPS ∧ c = US_CYCLES ∧ t.getReg .x10 = 0#64 ∧
        NarrSigAt t (topFillSig p (wireTop (wireOf p))) ∧ SqAt t (wireOf p).sq ∧
        ∀ l : Fin D_LAYERS, t.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
```
plus `unpackSig_spec_bytes` (the same from `SigBytesAt`). Equivalently, through `decodeSigW sig = some ws`:
`ws = wireOf p`, NARR holds `topFillSig ws.p (wireTop ws)`, `HIDIG[178] = ws.sq`, CTRS hold the full counters.
`decodeSig` fails exactly when the machine returns `a0 = 1`: pad bit 22,991 set (checked after the walk, by
`vf179n`), `SMALL ≥ ∏ smallRadices` (a nonzero final quotient, checked before the walk). A digit out of radix cannot
occur: the digits are remainders. `usMem` = the leader's (`CTRS[1..4]`, `NARR`, `[LIMBS, HIDIG_END)` =
`[0x4800, 0x49b8)`, the 16-byte stack slot).

## 3. `pack_sig` (sign), `SigPack.lean`

The count is no longer a constant: `hdig` calls `node_split`, whose `divmod128_64` takes 2 more steps per 1 bit of
the quotient. It is exact as a function of `NARR[179]`'s two low words:

```lean
def psN (x : Node) : Nat := nsCost (nodeLo0 x).toNat (nodeLo1 x).toNat   -- = 543 + 2 * dmOnes (nsQ .. / 58099) 64
def psSteps (x : Node) : Nat := 93631 + psN x      -- psSteps_le : ≤ PS_STEPS = 94302
def psCycles (x : Node) : Nat := 115048 + psN x    -- psCycles_le : ≤ PS_CYCLES = 115719

theorem packSig_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p)
    (hnarr : ∀ i < 179, NarrAt s i (narrNodeOf p i)) (x : Node) (hxm : InMerkle x)
    (hx : topStrip x = narrNodeOf p 179) (hxn : NarrAt s 179 x)
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (p.ctrsHt l))
    (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s (psSteps x) (psCycles x) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      readBuffer t 80 S_BYTES = encodeSig p ∧ RegsPreserved packSigClob s t ∧
      MemEqOutside (psMem (s.getReg .x2)) s t

/-- The signer's full view (EncodableFull) in NARR: the wire carries `topStripSig P`. -/
theorem packSig_spec_top (s) (hpc) (P : ParsedSig) (hP : EncodableFull P) (hnarr : NarrSigAt s P)
    (hctrs : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) = BitVec.ofNat 64 (P.ctrsHt l))
    (ht : CtrRadixAt s) (hsp : SpOK (s.getReg .x2)) :
    ∃ t, Steps signImage s (psSteps (narrNodeOf P 179)) (psCycles (narrNodeOf P 179)) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ readBuffer t 80 S_BYTES = encodeSig (topStripSig P) ∧
      RegsPreserved packSigClob s t ∧ MemEqOutside (psMem (s.getReg .x2)) s t
```
`psMem sp` grows: `psRegions = [(80, 2968), (0x2e80, 0x2ea8) (NSBUF), (0x4800, 0x5b80)]` and the stack slot is
`[sp - 32, sp)` (pack_sig's 16 bytes and node_split's 16 bytes below them). `packSigClob` adds `a3`, `a7` (`x13`,
`x17`): `[x5, x6, x7, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x28, x29]`.

## 4. The final phase (`SignPackGen.lean`, `SignFinal.lean`)

`final_halts` and `final_spec` keep their shapes with the counts `finalSteps x := 1 + psSteps x + 2`,
`finalCycles x := 1 + psCycles x + 2` (`x = narrNodeOf p 179`, any contents for `final_halts`), and the bounds
`finalSteps_le : finalSteps x ≤ FINAL_STEPS = 94305`, `finalCycles_le : finalCycles x ≤ FINAL_CYCLES = 115722`;
`HtParamsTableAt` becomes `CtrRadixAt` in both, `gcStripSig` becomes `topStripSig` in `final_spec`, `final_spec_mk`.
`SignPackGen.packSig_halts` (any `NARR`, `CtrsOK p`) takes exactly `psSteps (narrNodeOf p 179)` steps, the same count
as `packSig_spec_top`, so `Steps.det` matches the two runs. `Steps.det` still applies (both runs from the same
state take `finalSteps x` steps). CONSEQUENCE for the signer (SignProofG's `FinalGen FK FC`): its
`∃ t, Steps signImage s FK FC t` becomes `∃ t k c, Steps signImage s k c t ∧ k ≤ FK ∧ c ≤ FC`, with
`FK = FINAL_STEPS`, `FC = FINAL_CYCLES` the maxima; `final_steps_le`, `final_cycles_le` are unchanged in form.
`FinalGen`'s counter hypothesis becomes the full counter (`ctrs.getD l 0`, no `% htWireRadix`; `htWireRadix =
htMaxCtr`), and its conclusion's `gcStripSig` becomes `topStripSig`.

## 5. Kernels (`SigMem.lean`)

`SigMem`: `divModLimbs_spec` (38 limbs, 348 steps / 576 cycles), `mulAddLimbs_spec` (38 limbs, 308 / 422),
`getBits_spec`, `putBits_spec` (unchanged), and `dm128_spec` (`divmod128_64`, exact: `517 + 2 * dmOnes ((hi * 2^64 +
lo) / d) 64` steps = cycles; `hi < d < 2^63`, `lo < 2^64`; no memory write; clobbers `t0, t1, t2, a0, a1`).
`SigCodec` (built): `CtrRadixAt`, `CtrRadixAt.of_getMem`; `ctrRadix_spec` (`codeAt_cr_sign` / `codeAt_cr_verify`, 5
steps, `a0 = htMaxCtr l` from `s1 = l`); `nodeSplit_spec` (sign, `SG_PC_node_split`; `a4 = lo0`, `a5 = lo1`,
`a2 = out` with `out % 8 = 0`, `0x2000 ≤ out`, `out + 40 ≤ 0x5000`, `NsSpOK sp` (`sp % 8 = 0`, `0x5010 ≤ sp`): writes
`nsOut (nsQ lo0 lo1) k` at `out + 8k`, `k < 5`, i.e. the remainders by `58099, 58099, 54666, 54666` and the last
quotient of `nsQ lo0 lo1 = (lo0 + 2^64 lo1) >> 58` (`nsQ_eq`); exactly `nsCost lo0 lo1 = 543 + 2 * dmOnes (nsQ lo0
lo1 / 58099) 64` steps, `+ 18` cycles; writes only `[out, out + 40)` and the dword `sp - 16`; clobbers `t0-t2, a0-a3`).
`tsetup` (TG at `0x2e00 + 40 j`) can call it as is.
