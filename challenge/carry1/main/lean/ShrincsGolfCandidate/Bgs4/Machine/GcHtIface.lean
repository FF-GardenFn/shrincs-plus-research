import ShrincsGolfCandidate.Bgs4.Machine.SignHt
import ShrincsGolfCandidate.Bgs4.Machine.SignTrial

/-!
# Gate carry (`S = 2,881 B`): the hypertree-phase interface (`GcHtIface.lean`)

`SignTrial.HtSpecHyp` is what `SignTrial` / `SignProofG` consume from the hypertree phase of the gate-carry signer:
from sign word `227` (`pc = 0x138c`) with the signer statics, the top table in `TBL` (`GcTable.TblAt`), `tp = pos` and
the merged forest children in `CHILD`, the machine lockstep-simulates `Scheme.signHtLoopEG skSeed tbl` and ends at
`memo_reject` (a layer's counter range is exhausted) or at `call pack_sig` (`0x14c0`, with the HT nodes in `NARR` and
the counters `ctr % htWireRadix l` in `CTRS[1..4]`), keeping `KeepRegion` (which includes `TBL`).

`htSpecHyp` discharges it with `SignHt.ht_specG` at the gate-carry constants `HT_STEPS_G` / `HT_CYCLES_G` /
`HT_FAIL_CYCLES_G` (layer `3` = the `gtree` auth copy from `TBL` + one `leafSkipM` leaf, `gl3`).

Carry1 (`S = 2,874 B`): patched copy of the accepted 2,881-byte leader's file (the organizer's repository, Apache
License 2.0). The ideal is `signHtLoopEG skSeed tbl (layerTgt tbl pos)`; the hypothesis also takes the top-half digits
`TgAt s tbl` (`TG`, part of `KeepRegion`); the counters in `CTRS[1..4]` are stored in full, which is
`ctr % htWireRadix l` since `htWireRadix l = htMaxCtr l > ctr`; the footprint `htMemE` adds `htsel`'s `TGT` and
`sdec`'s stack frame. The constants (values: `HT_STEPS_G = 455,521,684`, `HT_CYCLES_G = 1,675,900,772`) fit
`SignProofG`'s reference budget (`HS, HC, HCF ≤ 3,890,000,000`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcHtIface

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignTrial
open ShrincsGolfCandidate.Bgs4.Machine.SignTargets

/-- `KeepRegion` (`RSTATE`, memo, `NARR` slots outside the HT ones, `TBL`, `TG`) is disjoint from the HT footprint. -/
theorem keep_outside_htMemE (a : Word) (h : KeepRegion a) :
    ∀ rng ∈ SignHt.htMemE, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro rng hr
  simp only [SignHt.htMemE, SignHt.htMem, SignHt.narrRng, SEL_LO, List.mem_cons, List.mem_nil_iff, or_false] at hr
  unfold KeepRegion at h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- **The hypertree hypothesis of the Carry1 signer**, discharged by `SignHt.ht_specG`. -/
theorem htSpecHyp (G : GrpSpecs) (sk : SecretKey) (msg : Message) :
    HtSpecHyp G sk msg SignHt.HT_STEPS_G SignHt.HT_CYCLES_G SignHt.HT_FAIL_CYCLES_G := by
  intro s pos cur tbl hpc hstat htbl htg htp hpos hch
  refine (SignHt.ht_specG sk msg pos cur tbl hpos s hpc hstat htbl htg htp hch).conseq le_rfl ?_
  rintro t res c ⟨⟨hstat', hmem, _, hres⟩, hcs, hcc⟩ _
  refine ⟨?_, hstat', fun a ha => hmem a (keep_outside_htMemE a ha), hcs, hcc⟩
  rcases res with l | ⟨s1s, oths, auths, ctrs⟩
  · exact hres
  · obtain ⟨hpc', h1, h2, h3, h4, hs1, hoth, hauth, hctr⟩ := hres
    exact ⟨hpc', ⟨⟨h1, h2, h3, h4⟩, hs1, hoth, hauth, fun l hl => by rw [SignHt.ctrs_cell l]; exact hctr l hl⟩⟩

/-! ### The Carry1 HT constants fit `SignProofG`'s reference budget (`HS, HC, HCF ≤ 3,890,000,000`). -/

theorem ht_steps_le : SignHt.HT_STEPS_G ≤ 3890000000 := by decide
theorem ht_cycles_le : SignHt.HT_CYCLES_G ≤ 3890000000 := by decide
theorem ht_fail_cycles_le : SignHt.HT_FAIL_CYCLES_G ≤ 3890000000 := by decide

theorem ht_steps_eq : SignHt.HT_STEPS_G = 455521684 := by decide
theorem ht_cycles_eq : SignHt.HT_CYCLES_G = 1675900772 := by decide

end ShrincsGolfCandidate.Bgs4.Machine.GcHtIface
