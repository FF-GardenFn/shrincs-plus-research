import ShrincsGolfCandidate.WctCompact.Core
import ShrincsGolfCandidate.Wct5.Machine.BuildTree
import ShrincsGolfCandidate.Wct5.Machine.VerTree

namespace ShrincsGolfCandidate.WctCompact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers ShrincsGolfCandidate.Wct5.Machine.BuildTree
open ShrincsGolfCandidate.Wct5.Machine.VerTree
set_option maxRecDepth 8192

theorem sg_routine_chain : CodeAt sign SG_PC_run_chain runChainCode :=
  sg_codeAt codeAt_runChain_sign (Or.inr (by decide))

theorem vr_routine_chain : CodeAt verify VR_PC_run_chain runChainCode :=
  vr_codeAt codeAt_runChain_verify (by decide)

theorem sg_routine_count : CodeAt sign SG_PC_build_wct_cnt buildWctCntCode :=
  sg_codeAt codeAt_buildWctCnt_sign (Or.inr (by decide))

theorem vr_routine_count : CodeAt verify VR_PC_build_wct_cnt buildWctCntCode :=
  vr_codeAt codeAt_buildWctCnt_verify (by decide)

theorem sg_routine_unrank : CodeAt sign SG_PC_wct_unrank wctUnrankCode :=
  sg_codeAt codeAt_wctUnrank_sign (Or.inr (by decide))

theorem vr_routine_unrank : CodeAt verify VR_PC_wct_unrank wctUnrankCode :=
  vr_codeAt codeAt_wctUnrank_verify (by decide)

theorem sg_routine_wots : CodeAt sign SG_PC_decode_wots decodeWotsCode :=
  sg_codeAt codeAt_decodeWots_sign (Or.inr (by decide))

theorem vr_routine_wots : CodeAt verify VR_PC_decode_wots decodeWotsCode :=
  vr_codeAt codeAt_decodeWots_verify (by decide)

theorem sg_routine_write : CodeAt sign SG_PC_write_sig_node writeSigNodeCode :=
  sg_codeAt codeAt_writeSigNode_sign (Or.inr (by decide))

theorem vr_routine_read : CodeAt verify VR_PC_read_sig_node readSigNodeCode :=
  vr_codeAt codeAt_readSigNode_verify (by decide)

theorem vr_routine_tree : CodeAt verify VR_PC_ver_tree verTreeCode :=
  vr_codeAt codeAt_verTree_verify (by decide)

/-- Witness required by the complete original polymorphic buildTree_spec. -/
theorem sg_tree_layout : BuildTreeLayout sign SG_PC_build_tree SG_PC_run_chain SG_PC_write_sig_node where
  hSeg0 := sg_codeAt buildTreeLayout_sign.hSeg0 (Or.inr (by decide))
  hSeg1 := sg_codeAt buildTreeLayout_sign.hSeg1 (Or.inr (by decide))
  hSeg2 := sg_codeAt buildTreeLayout_sign.hSeg2 (Or.inr (by decide))
  hSeg3 := sg_codeAt buildTreeLayout_sign.hSeg3 (Or.inr (by decide))
  hRunChain := sg_routine_chain
  hWriteSig := sg_routine_write
  hCallRC1 := fun s h => sg_core_steps (buildTreeLayout_sign.hCallRC1 s h)
  hCallRC2 := fun s h => sg_core_steps (buildTreeLayout_sign.hCallRC2 s h)
  hCallRC3 := fun s h => sg_core_steps (buildTreeLayout_sign.hCallRC3 s h)
  hCallWSN1 := fun s h => sg_core_steps (buildTreeLayout_sign.hCallWSN1 s h)
  hCallWSN2 := fun s h => sg_core_steps (buildTreeLayout_sign.hCallWSN2 s h)

end ShrincsGolfCandidate.WctCompact
