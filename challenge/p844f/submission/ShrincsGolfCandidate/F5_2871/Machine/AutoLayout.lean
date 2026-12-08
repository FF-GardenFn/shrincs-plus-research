import ShrincsGolfCandidate.F5_2871.Machine.Images
import ShrincsGolfCandidate.F5_2871.Machine.Rv

/-!
Derived from submission ecd2db1d's file of the same name (Apache 2.0), which is FF-GardenFn's file (submissions
8e750bc8 and c25fe452) ported to the tree of submission ecf9306b.
Changed from submission ecd2db1d: certify the folded table addresses and both 157-word decoder slices.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Images ShrincsGolfCandidate.F5_2871.Machine.Rv

abbrev DATA_BASE : BitVec 64 := 0xfffb50#64
abbrev ADDR_HBUF : BitVec 64 := 0x1000#64
abbrev ADDR_HOUT : BitVec 64 := 0x1040#64
abbrev ADDR_DIG : BitVec 64 := 0x1060#64
abbrev ADDR_CLAIM : BitVec 64 := 0x1080#64
abbrev ADDR_SALT : BitVec 64 := 0x10a0#64
abbrev ADDR_CTRS : BitVec 64 := 0x10c0#64
abbrev ADDR_POS : BitVec 64 := 0x1100#64
abbrev ADDR_UINIT : BitVec 64 := 0x1108#64
abbrev ADDR_EDGES : BitVec 64 := 0x1110#64
abbrev ADDR_OWNERS : BitVec 64 := 0x1170#64
abbrev ADDR_DIGS : BitVec 64 := 0x1200#64
abbrev ADDR_WOTS_DIG : BitVec 64 := 0x1500#64
abbrev ADDR_WBUF : BitVec 64 := 0x1600#64
abbrev ADDR_MIDBUF : BitVec 64 := 0x1800#64
abbrev ADDR_TAIL : BitVec 64 := 0x18c0#64
abbrev ADDR_AUTH0 : BitVec 64 := 0x1a00#64
abbrev ADDR_MSTACK : BitVec 64 := 0x1b00#64
abbrev ADDR_OSTACK : BitVec 64 := 0x1d00#64
abbrev ADDR_NARR : BitVec 64 := 0x2000#64
abbrev ADDR_ROW_A : BitVec 64 := 0x4000#64
abbrev ADDR_ROW_B : BitVec 64 := 0x6000#64
abbrev ADDR_TOP : BitVec 64 := 0x8000#64
abbrev IMAGE_DATA_BASE : BitVec 64 := 0xfec200#64
abbrev DENSE_TABLES_LO : BitVec 64 := 0xfec200#64
abbrev DENSE_TABLES_HI : BitVec 64 := 0xfffa50#64
abbrev STACK_ROOM_LO : BitVec 64 := 0xfffa50#64
abbrev STACK_ROOM_HI : BitVec 64 := 0xfffb50#64
abbrev DENSE_COUNT_BASE_0 : BitVec 64 := 0xfec200#64
abbrev DENSE_SPLIT_BASE_0 : BitVec 64 := 0xfeee70#64
abbrev DENSE_STRIDE_0 : Nat := 32
abbrev DENSE_COUNT_BASE_1 : BitVec 64 := 0xff0500#64
abbrev DENSE_SPLIT_BASE_1 : BitVec 64 := 0xff3208#64
abbrev DENSE_STRIDE_1 : Nat := 32
abbrev DENSE_COUNT_BASE_2 : BitVec 64 := 0xff4b78#64
abbrev DENSE_SPLIT_BASE_2 : BitVec 64 := 0xff81b0#64
abbrev DENSE_STRIDE_2 : Nat := 32
abbrev DENSE_COUNT_BASE_3 : BitVec 64 := 0xff9e80#64
abbrev DENSE_SPLIT_BASE_3 : BitVec 64 := 0xffda80#64
abbrev DENSE_STRIDE_3 : Nat := 32

/-! ### KG labels and function slices -/
abbrev KG_PC_start : BitVec 64 := 0x1000#64
abbrev KG_PC_kg_leaf_loop : BitVec 64 := 0x1008#64
abbrev KG_PC_kg_wbuf_zero : BitVec 64 := 0x1018#64
abbrev KG_PC_kg_wots_loop : BitVec 64 := 0x1040#64
abbrev KG_PC_kg_stack_loop : BitVec 64 := 0x1138#64
abbrev KG_PC_kg_stack_merge : BitVec 64 := 0x1160#64
abbrev KG_PC_kg_leaf_next : BitVec 64 := 0x11c0#64
abbrev KG_PC_hout_nodec : BitVec 64 := 0x11e4#64
abbrev KG_PC_hout_nodem : BitVec 64 := 0x1220#64
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x125c#64
abbrev KG_PC_run_chain_c : BitVec 64 := 0x12ac#64
abbrev KG_PC_run_chain_c_loop : BitVec 64 := 0x12d0#64
abbrev KG_PC_run_chain_c_done : BitVec 64 := 0x1348#64
def KG_CODE_start : List (BitVec 32) := [
  0x00000413#32, 0x10000493#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32,
  0xfe62ece3#32, 0x00c41293#32, 0x31c2e293#32, 0x00001337#32, 0x60030313#32, 0x00533023#32, 0x00000993#32, 0x00000913#32,
  0x000012b7#32, 0x00c41313#32, 0x30536313#32, 0x01891393#32, 0x00736333#32, 0x0062b023#32, 0x0002b423#32, 0x00003303#32,
  0x00803383#32, 0x0062b823#32, 0x0072bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x150000ef#32, 0x00c41693#32, 0x3186e693#32,
  0x01891293#32, 0x0056e6b3#32, 0x00000713#32, 0x02000793#32, 0x00000813#32, 0x04400893#32, 0x1f4000ef#32, 0x00491293#32,
  0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x01f67393#32, 0x03b39393#32, 0x0075e3b3#32, 0x00733423#32,
  0x00565393#32, 0x012393b3#32, 0x0079e9b3#32, 0x00190913#32, 0x01400293#32, 0xf45966e3#32, 0x000012b7#32, 0x60028293#32,
  0x1732bc23#32, 0x00000293#32, 0x00001537#32, 0x60050513#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x100000ef#32, 0x00050a13#32, 0x00058a93#32, 0x00060b13#32, 0x00000b93#32, 0x00040c13#32, 0x001c7293#32, 0x02029263#32,
  0x005b9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x01433023#32, 0x01533423#32, 0x01633823#32, 0x0640006f#32,
  0x005b9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32, 0x000a0793#32,
  0x000a8813#32, 0x000b0893#32, 0x001c5c13#32, 0x001b8b93#32, 0x00cb9513#32, 0x32056513#32, 0x010c1293#32, 0x00556533#32,
  0x00000593#32, 0x0b8000ef#32, 0x078000ef#32, 0x00050a13#32, 0x00058a93#32, 0x00060b13#32, 0x00800293#32, 0xf65beee3#32,
  0x00140413#32, 0xe49462e3#32, 0x03403023#32, 0x03ab1293#32, 0x005ae2b3#32, 0x02503423#32, 0x00100293#32, 0x00000513#32,
  0x00000073#32
]
theorem codeAt_KG_start : CodeAt keygenImage 0x1000#64 KG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 121 = KG_CODE_start := by simp only [keygenImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 121 (keygenImage.code.drop 0)
def CODE_hout_nodec : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x00559593#32, 0x0055d593#32, 0x0102b303#32, 0x0182b383#32,
  0x02300613#32, 0x02c37333#32, 0x02c3f3b3#32, 0x00439393#32, 0x00730333#32, 0x02c37633#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodec : CodeAt keygenImage 0x11e4#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 121).take 15 = CODE_hout_nodec := by simp only [keygenImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (keygenImage.code.drop 121)
def CODE_hout_nodem : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x00659593#32, 0x0065d593#32, 0x0102b303#32, 0x0182b383#32,
  0x02300613#32, 0x02c37333#32, 0x02c3f3b3#32, 0x00439393#32, 0x00730333#32, 0x02c37633#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodem : CodeAt keygenImage 0x1220#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 136).take 15 = CODE_hout_nodem := by simp only [keygenImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (keygenImage.code.drop 136)
def CODE_hash_merge_m : List (BitVec 32) := [
  0x00001337#32, 0x03a71393#32, 0x0076e3b3#32, 0x03a89e13#32, 0x01c86e33#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32,
  0x00733c23#32, 0x02f33023#32, 0x03c33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage 0x125c#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 151).take 20 = CODE_hash_merge_m := by simp only [keygenImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 20 (keygenImage.code.drop 151)
def CODE_run_chain_c : List (BitVec 32) := [
  0x08088e63#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001fb7#32, 0x00efb423#32, 0x020fb023#32, 0x020fb423#32,
  0x020fbc23#32, 0x00f81333#32, 0x00d36333#32, 0x006fb023#32, 0x01cfb823#32, 0x01dfbc23#32, 0x03efb823#32, 0x00000293#32,
  0x000f8513#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x005e9e93#32,
  0x005ede93#32, 0x01063303#32, 0x01863383#32, 0x02300f13#32, 0x03e37333#32, 0x03e3f3b3#32, 0x00439393#32, 0x00730333#32,
  0x03e37f33#32, 0x00180813#32, 0xfff88893#32, 0xf8089ce3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32
]
theorem codeAt_KG_run_chain_c : CodeAt keygenImage 0x12ac#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 171).take 40 = CODE_run_chain_c := by simp only [keygenImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 40 (keygenImage.code.drop 171)

/-! ### SG labels and function slices -/
abbrev SG_PC_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_fts_loop : BitVec 64 := 0x1090#64
abbrev SG_PC_sg_fts_ok : BitVec 64 := 0x10c8#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x1100#64
abbrev SG_PC_hout_nodec : BitVec 64 := 0x110c#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1148#64
abbrev SG_PC_hash_merge_c : BitVec 64 := 0x1184#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x11c4#64
abbrev SG_PC_run_chain_c : BitVec 64 := 0x1214#64
abbrev SG_PC_run_chain_c_loop : BitVec 64 := 0x1238#64
abbrev SG_PC_run_chain_c_done : BitVec 64 := 0x12b0#64
abbrev SG_PC_unrank_shape : BitVec 64 := 0x12b4#64
abbrev SG_PC_unrank_k_loop : BitVec 64 := 0x12e4#64
abbrev SG_PC_unrank_hi_ok : BitVec 64 := 0x12f4#64
abbrev SG_PC_unrank_d_loop : BitVec 64 := 0x12fc#64
abbrev SG_PC_unrank_pick_done : BitVec 64 := 0x131c#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x133c#64
abbrev SG_PC_check_hmsg_fail : BitVec 64 := 0x137c#64
abbrev SG_PC_decode_hmsg : BitVec 64 := 0x1384#64
abbrev SG_PC_dec_edges_loop : BitVec 64 := 0x13ec#64
abbrev SG_PC_dec_gl_hi_loop : BitVec 64 := 0x145c#64
abbrev SG_PC_dec_gl_mid_loop : BitVec 64 := 0x1490#64
abbrev SG_PC_dec_gl_lo_loop : BitVec 64 := 0x14e0#64
abbrev SG_PC_wots_eval_digest : BitVec 64 := 0x1560#64
abbrev SG_PC_sg_entry_shim : BitVec 64 := 0x1564#64
abbrev SG_PC_wed_extract : BitVec 64 := 0x15e8#64
abbrev SG_PC_wed_lo_loop : BitVec 64 := 0x1604#64
abbrev SG_PC_wed_hi_loop : BitVec 64 := 0x1624#64
abbrev SG_PC_wed_fail : BitVec 64 := 0x1660#64
abbrev SG_PC_muladd_u32 : BitVec 64 := 0x166c#64
abbrev SG_PC_muladd_loop : BitVec 64 := 0x1680#64
abbrev SG_PC_bit_put : BitVec 64 := 0x16a8#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x1700#64
abbrev SG_PC_store_le_loop : BitVec 64 := 0x1704#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x171c#64
abbrev SG_PC_ps_mid_zero : BitVec 64 := 0x174c#64
abbrev SG_PC_ps_chain_loop : BitVec 64 := 0x176c#64
abbrev SG_PC_ps_merkle_loop : BitVec 64 := 0x17b8#64
abbrev SG_PC_ps_chk14 : BitVec 64 := 0x17c4#64
abbrev SG_PC_ps_chk24 : BitVec 64 := 0x17d0#64
abbrev SG_PC_ps_chk33 : BitVec 64 := 0x17dc#64
abbrev SG_PC_ps_chk40 : BitVec 64 := 0x17e8#64
abbrev SG_PC_ps_m_uncarried : BitVec 64 := 0x17f8#64
abbrev SG_PC_ps_m_carried : BitVec 64 := 0x1834#64
abbrev SG_PC_ps_m_next : BitVec 64 := 0x1898#64
abbrev SG_PC_ps_mid_copy : BitVec 64 := 0x18bc#64
abbrev SG_PC_ps_tail_zero : BitVec 64 := 0x19c8#64
abbrev SG_PC_ps_q3_pack : BitVec 64 := 0x19ec#64
abbrev SG_PC_ps_q6_grp : BitVec 64 := 0x1a10#64
abbrev SG_PC_ps_q6_pack : BitVec 64 := 0x1a30#64
abbrev SG_PC_ps_tail_store : BitVec 64 := 0x1a70#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x1ab4#64
abbrev SG_PC_bo_chk5 : BitVec 64 := 0x1b24#64
abbrev SG_PC_bo_chk11 : BitVec 64 := 0x1b3c#64
abbrev SG_PC_bo_gl : BitVec 64 := 0x1b58#64
abbrev SG_PC_bo_meta_done : BitVec 64 := 0x1b68#64
abbrev SG_PC_bo_lf_loop : BitVec 64 := 0x1b98#64
abbrev SG_PC_bo_guard_full : BitVec 64 := 0x1cdc#64
abbrev SG_PC_bo_no_guard : BitVec 64 := 0x1ce8#64
abbrev SG_PC_bo_guard_done : BitVec 64 := 0x1cf4#64
abbrev SG_PC_bo_child_zero : BitVec 64 := 0x1d2c#64
abbrev SG_PC_bo_leaf_hash : BitVec 64 := 0x1d38#64
abbrev SG_PC_bo_stack_loop : BitVec 64 := 0x1d6c#64
abbrev SG_PC_bo_edge_full : BitVec 64 := 0x1e78#64
abbrev SG_PC_bo_edge_done : BitVec 64 := 0x1e80#64
abbrev SG_PC_bo_stack_merge : BitVec 64 := 0x1eb8#64
abbrev SG_PC_bo_lf_next : BitVec 64 := 0x1f2c#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x1f80#64
abbrev SG_PC_bs_round_loop : BitVec 64 := 0x1fb0#64
abbrev SG_PC_bs_not_r0 : BitVec 64 := 0x1fbc#64
abbrev SG_PC_bs_ow_loop : BitVec 64 := 0x1fd4#64
abbrev SG_PC_bs_top5_loop : BitVec 64 := 0x2068#64
abbrev SG_PC_bs_top_lvl : BitVec 64 := 0x20c4#64
abbrev SG_PC_bs_top_pair : BitVec 64 := 0x210c#64
abbrev SG_PC_bs_top_done : BitVec 64 := 0x2184#64
abbrev SG_PC_wots_leaf_sign : BitVec 64 := 0x21dc#64
abbrev SG_PC_wl_wbuf_zero : BitVec 64 := 0x224c#64
abbrev SG_PC_wl_loop : BitVec 64 := 0x2284#64
abbrev SG_PC_wl_no_tap : BitVec 64 := 0x2370#64
abbrev SG_PC_wl_store_end : BitVec 64 := 0x2388#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2420#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x245c#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2528#64
abbrev SG_PC_hs_grind_ok : BitVec 64 := 0x2574#64
abbrev SG_PC_hs_tree_loop : BitVec 64 := 0x2590#64
abbrev SG_PC_hs_compute_leaf : BitVec 64 := 0x25b0#64
abbrev SG_PC_hs_have_leaf : BitVec 64 := 0x25d4#64
abbrev SG_PC_hs_stack_loop : BitVec 64 := 0x25dc#64
abbrev SG_PC_hs_auth_store : BitVec 64 := 0x2610#64
abbrev SG_PC_hs_no_auth_tap : BitVec 64 := 0x261c#64
abbrev SG_PC_hs_stack_merge : BitVec 64 := 0x2644#64
abbrev SG_PC_hs_root_ready : BitVec 64 := 0x26ac#64
abbrev SG_PC_hs_tree_next : BitVec 64 := 0x26dc#64
abbrev SG_PC_hs_exit : BitVec 64 := 0x26f4#64
abbrev SG_PC_gc_tb : BitVec 64 := 0x2730#64
abbrev SG_PC_gc_gx : BitVec 64 := 0x27f8#64
abbrev SG_PC_gc_l3 : BitVec 64 := 0x282c#64
abbrev SG_PC_dense_eval : BitVec 64 := 0x2a04#64
abbrev SG_PC_dn_inrange : BitVec 64 := 0x2a70#64
abbrev SG_PC_dn_rank : BitVec 64 := 0x2a8c#64
abbrev SG_PC_dn_bs : BitVec 64 := 0x2ab8#64
abbrev SG_PC_dn_bs_ge : BitVec 64 := 0x2ae0#64
abbrev SG_PC_dn_bs_lt : BitVec 64 := 0x2ae8#64
abbrev SG_PC_dn_bs_done : BitVec 64 := 0x2af0#64
abbrev SG_PC_dn_split : BitVec 64 := 0x2b14#64
abbrev SG_PC_dn_counted : BitVec 64 := 0x2b4c#64
abbrev SG_PC_dn_div : BitVec 64 := 0x2b50#64
abbrev SG_PC_dn_div_next : BitVec 64 := 0x2b6c#64
abbrev SG_PC_dn_fail : BitVec 64 := 0x2bac#64
abbrev SG_PC_dn_half : BitVec 64 := 0x2bb8#64
abbrev SG_PC_dn_pos : BitVec 64 := 0x2bc4#64
abbrev SG_PC_dn_probe : BitVec 64 := 0x2bd4#64
abbrev SG_PC_dn_test : BitVec 64 := 0x2bd8#64
abbrev SG_PC_dn_take : BitVec 64 := 0x2bec#64
abbrev SG_PC_dn_last : BitVec 64 := 0x2c04#64
abbrev SG_PC_dn_bcount : BitVec 64 := 0x2c10#64
abbrev SG_PC_dn_bmirror : BitVec 64 := 0x2c30#64
abbrev SG_PC_dn_pcount : BitVec 64 := 0x2c40#64
abbrev SG_PC_dn_pmirror : BitVec 64 := 0x2c60#64
abbrev SG_PC_dn_pzero : BitVec 64 := 0x2c70#64
def SG_CODE_start : List (BitVec 32) := [
  0x564000ef#32, 0x00200313#32, 0x0062b023#32, 0x0002b423#32, 0x01003303#32, 0x01803383#32, 0x0062b823#32, 0x0072bc23#32,
  0x03003303#32, 0x0262b023#32, 0x03803303#32, 0x0262b423#32, 0x04003303#32, 0x0262b823#32, 0x04803303#32, 0x0262bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x000012b7#32, 0x04028293#32,
  0x0002b403#32, 0x0082b483#32, 0x01f49493#32, 0x01f4d493#32, 0x000012b7#32, 0x00300313#32, 0x0062b023#32, 0x0002b423#32,
  0x00000993#32, 0x02000a37#32, 0x01340933#32, 0x00893333#32, 0x00648ab3#32, 0x01fa9a93#32, 0x01fada93#32, 0x00001537#32,
  0x01253823#32, 0x01553c23#32, 0x00000293#32, 0x04000593#32, 0x06050613#32, 0x00000073#32, 0x740010ef#32, 0x00051863#32,
  0x00198993#32, 0xfd49e2e3#32, 0x0380006f#32, 0x000012b7#32, 0x0a028293#32, 0x0122b023#32, 0x0152b423#32, 0x0002b823#32,
  0x2a4000ef#32, 0x69d000ef#32, 0x338010ef#32, 0x00051a63#32, 0x62c000ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32,
  0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_SG_start : CodeAt signImage 0x1000#64 SG_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 67 = SG_CODE_start := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 67 (signImage.code.drop 0)
theorem codeAt_SG_hout_nodec : CodeAt signImage 0x110c#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 67).take 15 = CODE_hout_nodec := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 67)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x1148#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 82).take 15 = CODE_hout_nodem := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 82)
def CODE_hash_merge_c : List (BitVec 32) := [
  0x00001337#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02e33823#32,
  0x03133c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_SG_hash_merge_c : CodeAt signImage 0x1184#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 97).take 16 = CODE_hash_merge_c := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 16 (signImage.code.drop 97)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x11c4#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 113).take 20 = CODE_hash_merge_m := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 113)
theorem codeAt_SG_run_chain_c : CodeAt signImage 0x1214#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 133).take 40 = CODE_run_chain_c := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 40 (signImage.code.drop 133)
def CODE_unrank_shape : List (BitVec 32) := [
  0x010002b7#32, 0xd7028293#32, 0x00351313#32, 0x006282b3#32, 0x0052c683#32, 0x0062c703#32, 0x0072c303#32, 0x00231313#32,
  0x010007b7#32, 0xd9078793#32, 0x006787b3#32, 0x00000813#32, 0x01028333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32,
  0x00000e13#32, 0x02038263#32, 0x41c70eb3#32, 0x001e9e93#32, 0x01d78eb3#32, 0x000edf03#32, 0x01e5e863#32, 0x41e585b3#32,
  0x001e0e13#32, 0xfe7e62e3#32, 0x00381e93#32, 0x01d60eb3#32, 0x01ceb023#32, 0x41c70733#32, 0x02478793#32, 0x00180813#32,
  0xfad868e3#32, 0x00008067#32
]
theorem codeAt_SG_unrank_shape : CodeAt signImage 0x12b4#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 173).take 34 = CODE_unrank_shape := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 34 (signImage.code.drop 173)
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x06028293#32, 0x01000337#32, 0xd5030313#32, 0x0002b383#32, 0x0253d393#32, 0x4b900e13#32, 0x03c3f263#32,
  0x0102b383#32, 0x00033e03#32, 0x01c3fc63#32, 0x0182b383#32, 0x01033e03#32, 0x01c3f663#32, 0x00100513#32, 0x00008067#32,
  0x00000513#32, 0x00008067#32
]
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x133c#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 207).take 18 = CODE_check_hmsg := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 207)
def CODE_decode_hmsg : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x000012b7#32,
  0x06028293#32, 0x0002b303#32, 0x01b31313#32, 0x01b35313#32, 0x000013b7#32, 0x10038393#32, 0x0063b023#32, 0x0082b303#32,
  0x02f35e13#32, 0x01fe7e13#32, 0x01c3b423#32, 0x00001eb7#32, 0x110e8e93#32, 0x00001f37#32, 0x170f0f13#32, 0x01cf3023#32,
  0x00000f93#32, 0x00b00513#32, 0x00f37593#32, 0x003f9613#32, 0x00ce86b3#32, 0x00b6b023#32, 0x00fe7e13#32, 0x004e1e13#32,
  0x00be6e33#32, 0x00cf06b3#32, 0x01c6b423#32, 0x00435313#32, 0x001f8f93#32, 0xfcafeae3#32, 0x00737593#32, 0x04bebc23#32,
  0x01000337#32, 0xd5030313#32, 0x0102b403#32, 0x00833383#32, 0x02747433#32, 0x17700393#32, 0x027475b3#32, 0x02745433#32,
  0x00000513#32, 0x00001637#32, 0x20060613#32, 0xe65ff0ef#32, 0x00100493#32, 0x00500913#32, 0x0f000393#32, 0x027475b3#32,
  0x02745433#32, 0x00100513#32, 0x00649613#32, 0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xe39ff0ef#32, 0x00148493#32,
  0xfd24ece3#32, 0x00600493#32, 0x00700913#32, 0x0f000393#32, 0x027475b3#32, 0x02745433#32, 0x00100513#32, 0x00649613#32,
  0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xe05ff0ef#32, 0x00148493#32, 0xfd24ece3#32, 0x000012b7#32, 0x06028293#32,
  0x01000337#32, 0xd5030313#32, 0x0182b403#32, 0x01833383#32, 0x02747433#32, 0x00700493#32, 0x00b00913#32, 0x0f000393#32,
  0x027475b3#32, 0x02745433#32, 0x00100513#32, 0x00649613#32, 0x00001e37#32, 0x200e0e13#32, 0x01c60633#32, 0xdb5ff0ef#32,
  0x00148493#32, 0xfd24ece3#32, 0x4c200393#32, 0x027475b3#32, 0x02745433#32, 0x00200513#32, 0x00001637#32, 0x34060613#32,
  0xd91ff0ef#32, 0x1fe00393#32, 0x027475b3#32, 0x00300513#32, 0x00001637#32, 0x4c060613#32, 0xd79ff0ef#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_decode_hmsg : CodeAt signImage 0x1384#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 225).take 119 = CODE_decode_hmsg := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 119 (signImage.code.drop 225)
def SG_CODE_wots_eval_digest : List (BitVec 32) := [
  0x4a40106f#32, 0x01000137#32, 0xb5010113#32, 0x1c40106f#32, 0x006e9e93#32, 0x006ede93#32, 0x0102b303#32, 0x0182b383#32,
  0x02300f13#32, 0x03e37333#32, 0x03e3f3b3#32, 0x00439393#32, 0x00730333#32, 0x03e37333#32, 0x03a31313#32, 0x006eeeb3#32,
  0x010002b7#32, 0xb5028293#32, 0x00751313#32, 0x006282b3#32, 0x0302b303#32, 0x026e5f33#32, 0x026e7e33#32, 0x0402b383#32,
  0x0a7f7063#32, 0x0382b303#32, 0x026edfb3#32, 0x026efeb3#32, 0x0482b683#32, 0x08dff663#32, 0x03f38733#32, 0x01e70733#32,
  0x00058463#32, 0x06c71e63#32, 0x0182b783#32, 0x0202b803#32, 0x0282b883#32, 0x00001f37#32, 0x500f0f13#32, 0x00000f93#32,
  0x00000693#32, 0x02fe7333#32, 0x02fe5e33#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff06e4e3#32,
  0x00000693#32, 0x02fef333#32, 0x02fedeb3#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff16e4e3#32,
  0x0502b303#32, 0x01f36e63#32, 0x41f303b3#32, 0x00f3fa63#32, 0x007f3023#32, 0x00100513#32, 0x00070593#32, 0x00008067#32,
  0x00000513#32, 0x00000593#32, 0x00008067#32
]
theorem codeAt_SG_wots_eval_digest : CodeAt signImage 0x1560#64 SG_CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 344).take 67 = SG_CODE_wots_eval_digest := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 67 (signImage.code.drop 344)
def SG_CODE_sg_entry_shim : List (BitVec 32) := [
  0x01000137#32, 0xb5010113#32, 0x1c40106f#32
]
theorem codeAt_SG_sg_entry_shim : CodeAt signImage 0x1564#64 SG_CODE_sg_entry_shim := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 345).take 3 = SG_CODE_sg_entry_shim := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 3 (signImage.code.drop 345)
def SG_CODE_muladd_u32 : List (BitVec 32) := [
  0x000022b7#32, 0x8c028293#32, 0x00002337#32, 0x9e030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0eb3#32, 0x007e8eb3#32,
  0x020e9f13#32, 0x020f5f13#32, 0x020ed393#32, 0x01e2b023#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_u32 : CodeAt signImage 0x166c#64 SG_CODE_muladd_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 411).take 15 = SG_CODE_muladd_u32 := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 411)
def SG_CODE_bit_put : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x00659e33#32, 0x0003ce83#32, 0x01ceeeb3#32,
  0x01d38023#32, 0x008e5e13#32, 0x0013ce83#32, 0x01ceeeb3#32, 0x01d380a3#32, 0x008e5e13#32, 0x0023ce83#32, 0x01ceeeb3#32,
  0x01d38123#32, 0x008e5e13#32, 0x0033ce83#32, 0x01ceeeb3#32, 0x01d381a3#32, 0x00008067#32
]
theorem codeAt_SG_bit_put : CodeAt signImage 0x16a8#64 SG_CODE_bit_put := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 426).take 22 = SG_CODE_bit_put := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 22 (signImage.code.drop 426)
def SG_CODE_store_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00550333#32, 0x00b30023#32, 0x0085d593#32, 0x00128293#32, 0xfec2e8e3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x1700#64 SG_CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 448).take 7 = SG_CODE_store_le_bytes := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 7 (signImage.code.drop 448)
def SG_CODE_pack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x88030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x05000413#32,
  0x000024b7#32, 0x00000913#32, 0x08800993#32, 0x00000a13#32, 0x00040513#32, 0x0004b583#32, 0x00800613#32, 0xf89ff0ef#32,
  0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00700613#32, 0xf75ff0ef#32, 0x000a0513#32, 0x038ad593#32, 0xf11ff0ef#32,
  0x00f40413#32, 0x02048493#32, 0x003a0a13#32, 0x00190913#32, 0xfd3960e3#32, 0x00000913#32, 0x02900993#32, 0x00400293#32,
  0x00f00a93#32, 0x06590a63#32, 0x00e00293#32, 0x00f00a93#32, 0x06590463#32, 0x01800293#32, 0x00f00a93#32, 0x04590e63#32,
  0x02100293#32, 0x00f00a93#32, 0x04590863#32, 0x02800293#32, 0x01000a93#32, 0x04590263#32, 0x00000a93#32, 0x00040513#32,
  0x0004b583#32, 0x00800613#32, 0xefdff0ef#32, 0x00840513#32, 0x0084ba83#32, 0x000a8593#32, 0x00600613#32, 0xee9ff0ef#32,
  0x000a0513#32, 0x030ad593#32, 0xe85ff0ef#32, 0x00e40413#32, 0x00aa0a13#32, 0x0680006f#32, 0x0004b303#32, 0x0084b383#32,
  0x04000e13#32, 0x415e0e33#32, 0x01535eb3#32, 0x01c39f33#32, 0x01eeeeb3#32, 0x0153dfb3#32, 0x03f13c23#32, 0x00040513#32,
  0x000e8593#32, 0x00800613#32, 0xe9dff0ef#32, 0x00840513#32, 0x03813583#32, 0x00400613#32, 0xe8dff0ef#32, 0x000a0513#32,
  0x03813583#32, 0x0205d593#32, 0xe25ff0ef#32, 0x00c40413#32, 0x01a00293#32, 0x415282b3#32, 0x005a0a33#32, 0x02048493#32,
  0x00190913#32, 0xf1396ce3#32, 0x000022b7#32, 0x80028293#32, 0x00001337#32, 0xa7c30313#32, 0x00000393#32, 0x06400e13#32,
  0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32, 0x00138393#32, 0xffc3e6e3#32, 0x0642c303#32, 0x0652c383#32,
  0x00839393#32, 0x00736333#32, 0x0662c383#32, 0x01039393#32, 0x007362b3#32, 0x00001337#32, 0x0a030313#32, 0x00033383#32,
  0x00833e03#32, 0x01033e83#32, 0x00001337#32, 0x0c030313#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x01833683#32,
  0x01639f13#32, 0x005f6f33#32, 0x02a3df93#32, 0x016e1713#32, 0x00efefb3#32, 0x03751713#32, 0x00efefb3#32, 0x00955713#32,
  0x00e59793#32, 0x00f76733#32, 0x02561793#32, 0x00f76733#32, 0x03c69793#32, 0x00f76733#32, 0x0046d793#32, 0x00000013#32,
  0x00000013#32, 0x000022b7#32, 0x8c028293#32, 0x020f1313#32, 0x02035313#32, 0x0062b023#32, 0x020f5313#32, 0x0062b423#32,
  0x020f9313#32, 0x02035313#32, 0x0062b823#32, 0x020fd313#32, 0x0062bc23#32, 0x02071313#32, 0x02035313#32, 0x0262b023#32,
  0x02075313#32, 0x0262b423#32, 0x02079313#32, 0x02035313#32, 0x0262b823#32, 0x0207d313#32, 0x0262bc23#32, 0x00002337#32,
  0x90030313#32, 0x000023b7#32, 0x9e038393#32, 0x00033023#32, 0x00830313#32, 0xfe736ce3#32, 0x00000593#32, 0x000032b7#32,
  0x60028293#32, 0x00003337#32, 0x5c030313#32, 0x02300393#32, 0x027585b3#32, 0x0102be03#32, 0x01c585b3#32, 0xfe028293#32,
  0xfe62f8e3#32, 0x0000a537#32, 0x77b50513#32, 0xc65ff0ef#32, 0x01c00413#32, 0x00600293#32, 0x02540333#32, 0x00531393#32,
  0x00002e37#32, 0x007e0333#32, 0x0a030293#32, 0x00000593#32, 0x02300393#32, 0x027585b3#32, 0x0102be03#32, 0x01c585b3#32,
  0xfe028293#32, 0xfe62f8e3#32, 0x6d91b537#32, 0x51950513#32, 0xc21ff0ef#32, 0xfff40413#32, 0xfa045ee3#32, 0x00001437#32,
  0xae040413#32, 0x000024b7#32, 0x8c048493#32, 0x00000913#32, 0x02400993#32, 0x00040513#32, 0x0004b583#32, 0x00400613#32,
  0xc85ff0ef#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x171c#64 SG_CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 455).take 230 = SG_CODE_pack_sig := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 230 (signImage.code.drop 455)
def SG_CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0x00068993#32, 0x000012b7#32, 0x10028293#32, 0x0002ba03#32, 0x00400a93#32, 0x00100b13#32, 0x00000293#32,
  0x00041863#32, 0x00000b13#32, 0x00000313#32, 0x0480006f#32, 0x00500393#32, 0x00741a63#32, 0x00200b13#32, 0x00100293#32,
  0x01500313#32, 0x0300006f#32, 0x00b00393#32, 0x00741c63#32, 0x00300a93#32, 0x00300b13#32, 0x00100293#32, 0x02e00313#32,
  0x0140006f#32, 0x00241313#32, 0x00500393#32, 0x00746463#32, 0x00130313#32, 0x06513423#32, 0x06613823#32, 0x00341393#32,
  0x00001e37#32, 0x110e0e13#32, 0x007e0e33#32, 0x000e3e03#32, 0x07c13c23#32, 0x00100393#32, 0x015393b3#32, 0x08713023#32,
  0x00000b93#32, 0x06813283#32, 0x14028663#32, 0x000012b7#32, 0x00841313#32, 0x00136313#32, 0x00c49393#32, 0x00736333#32,
  0x014b9393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32,
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0xd10ff0ef#32, 0x010002b7#32, 0xd7028293#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32,
  0x0002c383#32, 0x00841693#32, 0x0046e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014b9293#32, 0x0056e6b3#32, 0x000a0713#32,
  0x01800793#32, 0x00000813#32, 0x0a098063#32, 0x07813283#32, 0x085b9c63#32, 0x00641293#32, 0x003a9313#32, 0x006282b3#32,
  0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002be03#32, 0x41c388b3#32, 0x08d13423#32, 0xda8ff0ef#32, 0x07013283#32,
  0xfff28293#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x010002b7#32,
  0xd7028293#32, 0x003b1313#32, 0x006282b3#32, 0x015282b3#32, 0x0002c383#32, 0x00641293#32, 0x003a9313#32, 0x006282b3#32,
  0x00001337#32, 0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01800793#32,
  0xd40ff0ef#32, 0x01c0006f#32, 0x00038893#32, 0xd34ff0ef#32, 0x0100006f#32, 0x00000513#32, 0x00000593#32, 0x00000613#32,
  0x00060713#32, 0x00058693#32, 0x00050613#32, 0x00b00293#32, 0x02540463#32, 0x00f4f293#32, 0x00429293#32, 0x017282b3#32,
  0x00529293#32, 0x005902b3#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x0100006f#32, 0x00000793#32, 0x00000813#32,
  0x00000893#32, 0x00841513#32, 0x00856513#32, 0x00c49293#32, 0x00556533#32, 0x014b9293#32, 0x00556533#32, 0x000a0593#32,
  0xc30ff0ef#32, 0xbb4ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x00000d93#32, 0xfffa8f13#32, 0x41bf0f33#32,
  0x01bbdfb3#32, 0x010002b7#32, 0xd7028293#32, 0x003b1313#32, 0x006282b3#32, 0x01e282b3#32, 0x0002c383#32, 0x00841693#32,
  0x00c6e693#32, 0x00c49293#32, 0x0056e6b3#32, 0x014f1293#32, 0x0056e6b3#32, 0x017f9293#32, 0x0056e6b3#32, 0x000c0513#32,
  0x000c8593#32, 0x000d0613#32, 0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0x0a098863#32, 0x07813283#32, 0x01b2d2b3#32,
  0x0012c293#32, 0x0a5f9063#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32, 0x20030313#32, 0x006282b3#32,
  0x0002be03#32, 0x41c388b3#32, 0x08d13423#32, 0xc14ff0ef#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x07013283#32, 0x01e282b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x010002b7#32, 0xd7028293#32,
  0x003b1313#32, 0x006282b3#32, 0x01e282b3#32, 0x0002c383#32, 0x00641293#32, 0x003f1313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x08813683#32, 0x000a0713#32, 0x01c00793#32, 0xba4ff0ef#32,
  0x00c0006f#32, 0x00038893#32, 0xb98ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x01bbdfb3#32, 0x001ff293#32,
  0x02029263#32, 0x005d9293#32, 0x00002337#32, 0xd0030313#32, 0x00530333#32, 0x01833023#32, 0x01933423#32, 0x01a33823#32,
  0x0780006f#32, 0x005d9293#32, 0x00002337#32, 0xd0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000c0793#32, 0x000c8813#32, 0x000d0893#32, 0xfffa8f13#32, 0x41bf0f33#32, 0x001fdf93#32, 0x00841513#32, 0x01056513#32,
  0x00c49293#32, 0x00556533#32, 0x014f1293#32, 0x00556533#32, 0x017f9293#32, 0x00556533#32, 0x000a0593#32, 0xa74ff0ef#32,
  0x9f8ff0ef#32, 0x00050c13#32, 0x00058c93#32, 0x00060d13#32, 0x001d8d93#32, 0xe55de2e3#32, 0x001b8b93#32, 0x08013283#32,
  0xc65be2e3#32, 0x000c0513#32, 0x000c8593#32, 0x000d0613#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32,
  0x06013d83#32, 0x09010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x1ab4#64 SG_CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 685).take 307 = SG_CODE_bgs_build_owner := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 307 (signImage.code.drop 685)
def SG_CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x00b00413#32, 0x000044b7#32, 0x00006937#32, 0x10000a13#32, 0x00041463#32, 0x02000a13#32, 0x00341293#32,
  0x00001337#32, 0x17030313#32, 0x00530333#32, 0x00033a83#32, 0x00000993#32, 0x00040513#32, 0x00098593#32, 0x00090613#32,
  0x415986b3#32, 0x0016b693#32, 0xacdff0ef#32, 0x00599293#32, 0x005482b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00198993#32, 0xfd49e8e3#32, 0x00048293#32, 0x00090493#32, 0x00028913#32, 0xfff40413#32, 0xf8045ce3#32, 0x000012b7#32,
  0x10028293#32, 0x0002bb03#32, 0x000012b7#32, 0x10828293#32, 0x0002ba83#32, 0x001ac293#32, 0x00529293#32, 0x005902b3#32,
  0x00003337#32, 0x0e030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32,
  0x00000993#32, 0x01000a13#32, 0x00699293#32, 0x005902b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32,
  0x0282b803#32, 0x0302b883#32, 0x00c99513#32, 0x51456513#32, 0x000b0593#32, 0x8f0ff0ef#32, 0x8b0ff0ef#32, 0x00599293#32,
  0x00008337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xfb49e8e3#32, 0x00000413#32,
  0x01000a13#32, 0x00140293#32, 0x005ad333#32, 0x00134313#32, 0x00531313#32, 0x000083b7#32, 0x00638333#32, 0x08840393#32,
  0x00539393#32, 0x00002e37#32, 0x007e03b3#32, 0x00033e03#32, 0x01c3b023#32, 0x00833e03#32, 0x01c3b423#32, 0x01033e03#32,
  0x01c3b823#32, 0x001a5a13#32, 0x00000993#32, 0x00699293#32, 0x00008337#32, 0x005302b3#32, 0x0002b603#32, 0x0082b683#32,
  0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00300293#32, 0x408282b3#32, 0x00829513#32, 0x01456513#32,
  0x00c99313#32, 0x00656533#32, 0x000b0593#32, 0x878ff0ef#32, 0x00300293#32, 0x02540863#32, 0xff1fe0ef#32, 0x00599293#32,
  0x00008337#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x00198993#32, 0xf949eae3#32, 0x00140413#32,
  0xf45ff06f#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32,
  0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x1f80#64 SG_CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 992).take 151 = SG_CODE_bgs_sign := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 151 (signImage.code.drop 992)
def SG_CODE_wots_leaf_sign : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32,
  0x010002b7#32, 0xb5028293#32, 0x00741313#32, 0x006282b3#32, 0x0102ba03#32, 0x0182ba83#32, 0xfffa8a93#32, 0x0702bb03#32,
  0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32,
  0x01c2e293#32, 0x00c49313#32, 0x0062e2b3#32, 0x01891313#32, 0x0062e2b3#32, 0x00001337#32, 0x60030313#32, 0x00533023#32,
  0x00000c13#32, 0x00000b93#32, 0x000012b7#32, 0x00841313#32, 0x00536313#32, 0x00c49393#32, 0x00736333#32, 0x018b9393#32,
  0x00736333#32, 0x0062b023#32, 0x0122b423#32, 0x00003303#32, 0x00803383#32, 0x0062b823#32, 0x0072bc23#32, 0x0202b023#32,
  0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32,
  0x00000073#32, 0xe2dfe0ef#32, 0x00841c93#32, 0x018cec93#32, 0x00c49293#32, 0x005cecb3#32, 0x018b9293#32, 0x005cecb3#32,
  0x06098a63#32, 0x003b9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033883#32, 0x000c8693#32, 0x00090713#32,
  0x02000793#32, 0x00000813#32, 0xef1fe0ef#32, 0x017b02b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00a33023#32,
  0x00b33423#32, 0x00c33823#32, 0x003b9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033803#32, 0x410a88b3#32,
  0x000c8693#32, 0x00090713#32, 0x02000793#32, 0xeadfe0ef#32, 0x01c0006f#32, 0x000c8693#32, 0x00090713#32, 0x02000793#32,
  0x00000813#32, 0x000a8893#32, 0xe91fe0ef#32, 0x004b9293#32, 0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32,
  0x01f67393#32, 0x03b39393#32, 0x0075e3b3#32, 0x00733423#32, 0x00565393#32, 0x017393b3#32, 0x007c6c33#32, 0x001b8b93#32,
  0xed4be4e3#32, 0x000012b7#32, 0x60028293#32, 0x1782bc23#32, 0x00000293#32, 0x00001537#32, 0x60050513#32, 0x18000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0xd61fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32,
  0x00008067#32
]
theorem codeAt_SG_wots_leaf_sign : CodeAt signImage 0x21dc#64 SG_CODE_wots_leaf_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1143).take 145 = SG_CODE_wots_leaf_sign := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 145 (signImage.code.drop 1143)
def SG_CODE_ht_sign : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00000413#32, 0x010004b7#32,
  0xb5048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32, 0x0604b283#32, 0x00001337#32, 0x10030313#32, 0x00033383#32,
  0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32, 0x00040513#32,
  0x00194593#32, 0x00098613#32, 0x00000693#32, 0xd31ff0ef#32, 0x000022b7#32, 0xa0028293#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x0584b303#32, 0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32,
  0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32, 0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32,
  0x01833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32,
  0x00000a13#32, 0x0684ba83#32, 0x000012b7#32, 0x018a1313#32, 0x006be333#32, 0x0062b023#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00100593#32, 0x000b0613#32, 0x804ff0ef#32,
  0x00051a63#32, 0x001a0a13#32, 0xfd5a60e3#32, 0x00100513#32, 0x1840006f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32,
  0x00530333#32, 0x01433023#32, 0x00000a13#32, 0x0084ba83#32, 0x00194293#32, 0x005a1e63#32, 0x000022b7#32, 0xa0028293#32,
  0x0002bb03#32, 0x0082bb83#32, 0x0102bc03#32, 0x0280006f#32, 0x00040513#32, 0x000a0593#32, 0x00098613#32, 0x412a06b3#32,
  0x0016b693#32, 0xc19ff0ef#32, 0x00050b13#32, 0x00058b93#32, 0x00060c13#32, 0x00000c93#32, 0x000a0d13#32, 0x019952b3#32,
  0x0012c293#32, 0x025d1c63#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x000b0e13#32,
  0x000c9863#32, 0x0584be83#32, 0x01de5e33#32, 0x01de1e33#32, 0x01c33023#32, 0x01733423#32, 0x01833823#32, 0x001d7293#32,
  0x02029263#32, 0x005c9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x01633023#32, 0x01733423#32, 0x01833823#32,
  0x09c0006f#32, 0x005c9293#32, 0x00002337#32, 0xb0030313#32, 0x00530333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32,
  0x000b0793#32, 0x000b8813#32, 0x000c0893#32, 0x001d5d13#32, 0x001c8c93#32, 0x00841513#32, 0x02056513#32, 0x00cc9293#32,
  0x00556533#32, 0x010d1293#32, 0x00556533#32, 0x00098593#32, 0xb35fe0ef#32, 0x01bc8c63#32, 0xab1fe0ef#32, 0x00050b13#32,
  0x00058b93#32, 0x00060c13#32, 0xf35ff06f#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x001a0a13#32,
  0xeb5a68e3#32, 0x00140413#32, 0x00300293#32, 0xd65468e3#32, 0x13c000ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32,
  0x05813d03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2420#64 SG_CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1288).take 196 = SG_CODE_ht_sign := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 196 (signImage.code.drop 1288)
def SG_CODE_gc_tb : List (BitVec 32) := [
  0xf8010113#32, 0x00000413#32, 0x000204b7#32, 0x00022937#32, 0x00300513#32, 0x00040593#32, 0x00000613#32, 0x00000693#32,
  0xa8dff0ef#32, 0x00541293#32, 0x012282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00140413#32, 0x10000293#32,
  0xfc5468e3#32, 0x08000993#32, 0x00100a13#32, 0x00000a93#32, 0x01598b33#32, 0x006b1293#32, 0x009282b3#32, 0x0002b603#32,
  0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00ca1513#32, 0x32056513#32, 0x010a9313#32,
  0x00656533#32, 0x00000593#32, 0xa0dfe0ef#32, 0x98dfe0ef#32, 0x005b1293#32, 0x009282b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001a8a93#32, 0xfb3ae4e3#32, 0x0019d993#32, 0x001a0a13#32, 0x00200293#32, 0xf859fae3#32, 0x08010113#32,
  0x000012b7#32, 0x811fe06f#32
]
theorem codeAt_SG_gc_tb : CodeAt signImage 0x2730#64 SG_CODE_gc_tb := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1484).take 50 = SG_CODE_gc_tb := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 50 (signImage.code.drop 1484)
def SG_CODE_gc_gx : List (BitVec 32) := [
  0x000012b7#32, 0x0602b383#32, 0x0243de13#32, 0x001e7e13#32, 0x005e1e13#32, 0x00020eb7#32, 0x060e8e93#32, 0x41ce8e33#32,
  0x000e3e03#32, 0x030e1e13#32, 0x01c3c3b3#32, 0x0672b023#32, 0xb15fe06f#32
]
theorem codeAt_SG_gc_gx : CodeAt signImage 0x27f8#64 SG_CODE_gc_gx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1534).take 13 = SG_CODE_gc_gx := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 1534)
def SG_CODE_gc_l3 : List (BitVec 32) := [
  0x010004b7#32, 0xb5048493#32, 0x00741293#32, 0x005484b3#32, 0x0004bd83#32, 0x0604b283#32, 0x00001337#32, 0x10030313#32,
  0x00033383#32, 0x0053de33#32, 0x00100e93#32, 0x01be9eb3#32, 0xfffe8e93#32, 0x01de7933#32, 0x01b282b3#32, 0x0053d9b3#32,
  0x00040513#32, 0x00194593#32, 0x00098613#32, 0x00000693#32, 0x00559293#32, 0x00022337#32, 0x006282b3#32, 0x0002b503#32,
  0x0082b583#32, 0x0102b603#32, 0x000022b7#32, 0xa0028293#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x0584b303#32,
  0x00100393#32, 0x006393b3#32, 0xfff38393#32, 0x00757b33#32, 0x000012b7#32, 0x0132b423#32, 0x00001337#32, 0x08030313#32,
  0x00033383#32, 0x0072b823#32, 0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00841b93#32, 0x024beb93#32, 0x00c91293#32, 0x005bebb3#32, 0x00000a13#32, 0x0684ba83#32,
  0x000012b7#32, 0x018a1313#32, 0x006be333#32, 0x0062b023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00100593#32, 0x000b0613#32, 0xc21fe0ef#32, 0x00051a63#32, 0x001a0a13#32,
  0xfd5a60e3#32, 0x00100513#32, 0xda1ff06f#32, 0x00341293#32, 0x00001337#32, 0x0c030313#32, 0x00530333#32, 0x01433023#32,
  0x00000a13#32, 0x00040513#32, 0x00090593#32, 0x00098613#32, 0x00100693#32, 0x85dff0ef#32, 0x00000c93#32, 0x10000c13#32,
  0x019952b3#32, 0x0012c293#32, 0x018282b3#32, 0x00529293#32, 0x00020337#32, 0x006282b3#32, 0x0002be03#32, 0x0082be83#32,
  0x0102bf03#32, 0x000c9863#32, 0x0584bf83#32, 0x01fe5e33#32, 0x01fe1e33#32, 0x00700f93#32, 0x01fc9663#32, 0x010e5e13#32,
  0x010e1e13#32, 0x0784b303#32, 0x01930333#32, 0x00531313#32, 0x000023b7#32, 0x00730333#32, 0x01c33023#32, 0x01d33423#32,
  0x01e33823#32, 0x001c5c13#32, 0x001c8c93#32, 0xf9bceae3#32, 0x00000513#32, 0xcf5ff06f#32
]
theorem codeAt_SG_gc_l3 : CodeAt signImage 0x282c#64 SG_CODE_gc_l3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1547).take 118 = SG_CODE_gc_l3 := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 118 (signImage.code.drop 1547)
def CODE_dense_eval : List (BitVec 32) := [
  0x000012b7#32, 0x0402be03#32, 0x0482be83#32, 0x006e9e93#32, 0x006ede93#32, 0x0502b303#32, 0x0582b383#32, 0x02300f13#32,
  0x03e37333#32, 0x03e3f3b3#32, 0x00439393#32, 0x00730333#32, 0x03e37333#32, 0x03a31313#32, 0x006eeeb3#32, 0x001e3313#32,
  0xfffe0e13#32, 0x406e8eb3#32, 0x010002b7#32, 0xb5028293#32, 0x00751313#32, 0x006282b3#32, 0x0282b303#32, 0x006ee863#32,
  0x146e9463#32, 0x0202b383#32, 0x147e7063#32, 0x0582bf03#32, 0x00100f93#32, 0x01ef9fb3#32, 0xffff8f93#32, 0x01fe7fb3#32,
  0x00058463#32, 0x12cf9263#32, 0x000f8593#32, 0x01ee5e33#32, 0x04000313#32, 0x41e30333#32, 0x006e93b3#32, 0x007e6e33#32,
  0x01eedeb3#32, 0x0382b683#32, 0x04c2e783#32, 0x00000713#32, 0xfff78793#32, 0x02f77c63#32, 0x00f70333#32, 0x00135313#32,
  0x00431393#32, 0x007683b3#32, 0x0083bf03#32, 0x01eeec63#32, 0x01ee9663#32, 0x0003bf03#32, 0x01ee6663#32, 0x00130713#32,
  0xfd5ff06f#32, 0x00030793#32, 0xfcdff06f#32, 0x02070263#32, 0x00471393#32, 0x007683b3#32, 0xff03bf03#32, 0xff83bf83#32,
  0x01ee3333#32, 0x41ee0e33#32, 0x41fe8eb3#32, 0x406e8eb3#32, 0x0482e303#32, 0x00670733#32, 0x0502b803#32, 0x40e80833#32,
  0x0102b883#32, 0x0018d793#32, 0x40f888b3#32, 0x0402b383#32, 0x0302b283#32, 0x02788333#32, 0x00628333#32, 0x00381f13#32,
  0x01e30333#32, 0x0c80006f#32, 0x04000313#32, 0x03fe5f93#32, 0x001e1e13#32, 0x001e9e93#32, 0x01feeeb3#32, 0x01eee663#32,
  0x41ee8eb3#32, 0x001e6e13#32, 0xfff30313#32, 0xfe0310e3#32, 0x02089513#32, 0x01056533#32, 0x000e8813#32, 0x000e0693#32,
  0x000018b7#32, 0x50088893#32, 0x02c00e6f#32, 0x00080693#32, 0x02051713#32, 0x02075713#32, 0x02055793#32, 0x01800e6f#32,
  0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00000593#32, 0x00008067#32, 0xfff78793#32, 0x02778333#32, 0x00628333#32,
  0x04078063#32, 0x00371e93#32, 0x01d30eb3#32, 0x00000f13#32, 0x06c0006f#32, 0x01f6ea63#32, 0x41f686b3#32, 0x001f0f13#32,
  0xff8e8e93#32, 0xfedff06f#32, 0x01e8b023#32, 0x00888893#32, 0x41e70733#32, 0x40730333#32, 0xfff78793#32, 0xfc5ff06f#32,
  0x00e8b023#32, 0x00888893#32, 0x000e0067#32, 0x00381f93#32, 0x41f30fb3#32, 0xfe8fbf03#32, 0x006f6a63#32, 0xff0fbf03#32,
  0x006f0f33#32, 0x000f3f03#32, 0xf21ff06f#32, 0xff8fbf03#32, 0x406f0f33#32, 0x000f3f03#32, 0xf11ff06f#32, 0xfe033f83#32,
  0x03dfe663#32, 0xfe833f83#32, 0x01dfea63#32, 0xff033f83#32, 0x01df8fb3#32, 0x000fbf83#32, 0xf7dff06f#32, 0xff833f83#32,
  0x41df8fb3#32, 0x000fbf83#32, 0xf6dff06f#32, 0x00000f93#32, 0xf65ff06f#32
]
theorem codeAt_SG_dense_eval : CodeAt signImage 0x2a04#64 CODE_dense_eval := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1665).take 157 = CODE_dense_eval := by simp only [signImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 157 (signImage.code.drop 1665)

/-! ### VF labels and function slices -/
abbrev VF_PC_start : BitVec 64 := 0x1000#64
abbrev VF_PC_ver_fail : BitVec 64 := 0x1094#64
abbrev VF_PC_hout_nodec : BitVec 64 := 0x10a0#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x10dc#64
abbrev VF_PC_hash_merge_c : BitVec 64 := 0x1118#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x1158#64
abbrev VF_PC_run_chain_c : BitVec 64 := 0x11a8#64
abbrev VF_PC_run_chain_c_loop : BitVec 64 := 0x11cc#64
abbrev VF_PC_run_chain_c_done : BitVec 64 := 0x1244#64
abbrev VF_PC_unrank_shape : BitVec 64 := 0x1248#64
abbrev VF_PC_unrank_k_loop : BitVec 64 := 0x1278#64
abbrev VF_PC_unrank_hi_ok : BitVec 64 := 0x1288#64
abbrev VF_PC_unrank_d_loop : BitVec 64 := 0x1290#64
abbrev VF_PC_unrank_pick_done : BitVec 64 := 0x12b0#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x12d0#64
abbrev VF_PC_check_hmsg_fail : BitVec 64 := 0x1310#64
abbrev VF_PC_decode_hmsg : BitVec 64 := 0x1318#64
abbrev VF_PC_dec_edges_loop : BitVec 64 := 0x1380#64
abbrev VF_PC_dec_gl_hi_loop : BitVec 64 := 0x13f0#64
abbrev VF_PC_dec_gl_mid_loop : BitVec 64 := 0x1424#64
abbrev VF_PC_dec_gl_lo_loop : BitVec 64 := 0x1474#64
abbrev VF_PC_wots_eval_digest : BitVec 64 := 0x14f4#64
abbrev VF_PC_vf_entry_shim : BitVec 64 := 0x14f8#64
abbrev VF_PC_wed_extract : BitVec 64 := 0x157c#64
abbrev VF_PC_wed_lo_loop : BitVec 64 := 0x1598#64
abbrev VF_PC_wed_hi_loop : BitVec 64 := 0x15b8#64
abbrev VF_PC_wed_fail : BitVec 64 := 0x15f4#64
abbrev VF_PC_divmod_u32 : BitVec 64 := 0x1600#64
abbrev VF_PC_divmod_loop : BitVec 64 := 0x1614#64
abbrev VF_PC_bit_get : BitVec 64 := 0x163c#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x1690#64
abbrev VF_PC_load_le_loop : BitVec 64 := 0x16a0#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x16c0#64
abbrev VF_PC_us_tail_load : BitVec 64 := 0x16f8#64
abbrev VF_PC_us_q6_grp : BitVec 64 := 0x1724#64
abbrev VF_PC_us_q6_inner : BitVec 64 := 0x173c#64
abbrev VF_PC_us_q3_inner : BitVec 64 := 0x1774#64
abbrev VF_PC_us_chk_top : BitVec 64 := 0x17a0#64
abbrev VF_PC_us_mid_zero : BitVec 64 := 0x188c#64
abbrev VF_PC_us_mid_copy : BitVec 64 := 0x18b0#64
abbrev VF_PC_us_chain_loop : BitVec 64 := 0x18f0#64
abbrev VF_PC_us_merkle_loop : BitVec 64 := 0x1944#64
abbrev VF_PC_us_chk14 : BitVec 64 := 0x1950#64
abbrev VF_PC_us_chk24 : BitVec 64 := 0x195c#64
abbrev VF_PC_us_chk33 : BitVec 64 := 0x1968#64
abbrev VF_PC_us_chk40 : BitVec 64 := 0x1974#64
abbrev VF_PC_us_m_uncarried : BitVec 64 := 0x1984#64
abbrev VF_PC_us_m_carried : BitVec 64 := 0x19c8#64
abbrev VF_PC_us_m_next : BitVec 64 := 0x1a40#64
abbrev VF_PC_us_invalid : BitVec 64 := 0x1a54#64
abbrev VF_PC_us_exit : BitVec 64 := 0x1a58#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x1a7c#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x1ad0#64
abbrev VF_PC_bv_chk5 : BitVec 64 := 0x1b10#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x1b28#64
abbrev VF_PC_bv_is_gl : BitVec 64 := 0x1b44#64
abbrev VF_PC_bv_shape_done : BitVec 64 := 0x1b54#64
abbrev VF_PC_bv_no_guard : BitVec 64 := 0x1be0#64
abbrev VF_PC_bv_do_leaf : BitVec 64 := 0x1bec#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x1c2c#64
abbrev VF_PC_bv_sib_left : BitVec 64 := 0x1d48#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x1d60#64
abbrev VF_PC_bv_top5_swap : BitVec 64 := 0x1df0#64
abbrev VF_PC_bv_top5_hash : BitVec 64 := 0x1e08#64
abbrev VF_PC_bv_top_loop : BitVec 64 := 0x1e34#64
abbrev VF_PC_bv_top_swap : BitVec 64 := 0x1e74#64
abbrev VF_PC_bv_top_hash : BitVec 64 := 0x1e8c#64
abbrev VF_PC_bv_top_done : BitVec 64 := 0x1ed0#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x1f3c#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x1f74#64
abbrev VF_PC_hv_wbuf_zero : BitVec 64 := 0x205c#64
abbrev VF_PC_hv_wots_loop : BitVec 64 := 0x20a4#64
abbrev VF_PC_hv_xmss_loop : BitVec 64 := 0x2178#64
abbrev VF_PC_hv_no_splice : BitVec 64 := 0x219c#64
abbrev VF_PC_hv_xmss_swap : BitVec 64 := 0x21c4#64
abbrev VF_PC_hv_xmss_hash : BitVec 64 := 0x21dc#64
abbrev VF_PC_hv_xmss_done : BitVec 64 := 0x2220#64
abbrev VF_PC_hv_check_pk : BitVec 64 := 0x2260#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x2284#64
abbrev VF_PC_hv_exit : BitVec 64 := 0x2288#64
abbrev VF_PC_gc_hook : BitVec 64 := 0x22c0#64
abbrev VF_PC_dense_eval : BitVec 64 := 0x22ec#64
abbrev VF_PC_dn_inrange : BitVec 64 := 0x2358#64
abbrev VF_PC_dn_rank : BitVec 64 := 0x2374#64
abbrev VF_PC_dn_bs : BitVec 64 := 0x23a0#64
abbrev VF_PC_dn_bs_ge : BitVec 64 := 0x23c8#64
abbrev VF_PC_dn_bs_lt : BitVec 64 := 0x23d0#64
abbrev VF_PC_dn_bs_done : BitVec 64 := 0x23d8#64
abbrev VF_PC_dn_split : BitVec 64 := 0x23fc#64
abbrev VF_PC_dn_counted : BitVec 64 := 0x2434#64
abbrev VF_PC_dn_div : BitVec 64 := 0x2438#64
abbrev VF_PC_dn_div_next : BitVec 64 := 0x2454#64
abbrev VF_PC_dn_fail : BitVec 64 := 0x2494#64
abbrev VF_PC_dn_half : BitVec 64 := 0x24a0#64
abbrev VF_PC_dn_pos : BitVec 64 := 0x24ac#64
abbrev VF_PC_dn_probe : BitVec 64 := 0x24bc#64
abbrev VF_PC_dn_test : BitVec 64 := 0x24c0#64
abbrev VF_PC_dn_take : BitVec 64 := 0x24d4#64
abbrev VF_PC_dn_last : BitVec 64 := 0x24ec#64
abbrev VF_PC_dn_bcount : BitVec 64 := 0x24f8#64
abbrev VF_PC_dn_bmirror : BitVec 64 := 0x2518#64
abbrev VF_PC_dn_pcount : BitVec 64 := 0x2528#64
abbrev VF_PC_dn_pmirror : BitVec 64 := 0x2548#64
abbrev VF_PC_dn_pzero : BitVec 64 := 0x2558#64
def VF_CODE_start : List (BitVec 32) := [
  0x4f8000ef#32, 0x08051863#32, 0x000012b7#32, 0x0a028293#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x008e1e13#32,
  0x003e6e13#32, 0x00001eb7#32, 0x01ceb023#32, 0x000eb423#32, 0x006eb823#32, 0x007ebc23#32, 0x03003303#32, 0x026eb023#32,
  0x03803303#32, 0x026eb423#32, 0x04003303#32, 0x026eb823#32, 0x04803303#32, 0x026ebc23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x06060613#32, 0x00000073#32, 0x250010ef#32, 0x02050063#32, 0x2a0000ef#32, 0x201000ef#32,
  0x6bd000ef#32, 0x00051863#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]
theorem codeAt_VF_start : CodeAt verifyImage 0x1000#64 VF_CODE_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 40 = VF_CODE_start := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 0)
theorem codeAt_VF_hout_nodec : CodeAt verifyImage 0x10a0#64 CODE_hout_nodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 40).take 15 = CODE_hout_nodec := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 40)
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x10dc#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 55).take 15 = CODE_hout_nodem := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 55)
theorem codeAt_VF_hash_merge_c : CodeAt verifyImage 0x1118#64 CODE_hash_merge_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 70).take 16 = CODE_hash_merge_c := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 16 (verifyImage.code.drop 70)
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x1158#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 86).take 20 = CODE_hash_merge_m := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 86)
theorem codeAt_VF_run_chain_c : CodeAt verifyImage 0x11a8#64 CODE_run_chain_c := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 106).take 40 = CODE_run_chain_c := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 106)
theorem codeAt_VF_unrank_shape : CodeAt verifyImage 0x1248#64 CODE_unrank_shape := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 146).take 34 = CODE_unrank_shape := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 34 (verifyImage.code.drop 146)
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x12d0#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 180).take 18 = CODE_check_hmsg := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 18 (verifyImage.code.drop 180)
theorem codeAt_VF_decode_hmsg : CodeAt verifyImage 0x1318#64 CODE_decode_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 198).take 119 = CODE_decode_hmsg := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 119 (verifyImage.code.drop 198)
def VF_CODE_wots_eval_digest : List (BitVec 32) := [
  0x5f90006f#32, 0x01000137#32, 0xb5010113#32, 0x1c00006f#32, 0x006e9e93#32, 0x006ede93#32, 0x0102b303#32, 0x0182b383#32,
  0x02300f13#32, 0x03e37333#32, 0x03e3f3b3#32, 0x00439393#32, 0x00730333#32, 0x03e37333#32, 0x03a31313#32, 0x006eeeb3#32,
  0x010002b7#32, 0xb5028293#32, 0x00751313#32, 0x006282b3#32, 0x0302b303#32, 0x026e5f33#32, 0x026e7e33#32, 0x0402b383#32,
  0x0a7f7063#32, 0x0382b303#32, 0x026edfb3#32, 0x026efeb3#32, 0x0482b683#32, 0x08dff663#32, 0x03f38733#32, 0x01e70733#32,
  0x00058463#32, 0x06c71e63#32, 0x0182b783#32, 0x0202b803#32, 0x0282b883#32, 0x00001f37#32, 0x500f0f13#32, 0x00000f93#32,
  0x00000693#32, 0x02fe7333#32, 0x02fe5e33#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff06e4e3#32,
  0x00000693#32, 0x02fef333#32, 0x02fedeb3#32, 0x006f3023#32, 0x006f8fb3#32, 0x008f0f13#32, 0x00168693#32, 0xff16e4e3#32,
  0x0502b303#32, 0x01f36e63#32, 0x41f303b3#32, 0x00f3fa63#32, 0x007f3023#32, 0x00100513#32, 0x00070593#32, 0x00008067#32,
  0x00000513#32, 0x00000593#32, 0x00008067#32
]
theorem codeAt_VF_wots_eval_digest : CodeAt verifyImage 0x14f4#64 VF_CODE_wots_eval_digest := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 317).take 67 = VF_CODE_wots_eval_digest := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 67 (verifyImage.code.drop 317)
def VF_CODE_vf_entry_shim : List (BitVec 32) := [
  0x01000137#32, 0xb5010113#32, 0x1c00006f#32
]
theorem codeAt_VF_vf_entry_shim : CodeAt verifyImage 0x14f8#64 VF_CODE_vf_entry_shim := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 318).take 3 = VF_CODE_vf_entry_shim := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 318)
def VF_CODE_divmod_u32 : List (BitVec 32) := [
  0x000022b7#32, 0x9d828293#32, 0x00002337#32, 0x8c030313#32, 0x00000393#32, 0x0002be03#32, 0x02039e93#32, 0x01ceeeb3#32,
  0x02aedf33#32, 0x02aef3b3#32, 0x01e2b023#32, 0xff828293#32, 0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_u32 : CodeAt verifyImage 0x1600#64 VF_CODE_divmod_u32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 384).take 15 = VF_CODE_divmod_u32 := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 384)
def VF_CODE_bit_get : List (BitVec 32) := [
  0x00355293#32, 0x00757313#32, 0x000023b7#32, 0x80038393#32, 0x005383b3#32, 0x0003ce03#32, 0x0013ce83#32, 0x008e9e93#32,
  0x01de6e33#32, 0x0023ce83#32, 0x010e9e93#32, 0x01de6e33#32, 0x0033ce83#32, 0x018e9e93#32, 0x01de6e33#32, 0x006e5e33#32,
  0x00100e93#32, 0x00be9eb3#32, 0xfffe8e93#32, 0x01de7533#32, 0x00008067#32
]
theorem codeAt_VF_bit_get : CodeAt verifyImage 0x163c#64 VF_CODE_bit_get := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 399).take 21 = VF_CODE_bit_get := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 399)
def VF_CODE_load_le_bytes : List (BitVec 32) := [
  0x00050293#32, 0x00000513#32, 0x00000313#32, 0x00000393#32, 0x00728e33#32, 0x000e4e83#32, 0x006e9eb3#32, 0x01d56533#32,
  0x00830313#32, 0x00138393#32, 0xfeb3e4e3#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x1690#64 VF_CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 420).take 12 = VF_CODE_load_le_bytes := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 420)
def VF_CODE_unpack_sig : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00001437#32, 0xae040413#32, 0x000024b7#32, 0x8c048493#32, 0x00000913#32, 0x02400993#32, 0x00040513#32, 0x00400593#32,
  0xf91ff0ef#32, 0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0x00190913#32, 0xff3962e3#32, 0x00000413#32, 0x01d00493#32,
  0x00002937#32, 0x6d91b537#32, 0x51950513#32, 0xed5ff0ef#32, 0x00000293#32, 0x00600313#32, 0x02300393#32, 0x02757e33#32,
  0x02755533#32, 0x01c93823#32, 0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x00140413#32, 0xfc9466e3#32, 0x0000a537#32,
  0x77b50513#32, 0xe9dff0ef#32, 0x00000293#32, 0x00300313#32, 0x02300393#32, 0x02757e33#32, 0x02755533#32, 0x01c93823#32,
  0x02090913#32, 0x00128293#32, 0xfe62e6e3#32, 0x000022b7#32, 0x8f828293#32, 0x0e828313#32, 0xff82b383#32, 0x0123d393#32,
  0x0002be03#32, 0x01c3e3b3#32, 0x00828293#32, 0xfe62eae3#32, 0x2a039263#32, 0x000022b7#32, 0x8c028293#32, 0x0002b303#32,
  0x0082b383#32, 0x02039393#32, 0x00736333#32, 0x0102b383#32, 0x0182be03#32, 0x020e1e13#32, 0x01c3e3b3#32, 0x0202be03#32,
  0x0282be83#32, 0x020e9e93#32, 0x01de6e33#32, 0x0302be83#32, 0x0382bf03#32, 0x020f1f13#32, 0x01eeeeb3#32, 0x02a31a93#32,
  0x02aada93#32, 0x000012b7#32, 0x0a028293#32, 0x01635f13#32, 0x02a39f93#32, 0x01ff6f33#32, 0x01e2b023#32, 0x00939f13#32,
  0x01ff5f13#32, 0x01e2b423#32, 0x0002b823#32, 0x000012b7#32, 0x0c028293#32, 0x0373df13#32, 0x032e1f93#32, 0x029fdf93#32,
  0x01ff6f33#32, 0x01e2b023#32, 0x01be1f13#32, 0x029f5f13#32, 0x01e2b423#32, 0x004e1f13#32, 0x029f5f13#32, 0x01e2b823#32,
  0x03ce5f13#32, 0x02ee9f93#32, 0x02afdf93#32, 0x01ff6f33#32, 0x01e2bc23#32, 0x00000013#32, 0x00000013#32, 0x000022b7#32,
  0x80028293#32, 0x00002337#32, 0x88030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x000012b7#32, 0xa7c28293#32,
  0x00002337#32, 0x80030313#32, 0x00000393#32, 0x06400e13#32, 0x00728eb3#32, 0x000ecf03#32, 0x00730eb3#32, 0x01ee8023#32,
  0x00138393#32, 0xffc3e6e3#32, 0x07530223#32, 0x008adf13#32, 0x07e302a3#32, 0x010adf13#32, 0x07e30323#32, 0x05000413#32,
  0x000024b7#32, 0x00000913#32, 0x08800993#32, 0x00000a13#32, 0x00040513#32, 0x00800593#32, 0xd99ff0ef#32, 0x00a4b023#32,
  0x00840513#32, 0x00700593#32, 0xd89ff0ef#32, 0x00050a93#32, 0x000a0513#32, 0x00300593#32, 0xd25ff0ef#32, 0x03851513#32,
  0x00aaeab3#32, 0x0154b423#32, 0x00f40413#32, 0x02048493#32, 0x003a0a13#32, 0x00190913#32, 0xfb396ce3#32, 0x00000913#32,
  0x02900993#32, 0x00400293#32, 0x00f00a93#32, 0x06590e63#32, 0x00e00293#32, 0x00f00a93#32, 0x06590863#32, 0x01800293#32,
  0x00f00a93#32, 0x06590263#32, 0x02100293#32, 0x00f00a93#32, 0x04590c63#32, 0x02800293#32, 0x01000a93#32, 0x04590663#32,
  0x00000a93#32, 0x00040513#32, 0x00800593#32, 0xd05ff0ef#32, 0x00a4b023#32, 0x00840513#32, 0x00600593#32, 0xcf5ff0ef#32,
  0x00050a93#32, 0x000a0513#32, 0x00a00593#32, 0xc91ff0ef#32, 0x03051513#32, 0x00aaeab3#32, 0x0154b423#32, 0x00e40413#32,
  0x00aa0a13#32, 0x07c0006f#32, 0x00040513#32, 0x00800593#32, 0xcc1ff0ef#32, 0x02a13c23#32, 0x00840513#32, 0x00400593#32,
  0xcb1ff0ef#32, 0x00050f93#32, 0x01f4bc23#32, 0x000a0513#32, 0x01a00293#32, 0x415285b3#32, 0xc45ff0ef#32, 0x03813303#32,
  0x0184b383#32, 0x0004bc23#32, 0x02051513#32, 0x00a3e3b3#32, 0x01531e33#32, 0x01c4b023#32, 0x04000e93#32, 0x415e8eb3#32,
  0x01d35f33#32, 0x01539fb3#32, 0x01ff6f33#32, 0x01e4b423#32, 0x00c40413#32, 0x01a00293#32, 0x415282b3#32, 0x005a0a33#32,
  0x02048493#32, 0x00190913#32, 0xef396ee3#32, 0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x16c0#64 VF_CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 432).take 239 = VF_CODE_unpack_sig := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 239 (verifyImage.code.drop 432)
def VF_CODE_bgs_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x000012b7#32, 0x10028293#32,
  0x0002ba03#32, 0x00000493#32, 0x00000913#32, 0x00000993#32, 0x00b00413#32, 0x00341293#32, 0x00001337#32, 0x17030313#32,
  0x00530333#32, 0x00033a83#32, 0x00001337#32, 0x11030313#32, 0x00530333#32, 0x00033b03#32, 0x00400b93#32, 0x00100c13#32,
  0x00000f93#32, 0x00041863#32, 0x00000c13#32, 0x00000c93#32, 0x0480006f#32, 0x00500293#32, 0x00541a63#32, 0x00200c13#32,
  0x01500c93#32, 0x00100f93#32, 0x0300006f#32, 0x00b00293#32, 0x00541c63#32, 0x00300b93#32, 0x00300c13#32, 0x02e00c93#32,
  0x00100f93#32, 0x0140006f#32, 0x00241c93#32, 0x00500293#32, 0x00546463#32, 0x001c8c93#32, 0x080f8663#32, 0xfffc8293#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x010002b7#32, 0xd7028293#32,
  0x003c1313#32, 0x006282b3#32, 0x017282b3#32, 0x0002c383#32, 0x00641293#32, 0x003b9313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x00841693#32, 0x0046e693#32, 0x00ca9293#32, 0x0056e6b3#32,
  0x014b1293#32, 0x0056e6b3#32, 0x000a0713#32, 0x01800793#32, 0xddcff0ef#32, 0x00060713#32, 0x00058693#32, 0x00050613#32,
  0x0100006f#32, 0x00000613#32, 0x00000693#32, 0x00000713#32, 0x00841513#32, 0x00856513#32, 0x00ca9293#32, 0x00556533#32,
  0x014b1293#32, 0x00556533#32, 0x000a0593#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0xd04ff0ef#32, 0xc88ff0ef#32,
  0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000d13#32, 0xfffb8d93#32, 0x41ad8db3#32, 0x01ab52b3#32, 0x01000337#32,
  0xd7030313#32, 0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0x00034883#32, 0x00841693#32, 0x00c6e693#32, 0x00ca9313#32,
  0x0066e6b3#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x00048513#32, 0x00090593#32, 0x00098613#32,
  0x000a0713#32, 0x01c00793#32, 0x00000813#32, 0xd20ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x01bc82b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x01000337#32, 0xd7030313#32,
  0x003c1393#32, 0x00730333#32, 0x01b30333#32, 0x00034383#32, 0x00641293#32, 0x003d9313#32, 0x006282b3#32, 0x00001337#32,
  0x20030313#32, 0x006282b3#32, 0x0002b883#32, 0x41138833#32, 0x01ab52b3#32, 0x0012c293#32, 0x00841693#32, 0x00c6e693#32,
  0x00ca9313#32, 0x0066e6b3#32, 0x014d9313#32, 0x0066e6b3#32, 0x01729313#32, 0x0066e6b3#32, 0x000a0713#32, 0x01c00793#32,
  0xc8cff0ef#32, 0x01ab52b3#32, 0x0012f313#32, 0x02031063#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0x00048613#32,
  0x00090693#32, 0x00098713#32, 0x01c0006f#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x00048793#32, 0x00090813#32,
  0x00098893#32, 0x0012d293#32, 0x00841513#32, 0x01056513#32, 0x00ca9313#32, 0x00656533#32, 0x014d9313#32, 0x00656533#32,
  0x01729313#32, 0x00656533#32, 0x000a0593#32, 0xb90ff0ef#32, 0xb14ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32,
  0x001d0d13#32, 0xe97d66e3#32, 0xfff40413#32, 0xd20454e3#32, 0x000012b7#32, 0x10828293#32, 0x0002ba83#32, 0x00003337#32,
  0x0e030313#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32, 0x00090693#32,
  0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32,
  0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00ca9513#32, 0x51456513#32, 0x000a0593#32, 0xb00ff0ef#32,
  0xac0ff0ef#32, 0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00000413#32, 0x00400b13#32, 0x08840293#32, 0x00529293#32,
  0x00002337#32, 0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x001aff13#32, 0x020f1063#32, 0x00048613#32,
  0x00090693#32, 0x00098713#32, 0x00038793#32, 0x000e0813#32, 0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32,
  0x000e8713#32, 0x00048793#32, 0x00090813#32, 0x00098893#32, 0x001ada93#32, 0x00300293#32, 0x408282b3#32, 0x00829513#32,
  0x01456513#32, 0x00ca9313#32, 0x00656533#32, 0x000a0593#32, 0xaacff0ef#32, 0x00300293#32, 0x00540e63#32, 0xa24ff0ef#32,
  0x00050493#32, 0x00058913#32, 0x00060993#32, 0x00140413#32, 0xf76464e3#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32,
  0x08030313#32, 0x0002b383#32, 0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32,
  0x00733c23#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x1a7c#64 VF_CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 671).take 304 = VF_CODE_bgs_verify := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 304 (verifyImage.code.drop 671)
def VF_CODE_ht_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x00000413#32, 0x010004b7#32, 0xb5048493#32,
  0x00741293#32, 0x005484b3#32, 0x0604b283#32, 0x0004b303#32, 0x000013b7#32, 0x10038393#32, 0x0003be03#32, 0x005e5eb3#32,
  0x00100f13#32, 0x006f1f33#32, 0xffff0f13#32, 0x01eef933#32, 0x006282b3#32, 0x005e59b3#32, 0x000012b7#32, 0x0c028293#32,
  0x00341313#32, 0x006282b3#32, 0x0002b383#32, 0x00841e13#32, 0x024e6e13#32, 0x00c91e93#32, 0x01de6e33#32, 0x01839e93#32,
  0x01de6e33#32, 0x000012b7#32, 0x01c2b023#32, 0x0132b423#32, 0x00001337#32, 0x08030313#32, 0x00033383#32, 0x0072b823#32,
  0x00833383#32, 0x0072bc23#32, 0x01033383#32, 0x0272b023#32, 0x01833383#32, 0x0272b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00040513#32, 0x00000593#32,
  0x00000613#32, 0xcb4ff0ef#32, 0x24050063#32, 0x00058a13#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32,
  0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00841293#32, 0x01c2e293#32, 0x00c91313#32, 0x0062e2b3#32, 0x01899313#32,
  0x0062e2b3#32, 0x00001337#32, 0x60030313#32, 0x00533023#32, 0x0104bb03#32, 0x0184bb83#32, 0x0704bc83#32, 0x0784bd03#32,
  0x00000c13#32, 0x00000a93#32, 0x015c82b3#32, 0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033503#32, 0x00833583#32,
  0x01033603#32, 0x003a9293#32, 0x00001337#32, 0x50030313#32, 0x00530333#32, 0x00033803#32, 0xfffb8393#32, 0x410388b3#32,
  0x00841693#32, 0x0186e693#32, 0x00c91293#32, 0x0056e6b3#32, 0x018a9293#32, 0x0056e6b3#32, 0x00098713#32, 0x02000793#32,
  0x8acff0ef#32, 0x004a9293#32, 0x00001337#32, 0x60830313#32, 0x00530333#32, 0x00a33023#32, 0x01f67393#32, 0x03b39393#32,
  0x0075e3b3#32, 0x00733423#32, 0x00565393#32, 0x015393b3#32, 0x007c6c33#32, 0x001a8a93#32, 0xf76ae8e3#32, 0x000012b7#32,
  0x60028293#32, 0x1782bc23#32, 0x00000293#32, 0x00001537#32, 0x60050513#32, 0x18000593#32, 0x00001637#32, 0x04060613#32,
  0x00000073#32, 0xf7dfe0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32, 0x0004bb03#32, 0x00000a93#32, 0x015d02b3#32,
  0x00529293#32, 0x00002337#32, 0x00530333#32, 0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x000a9463#32, 0x0143e3b3#32,
  0x01595f33#32, 0x001f7f93#32, 0x020f9063#32, 0x000b8613#32, 0x000c0693#32, 0x000c8713#32, 0x00038793#32, 0x000e0813#32,
  0x000e8893#32, 0x01c0006f#32, 0x00038613#32, 0x000e0693#32, 0x000e8713#32, 0x000b8793#32, 0x000c0813#32, 0x000c8893#32,
  0x001a8293#32, 0x001f5313#32, 0x00841513#32, 0x02056513#32, 0x00c29393#32, 0x00756533#32, 0x01031393#32, 0x00756533#32,
  0x00098593#32, 0xf59fe0ef#32, 0x001a8a93#32, 0x016a8c63#32, 0xed1fe0ef#32, 0x00050b93#32, 0x00058c13#32, 0x00060c93#32,
  0xf5dff06f#32, 0x00300293#32, 0x02540e63#32, 0x000012b7#32, 0x04028293#32, 0x00001337#32, 0x08030313#32, 0x0002b383#32,
  0x00733023#32, 0x0082b383#32, 0x00733423#32, 0x0102b383#32, 0x00733823#32, 0x0182b383#32, 0x00733c23#32, 0x00140413#32,
  0xd19ff06f#32, 0xe7dfe0ef#32, 0x03a61293#32, 0x0055e5b3#32, 0x02003303#32, 0x02803383#32, 0x00651863#32, 0x00759663#32,
  0x00000513#32, 0x0080006f#32, 0x00100513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x07010113#32,
  0x00008067#32
]
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x1f3c#64 VF_CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 975).take 225 = VF_CODE_ht_verify := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 225 (verifyImage.code.drop 975)
def VF_CODE_gc_hook : List (BitVec 32) := [
  0x000012b7#32, 0x0602b303#32, 0x03035393#32, 0x01031313#32, 0x01035313#32, 0x0662b023#32, 0x00003e37#32, 0x600e3303#32,
  0x00736333#32, 0x606e3023#32, 0xfe9fe06f#32
]
theorem codeAt_VF_gc_hook : CodeAt verifyImage 0x22c0#64 VF_CODE_gc_hook := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1200).take 11 = VF_CODE_gc_hook := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 11 (verifyImage.code.drop 1200)
theorem codeAt_VF_dense_eval : CodeAt verifyImage 0x22ec#64 CODE_dense_eval := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1211).take 157 = CODE_dense_eval := by simp only [verifyImage_code] <;> decide +kernel
  exact h ▸ List.take_prefix 157 (verifyImage.code.drop 1211)

end ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
