-- Derived from the file of the same name in submission c5cfe450 (Apache 2.0) for the 2,822-byte entry (lane IM):
-- routines changed by the design lane alias its supplied lists; appended code and detours get CodeAt facts.
import ShrincsGolfCandidate.M167_2832.Machine.LayoutVerify

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### SG labels and function `CodeAt` slices -/
abbrev SG_PC_sg_start : BitVec 64 := 0x1000#64
abbrev SG_PC_sg_prep_hbuf : BitVec 64 := 0x1104#64
abbrev SG_PC_sg_trial_loop : BitVec 64 := 0x1134#64
abbrev SG_PC_sg_chk_tgt0 : BitVec 64 := 0x1180#64
abbrev SG_PC_sg_chk_memo : BitVec 64 := 0x1184#64
abbrev SG_PC_sg_rem0 : BitVec 64 := 0x120c#64
abbrev SG_PC_sg_rem_st : BitVec 64 := 0x1214#64
abbrev SG_PC_sg_chk_fl2 : BitVec 64 := 0x1268#64
abbrev SG_PC_sg_rej_inc : BitVec 64 := 0x129c#64
abbrev SG_PC_sg_trial_next : BitVec 64 := 0x12b4#64
abbrev SG_PC_sg_fail : BitVec 64 := 0x12bc#64
abbrev SG_PC_sg_success : BitVec 64 := 0x12c8#64
abbrev SG_PC_hout_node_c1 : BitVec 64 := 0x12d8#64
abbrev SG_PC_hout_nodem : BitVec 64 := 0x1308#64
abbrev SG_PC_hash_merge_m : BitVec 64 := 0x133c#64
abbrev SG_PC_run_chain : BitVec 64 := 0x138c#64
abbrev SG_PC_rc_init_w0 : BitVec 64 := 0x13d4#64
abbrev SG_PC_rc_loop : BitVec 64 := 0x13e4#64
abbrev SG_PC_rc_done : BitVec 64 := 0x143c#64
abbrev SG_PC_ht_leaf : BitVec 64 := 0x1440#64
abbrev SG_PC_htl_zbuf : BitVec 64 := 0x14b0#64
abbrev SG_PC_htl_pair_loop : BitVec 64 := 0x14bc#64
abbrev SG_PC_htl_c0_nosave : BitVec 64 := 0x15b8#64
abbrev SG_PC_htl_c0_store : BitVec 64 := 0x15cc#64
abbrev SG_PC_htl_c1_nosave : BitVec 64 := 0x1684#64
abbrev SG_PC_htl_c1_store : BitVec 64 := 0x1698#64
abbrev SG_PC_htl_pair_next : BitVec 64 := 0x16b8#64
abbrev SG_PC_ht_pad_leaf : BitVec 64 := 0x1740#64
abbrev SG_PC_htpl_zbuf : BitVec 64 := 0x17bc#64
abbrev SG_PC_build_l3_heap : BitVec 64 := 0x1828#64
abbrev SG_PC_bl3_leaf_loop : BitVec 64 := 0x185c#64
abbrev SG_PC_bl3_pad : BitVec 64 := 0x1880#64
abbrev SG_PC_bl3_store_leaf : BitVec 64 := 0x1890#64
abbrev SG_PC_bl3_lvl_loop : BitVec 64 := 0x18b8#64
abbrev SG_PC_bl3_idx_loop : BitVec 64 := 0x18bc#64
abbrev SG_PC_bl3_done : BitVec 64 := 0x1970#64
abbrev SG_PC_divmod_144_nhtx : BitVec 64 := 0x1994#64
abbrev SG_PC_dm144_sub : BitVec 64 := 0x19d4#64
abbrev SG_PC_dm144_done : BitVec 64 := 0x19e8#64
abbrev SG_PC_divmod_128_64 : BitVec 64 := 0x19f8#64
abbrev SG_PC_dm128_loop : BitVec 64 := 0x1a08#64
abbrev SG_PC_dm128_skip : BitVec 64 := 0x1a28#64
abbrev SG_PC_unrank_cw : BitVec 64 := 0x1a40#64
abbrev SG_PC_ucw_i_loop : BitVec 64 := 0x1a68#64
abbrev SG_PC_ucw_lim_ok : BitVec 64 := 0x1a78#64
abbrev SG_PC_ucw_d_loop : BitVec 64 := 0x1a88#64
abbrev SG_PC_ucw_pick : BitVec 64 := 0x1aa4#64
abbrev SG_PC_check_hmsg : BitVec 64 := 0x1ac0#64
abbrev SG_PC_chm_fail : BitVec 64 := 0x1b58#64
abbrev SG_PC_decode_hmsg_fields : BitVec 64 := 0x1b60#64
abbrev SG_PC_dhf_lf_loop : BitVec 64 := 0x1c38#64
abbrev SG_PC_dhf_ow_loop : BitVec 64 := 0x1c88#64
abbrev SG_PC_dhf_rk2_loop : BitVec 64 := 0x1cdc#64
abbrev SG_PC_dhf_rk3_loop : BitVec 64 := 0x1cfc#64
abbrev SG_PC_build_dp0_only : BitVec 64 := 0x1d14#64
abbrev SG_PC_dp0_k_loop : BitVec 64 := 0x1d2c#64
abbrev SG_PC_dp0_maxs_ok : BitVec 64 := 0x1d40#64
abbrev SG_PC_dp0_s_loop : BitVec 64 := 0x1d60#64
abbrev SG_PC_build_cum_a : BitVec 64 := 0x1df0#64
abbrev SG_PC_bcuma_loop : BitVec 64 := 0x1e2c#64
abbrev SG_PC_unrank_wots_mitm : BitVec 64 := 0x1ea8#64
abbrev SG_PC_uwm_bsearch : BitVec 64 := 0x1f20#64
abbrev SG_PC_uwm_bs_lo : BitVec 64 := 0x1f50#64
abbrev SG_PC_uwm_bs_hi : BitVec 64 := 0x1f58#64
abbrev SG_PC_uwm_bs_done : BitVec 64 := 0x1f60#64
abbrev SG_PC_uwm_shape_b : BitVec 64 := 0x1fcc#64
abbrev SG_PC_uwm_sb_loop : BitVec 64 := 0x1ff0#64
abbrev SG_PC_uwm_sb_sub0 : BitVec 64 := 0x201c#64
abbrev SG_PC_uwm_sb_sub1 : BitVec 64 := 0x204c#64
abbrev SG_PC_uwm_sb_hit0 : BitVec 64 := 0x2074#64
abbrev SG_PC_uwm_sb_hit1 : BitVec 64 := 0x2088#64
abbrev SG_PC_uwm_have_split : BitVec 64 := 0x2098#64
abbrev SG_PC_uwm_L_i : BitVec 64 := 0x20b8#64
abbrev SG_PC_uwm_L_d : BitVec 64 := 0x20e8#64
abbrev SG_PC_uwm_L_pick_b : BitVec 64 := 0x2100#64
abbrev SG_PC_uwm_L_not_b : BitVec 64 := 0x2108#64
abbrev SG_PC_uwm_L_c1 : BitVec 64 := 0x2114#64
abbrev SG_PC_uwm_L_cmp : BitVec 64 := 0x2120#64
abbrev SG_PC_uwm_L_d_next : BitVec 64 := 0x2128#64
abbrev SG_PC_uwm_L_picked : BitVec 64 := 0x2138#64
abbrev SG_PC_uwm_R_i : BitVec 64 := 0x2160#64
abbrev SG_PC_uwm_R_d : BitVec 64 := 0x2190#64
abbrev SG_PC_uwm_R_pick_b : BitVec 64 := 0x21a8#64
abbrev SG_PC_uwm_R_not_b : BitVec 64 := 0x21b0#64
abbrev SG_PC_uwm_R_cmp : BitVec 64 := 0x21c8#64
abbrev SG_PC_uwm_R_d_next : BitVec 64 := 0x21d0#64
abbrev SG_PC_uwm_R_picked : BitVec 64 := 0x21e0#64
abbrev SG_PC_uwm_s1i_scan : BitVec 64 := 0x2208#64
abbrev SG_PC_uwm_s1i_loop : BitVec 64 := 0x2210#64
abbrev SG_PC_uwm_s1i_found : BitVec 64 := 0x222c#64
abbrev SG_PC_uwm_s1i_store : BitVec 64 := 0x2230#64
abbrev SG_PC_store_le_bytes : BitVec 64 := 0x2270#64
abbrev SG_PC_slb_loop : BitVec 64 := 0x2274#64
abbrev SG_PC_muladd_limbs32 : BitVec 64 := 0x2288#64
abbrev SG_PC_mal_loop : BitVec 64 := 0x229c#64
abbrev SG_PC_bgs_build_owner : BitVec 64 := 0x22c4#64
abbrev SG_PC_bbo_chk11 : BitVec 64 := 0x2338#64
abbrev SG_PC_bbo_sh_ok : BitVec 64 := 0x2348#64
abbrev SG_PC_bbo_r11_p : BitVec 64 := 0x2358#64
abbrev SG_PC_bbo_r11_j : BitVec 64 := 0x23c0#64
abbrev SG_PC_bbo_r11_s1 : BitVec 64 := 0x23e0#64
abbrev SG_PC_bbo_r11_s_ok : BitVec 64 := 0x23e8#64
abbrev SG_PC_bbo_r11_full : BitVec 64 := 0x2458#64
abbrev SG_PC_bbo_r11_st : BitVec 64 := 0x2470#64
abbrev SG_PC_bbo_gl_leaves : BitVec 64 := 0x24ac#64
abbrev SG_PC_bbo_gl_loop : BitVec 64 := 0x24bc#64
abbrev SG_PC_bbo_climb_init : BitVec 64 := 0x252c#64
abbrev SG_PC_bbo_k_loop : BitVec 64 := 0x2530#64
abbrev SG_PC_bbo_sib_ok : BitVec 64 := 0x2564#64
abbrev SG_PC_bbo_j_loop : BitVec 64 := 0x2568#64
abbrev SG_PC_bbo_j_full : BitVec 64 := 0x2618#64
abbrev SG_PC_bbo_j_st : BitVec 64 := 0x262c#64
abbrev SG_PC_bbo_p_loop : BitVec 64 := 0x2658#64
abbrev SG_PC_bbo_p_c1 : BitVec 64 := 0x26b4#64
abbrev SG_PC_bbo_p_st : BitVec 64 := 0x26bc#64
abbrev SG_PC_bgs_sign : BitVec 64 := 0x2748#64
abbrev SG_PC_bs_r11_loop : BitVec 64 := 0x27b8#64
abbrev SG_PC_bs_r11_act_ok : BitVec 64 := 0x27d0#64
abbrev SG_PC_bs_mid_round : BitVec 64 := 0x27e8#64
abbrev SG_PC_bs_mid_ow : BitVec 64 := 0x2838#64
abbrev SG_PC_bs_mid_act_ok : BitVec 64 := 0x2850#64
abbrev SG_PC_bs_r0_loop : BitVec 64 := 0x28b8#64
abbrev SG_PC_bs_r0_act_ok : BitVec 64 := 0x28d0#64
abbrev SG_PC_bs_mk_lvl : BitVec 64 := 0x2900#64
abbrev SG_PC_bs_mk_p : BitVec 64 := 0x2938#64
abbrev SG_PC_ht_subtree : BitVec 64 := 0x2a10#64
abbrev SG_PC_hts_not_pre : BitVec 64 := 0x2a30#64
abbrev SG_PC_hts_leaf_call : BitVec 64 := 0x2a48#64
abbrev SG_PC_hts_pad : BitVec 64 := 0x2a64#64
abbrev SG_PC_hts_base_ret : BitVec 64 := 0x2a74#64
abbrev SG_PC_hts_rec : BitVec 64 := 0x2a80#64
abbrev SG_PC_hts_auth_l : BitVec 64 := 0x2b1c#64
abbrev SG_PC_hts_no_auth : BitVec 64 := 0x2b28#64
abbrev SG_PC_ht_leaf_skip : BitVec 64 := 0x2b70#64
abbrev SG_PC_hls_pair : BitVec 64 := 0x2b9c#64
abbrev SG_PC_ht_sign : BitVec 64 := 0x2d04#64
abbrev SG_PC_hs_layer_loop : BitVec 64 := 0x2d58#64
abbrev SG_PC_hs_auth0_leaf : BitVec 64 := 0x2dcc#64
abbrev SG_PC_hs_auth0_ready : BitVec 64 := 0x2de8#64
abbrev SG_PC_hs_grind_loop : BitVec 64 := 0x2e94#64
abbrev SG_PC_hs_grind_next : BitVec 64 := 0x2ee8#64
abbrev SG_PC_hs_grind_hit : BitVec 64 := 0x2ef8#64
abbrev SG_PC_hs_top_auth_l : BitVec 64 := 0x2f80#64
abbrev SG_PC_hs_copy_auth : BitVec 64 := 0x2f98#64
abbrev SG_PC_hs_ca_loop : BitVec 64 := 0x2fb4#64
abbrev SG_PC_hs_do_l3 : BitVec 64 := 0x2fe0#64
abbrev SG_PC_hs_l3_auth_loop : BitVec 64 := 0x3000#64
abbrev SG_PC_hs_split_chains : BitVec 64 := 0x3034#64
abbrev SG_PC_hs_sc_loop : BitVec 64 := 0x3088#64
abbrev SG_PC_hs_sc_skip : BitVec 64 := 0x30b0#64
abbrev SG_PC_hs_ret : BitVec 64 := 0x30c8#64
abbrev SG_PC_pack_sig : BitVec 64 := 0x3104#64
abbrev SG_PC_ps_r0c_loop : BitVec 64 := 0x31bc#64
abbrev SG_PC_ps_b120_ge64 : BitVec 64 := 0x3200#64
abbrev SG_PC_ps_b120_ge128 : BitVec 64 := 0x3218#64
abbrev SG_PC_ps_b120_done : BitVec 64 := 0x3224#64
abbrev SG_PC_ps_r0m_loop : BitVec 64 := 0x3258#64
abbrev SG_PC_ps_r1_loop : BitVec 64 := 0x32b0#64
abbrev SG_PC_ps_zlimbs : BitVec 64 := 0x3354#64
abbrev SG_PC_ps_167_loop : BitVec 64 := 0x338c#64
abbrev SG_PC_ps_head_loop : BitVec 64 := 0x3430#64
abbrev SG_PC_ps_store_limbs : BitVec 64 := 0x3460#64

def CODE_sg_start : List (BitVec 32) := ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_sg_start
theorem codeAt_SG_sg_start : CodeAt signImage 0x1000#64 CODE_sg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 0).take 182 = CODE_sg_start := by decide +kernel
  exact h ▸ List.take_prefix 182 (signImage.code.drop 0)
theorem codeAt_SG_hout_node_c1 : CodeAt signImage 0x12d8#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 182).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 182)
theorem codeAt_SG_hout_nodem : CodeAt signImage 0x1308#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 194).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 194)
theorem codeAt_SG_hash_merge_m : CodeAt signImage 0x133c#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 207).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (signImage.code.drop 207)
theorem codeAt_SG_run_chain : CodeAt signImage 0x138c#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 227).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (signImage.code.drop 227)
theorem codeAt_SG_ht_leaf : CodeAt signImage 0x1440#64 CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 272).take 192 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 192 (signImage.code.drop 272)
theorem codeAt_SG_ht_pad_leaf : CodeAt signImage 0x1740#64 CODE_ht_pad_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 464).take 58 = CODE_ht_pad_leaf := by decide +kernel
  exact h ▸ List.take_prefix 58 (signImage.code.drop 464)
theorem codeAt_SG_build_l3_heap : CodeAt signImage 0x1828#64 CODE_build_l3_heap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 522).take 91 = CODE_build_l3_heap := by decide +kernel
  exact h ▸ List.take_prefix 91 (signImage.code.drop 522)
theorem codeAt_SG_divmod_144_nhtx : CodeAt signImage 0x1994#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 613).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (signImage.code.drop 613)
theorem codeAt_SG_divmod_128_64 : CodeAt signImage 0x19f8#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 638).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (signImage.code.drop 638)
theorem codeAt_SG_unrank_cw : CodeAt signImage 0x1a40#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 656).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 656)
theorem codeAt_SG_check_hmsg : CodeAt signImage 0x1ac0#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 688).take 40 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 40 (signImage.code.drop 688)
theorem codeAt_SG_decode_hmsg_fields : CodeAt signImage 0x1b60#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 728).take 109 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 109 (signImage.code.drop 728)
theorem codeAt_SG_build_dp0_only : CodeAt signImage 0x1d14#64 CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 837).take 55 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 55 (signImage.code.drop 837)
theorem codeAt_SG_build_cum_a : CodeAt signImage 0x1df0#64 CODE_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 892).take 46 = CODE_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 46 (signImage.code.drop 892)
theorem codeAt_SG_unrank_wots_mitm : CodeAt signImage 0x1ea8#64 CODE_unrank_wots_mitm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 938).take 242 = CODE_unrank_wots_mitm := by decide +kernel
  exact h ▸ List.take_prefix 242 (signImage.code.drop 938)
def CODE_store_le_bytes : List (BitVec 32) := [
  0x00c502b3#32, 0x00b50023#32, 0x0085d593#32, 0x00150513#32, 0xfe556ae3#32, 0x00008067#32
]
theorem codeAt_SG_store_le_bytes : CodeAt signImage 0x2270#64 CODE_store_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1180).take 6 = CODE_store_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 1180)
def CODE_muladd_limbs32 : List (BitVec 32) := [
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x96030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32,
  0x020e1e93#32, 0x020ede93#32, 0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32, 0x00008067#32
]
theorem codeAt_SG_muladd_limbs32 : CodeAt signImage 0x2288#64 CODE_muladd_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1186).take 15 = CODE_muladd_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 15 (signImage.code.drop 1186)
def CODE_bgs_build_owner : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0x00068993#32, 0x06e13423#32, 0x000012b7#32, 0x0e028293#32, 0x0002b303#32, 0x03049393#32, 0x00736a33#32,
  0x00100293#32, 0x00400a93#32, 0x00041663#32, 0x00000293#32, 0x0140006f#32, 0x00b00313#32, 0x00641663#32, 0x00200293#32,
  0x00200a93#32, 0x06513823#32, 0x00b00313#32, 0x14641e63#32, 0x00000b13#32, 0x000012b7#32, 0x0000b337#32, 0x10130313#32,
  0x010b1393#32, 0x00736333#32, 0x0062b023#32, 0x0142b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32,
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x01063283#32, 0x01863303#32, 0x06513c23#32, 0x08613023#32, 0x00000b93#32, 0x001b1c13#32,
  0x017c0c33#32, 0x000b9c63#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x00c0006f#32, 0x07813503#32,
  0x08013583#32, 0x00000613#32, 0x2000bcb7#32, 0x300c8c93#32, 0x010c1293#32, 0x005cecb3#32, 0x053c1e63#32, 0x000012b7#32,
  0x24028293#32, 0x0102bd03#32, 0x01400313#32, 0x41a30db3#32, 0x000c8693#32, 0x000a0713#32, 0x00000793#32, 0x000d8813#32,
  0x00100893#32, 0xf65fe0ef#32, 0x000022b7#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x000c8693#32, 0x000a0713#32,
  0x000d8793#32, 0x000d0813#32, 0x00100893#32, 0xf3dfe0ef#32, 0x01c0006f#32, 0x000c8693#32, 0x000a0713#32, 0x00000793#32,
  0x01400813#32, 0x00100893#32, 0xf21fe0ef#32, 0x0005c2b7#32, 0x20028293#32, 0x005c1313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x001b8b93#32, 0x00200293#32, 0xf25be6e3#32, 0x001b0b13#32, 0x00200293#32, 0xea5b6ce3#32,
  0x00400b13#32, 0x0840006f#32, 0x00f4fb93#32, 0x004b9b93#32, 0x00000c13#32, 0x01000c93#32, 0x018b82b3#32, 0x00529293#32,
  0x005902b3#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x40000513#32, 0x00c41293#32, 0x00556533#32, 0x010c1293#32,
  0x00556533#32, 0x000a0593#32, 0x00000613#32, 0x00000693#32, 0x00000713#32, 0xe45fe0ef#32, 0x08800693#32, 0xdd9fe0ef#32,
  0x0005c2b7#32, 0x20028293#32, 0x005c1313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001c0c13#32,
  0xf99c6ce3#32, 0x01000b13#32, 0x00000b93#32, 0x417a8c33#32, 0xfffc0c13#32, 0x07013283#32, 0x00329293#32, 0x01000337#32,
  0xe3030313#32, 0x005302b3#32, 0x018282b3#32, 0x0002cc83#32, 0xfff00d13#32, 0x0009c663#32, 0x0179dd33#32, 0x001d4d13#32,
  0x00000d93#32, 0x0005c2b7#32, 0x20028293#32, 0x005d9313#32, 0x006282b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x30000693#32, 0x00c41293#32, 0x0056e6b3#32, 0x010d9293#32, 0x0056e6b3#32, 0x01cc1293#32, 0x0056e6b3#32, 0x07ad9c63#32,
  0x06d13c23#32, 0x000012b7#32, 0x24028293#32, 0x003c1313#32, 0x006282b3#32, 0x0002b383#32, 0x08713023#32, 0x407c8833#32,
  0x09013423#32, 0x000a0713#32, 0x00000793#32, 0x00000893#32, 0xdb9fe0ef#32, 0x00241293#32, 0x00528293#32, 0x018282b3#32,
  0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x07813683#32, 0x000a0713#32,
  0x08813783#32, 0x08013803#32, 0x00000893#32, 0xd7dfe0ef#32, 0x0180006f#32, 0x000a0713#32, 0x00000793#32, 0x000c8813#32,
  0x00000893#32, 0xd65fe0ef#32, 0x0005c2b7#32, 0x40028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001d8d93#32, 0xf16deee3#32, 0x001b5b13#32, 0x00000d93#32, 0x0005c2b7#32, 0x40028293#32, 0x006d9313#32,
  0x006282b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x50000513#32,
  0x00c41293#32, 0x00556533#32, 0x010d9293#32, 0x00556533#32, 0x01cc1293#32, 0x00556533#32, 0x000a0593#32, 0xc9dfe0ef#32,
  0x018462b3#32, 0x00029663#32, 0xc5dfe0ef#32, 0x00c0006f#32, 0x08800693#32, 0xc21fe0ef#32, 0x0005c2b7#32, 0x20028293#32,
  0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001d8d93#32, 0xf76deee3#32, 0x001b8b93#32,
  0xe55be6e3#32, 0x0005c2b7#32, 0x20028293#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x06813e83#32, 0x006eb023#32,
  0x007eb423#32, 0x01ceb823#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32,
  0x00008067#32
]
theorem codeAt_SG_bgs_build_owner : CodeAt signImage 0x22c4#64 CODE_bgs_build_owner := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1201).take 289 = CODE_bgs_build_owner := by decide +kernel
  exact h ▸ List.take_prefix 289 (signImage.code.drop 1201)
def CODE_bgs_sign : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x00058437#32, 0x0005a4b7#32, 0x00200513#32, 0x000012b7#32, 0x1e028293#32,
  0x0582b583#32, 0x00001637#32, 0x24060613#32, 0xaacff0ef#32, 0x000012b7#32, 0x18028293#32, 0x0582b903#32, 0x000012b7#32,
  0x12028293#32, 0x0582b983#32, 0x00000a13#32, 0x10000a93#32, 0x00b00513#32, 0x000a0593#32, 0x00000613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00e40733#32, 0xaedff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00a00b13#32,
  0x00100513#32, 0x000012b7#32, 0x1e028293#32, 0x003b1313#32, 0x006282b3#32, 0x0002b583#32, 0x00001637#32, 0x24060613#32,
  0xa38ff0ef#32, 0x003b1313#32, 0x000012b7#32, 0x18028293#32, 0x006282b3#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32,
  0x006282b3#32, 0x0002b983#32, 0x00000a13#32, 0x10000a93#32, 0x000b0513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00e48733#32, 0xa6dff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x00040293#32,
  0x00048413#32, 0x00028493#32, 0xfffb0b13#32, 0xf60b1ae3#32, 0x00000513#32, 0x000012b7#32, 0x1e028293#32, 0x0002b583#32,
  0x00001637#32, 0x24060613#32, 0x9b0ff0ef#32, 0x000012b7#32, 0x11028293#32, 0x0002b903#32, 0x000012b7#32, 0x12028293#32,
  0x0002b983#32, 0x00000a13#32, 0x01000a93#32, 0x0005cbb7#32, 0x00000513#32, 0x000a0593#32, 0x00040613#32, 0xfff00693#32,
  0x012a1463#32, 0x00098693#32, 0x005a1713#32, 0x00eb8733#32, 0x9edff0ef#32, 0x001a0a13#32, 0xfd5a6ce3#32, 0x000012b7#32,
  0x0e028293#32, 0x0002bc03#32, 0x00000a13#32, 0x01000a93#32, 0x00003b37#32, 0x0c0b0b13#32, 0x014952b3#32, 0x0012c293#32,
  0x00529293#32, 0x005b82b3#32, 0x005a1313#32, 0x006b0333#32, 0x0002b383#32, 0x0082be03#32, 0x0102be83#32, 0x00733023#32,
  0x01c33423#32, 0x01d33823#32, 0x001ada93#32, 0x00000993#32, 0x00699293#32, 0x005b82b3#32, 0x0002b603#32, 0x0082b683#32,
  0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x60000513#32, 0x01099293#32, 0x00556533#32, 0x01ca1293#32,
  0x00556533#32, 0x000c0593#32, 0x9cdfe0ef#32, 0x995fe0ef#32, 0x00599293#32, 0x005b82b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x00198993#32, 0xfb59e4e3#32, 0x001a0a13#32, 0x00300293#32, 0xf65a62e3#32, 0x00395293#32, 0x0012c293#32,
  0x00529293#32, 0x005b82b3#32, 0x0002b303#32, 0x0082b383#32, 0x0102be03#32, 0x066b3023#32, 0x067b3423#32, 0x07cb3823#32,
  0x000bb503#32, 0x008bb583#32, 0x010bb603#32, 0x020bb683#32, 0x028bb703#32, 0x030bb783#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_bgs_sign : CodeAt signImage 0x2748#64 CODE_bgs_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1490).take 178 = CODE_bgs_sign := by decide +kernel
  exact h ▸ List.take_prefix 178 (signImage.code.drop 1490)
def CODE_ht_subtree : List (BitVec 32) := ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_ht_subtree
theorem codeAt_SG_ht_subtree : CodeAt signImage 0x2a10#64 CODE_ht_subtree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1668).take 88 = CODE_ht_subtree := by decide +kernel
  exact h ▸ List.take_prefix 88 (signImage.code.drop 1668)
def CODE_ht_leaf_skip : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00050413#32, 0x00000493#32, 0x00b00913#32, 0x000012b7#32, 0x00003337#32, 0x00130313#32, 0x01041393#32, 0x00736333#32,
  0x01c49393#32, 0x00736333#32, 0x0062b023#32, 0x0002b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32,
  0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x04060613#32, 0x00000073#32, 0x01063983#32, 0x01863a03#32, 0x00149a93#32, 0x00063503#32, 0x00863583#32, 0x00000613#32,
  0x000036b7#32, 0x01041293#32, 0x0056e6b3#32, 0x01ca9293#32, 0x0056e6b3#32, 0x00000713#32, 0x00000793#32, 0x000012b7#32,
  0x26028293#32, 0x003a9313#32, 0x006282b3#32, 0x0002b383#32, 0x02a00e13#32, 0x407e0833#32, 0x00100893#32, 0xf40fe0ef#32,
  0x0005d2b7#32, 0x80028293#32, 0x005a9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x001a8a93#32,
  0x00098513#32, 0x000a0593#32, 0x00000613#32, 0x000036b7#32, 0x01041293#32, 0x0056e6b3#32, 0x01ca9293#32, 0x0056e6b3#32,
  0x00000713#32, 0x00000793#32, 0x000012b7#32, 0x26028293#32, 0x003a9313#32, 0x006282b3#32, 0x0002b383#32, 0x02a00e13#32,
  0x407e0833#32, 0x00100893#32, 0xed4fe0ef#32, 0x0005d2b7#32, 0x80028293#32, 0x005a9313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x00148493#32, 0xed24e0e3#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_SG_ht_leaf_skip : CodeAt signImage 0x2b70#64 CODE_ht_leaf_skip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1756).take 101 = CODE_ht_leaf_skip := by decide +kernel
  exact h ▸ List.take_prefix 101 (signImage.code.drop 1756)
def CODE_ht_sign : List (BitVec 32) := ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_ht_sign
theorem codeAt_SG_ht_sign : CodeAt signImage 0x2d04#64 CODE_ht_sign := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 1857).take 256 = CODE_ht_sign := by decide +kernel
  exact h ▸ List.take_prefix 256 (signImage.code.drop 1857)
def CODE_pack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x000029b7#32, 0xa0098993#32, 0x000012b7#32, 0x07028293#32, 0x0002b303#32, 0x0069b023#32,
  0x0082b303#32, 0x0069b423#32, 0x0102b303#32, 0x0069b823#32, 0x0182b303#32, 0x0069bc23#32, 0x000012b7#32, 0x09028293#32,
  0x0082b303#32, 0x02835313#32, 0x0269b023#32, 0x0182b303#32, 0x02835313#32, 0x0269b423#32, 0x0282b303#32, 0x02835313#32,
  0x0269b823#32, 0x0382b303#32, 0x02835313#32, 0x0269bc23#32, 0x0482b303#32, 0x02835313#32, 0x0469b023#32, 0x05000413#32,
  0x00000493#32, 0x08600913#32, 0x00002a37#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00040513#32, 0x000a3583#32,
  0x00800613#32, 0x8a8ff0ef#32, 0x00840513#32, 0x008a3583#32, 0x00700613#32, 0x898ff0ef#32, 0x008a3283#32, 0x010a3303#32,
  0x0382d393#32, 0x0013f393#32, 0x04000e13#32, 0x01c4f863#32, 0x009393b3#32, 0x007b6b33#32, 0x0280006f#32, 0x08000e13#32,
  0x01c4fa63#32, 0xfc048e13#32, 0x01c393b3#32, 0x007bebb3#32, 0x0100006f#32, 0xf8048e13#32, 0x01c393b3#32, 0x007aeab3#32,
  0x0392d393#32, 0x00731e13#32, 0x01c3e3b3#32, 0x00a48e13#32, 0x003e1e13#32, 0x01c98e33#32, 0x007e3023#32, 0x00f40413#32,
  0x020a0a13#32, 0x00148493#32, 0xf724e8e3#32, 0x00000493#32, 0x02500913#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32,
  0x80cff0ef#32, 0x00840513#32, 0x008a3583#32, 0x00700613#32, 0xffdfe0ef#32, 0x008a3283#32, 0x0382d293#32, 0x09048313#32,
  0x00331313#32, 0x00698333#32, 0x00533023#32, 0x00f40413#32, 0x020a0a13#32, 0x00148493#32, 0xfb24eee3#32, 0x00000493#32,
  0x00500913#32, 0x00001a37#32, 0x090a0a13#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32, 0xfb5fe0ef#32, 0x00840513#32,
  0x008a3583#32, 0x00500613#32, 0xfa5fe0ef#32, 0x00d40413#32, 0x010a0a13#32, 0x00148493#32, 0xfd24eae3#32, 0x00001a37#32,
  0x060a0a13#32, 0x00040513#32, 0x000a3583#32, 0x00800613#32, 0xf7dfe0ef#32, 0x00840513#32, 0x008a3583#32, 0x00400613#32,
  0xf6dfe0ef#32, 0x008a3283#32, 0x0202d293#32, 0x0012f293#32, 0x00629293#32, 0x005aeab3#32, 0x0559b423#32, 0x00c40513#32,
  0x000b0593#32, 0x00800613#32, 0xf45fe0ef#32, 0x01440513#32, 0x000b8593#32, 0x00800613#32, 0xf35fe0ef#32, 0x01c40413#32,
  0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x96030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x08800293#32,
  0x5a09b303#32, 0x02530333#32, 0x5989b383#32, 0x007305b3#32, 0x00005537#32, 0x84050513#32, 0xf0dfe0ef#32, 0x02800493#32,
  0x14641937#32, 0x00090913#32, 0x00249293#32, 0x00f28293#32, 0x00329293#32, 0x005982b3#32, 0x08800313#32, 0x0182b583#32,
  0x026585b3#32, 0x0102b383#32, 0x007585b3#32, 0x026585b3#32, 0x0082b383#32, 0x007585b3#32, 0x026585b3#32, 0x0002b383#32,
  0x007585b3#32, 0x00090513#32, 0xebdfe0ef#32, 0xfff48493#32, 0xfa04dce3#32, 0x09200293#32, 0x0709b583#32, 0x025585b3#32,
  0x0689b303#32, 0x006585b3#32, 0x00005537#32, 0x34450513#32, 0xe95fe0ef#32, 0x09200293#32, 0x0609b583#32, 0x025585b3#32,
  0x0589b303#32, 0x006585b3#32, 0x025585b3#32, 0x0509b303#32, 0x006585b3#32, 0x002f8537#32, 0xcc850513#32, 0xe69fe0ef#32,
  0x00900493#32, 0x01000937#32, 0xfb090913#32, 0x00349293#32, 0x00590333#32, 0x00033503#32, 0x00598333#32, 0x00033583#32,
  0xe45fe0ef#32, 0xfff48493#32, 0xfe04d2e3#32, 0x000024b7#32, 0x80048493#32, 0x00002937#32, 0x94890913#32, 0x00040513#32,
  0x0004b583#32, 0x00400613#32, 0xe05fe0ef#32, 0x00440413#32, 0x00848493#32, 0xff24e4e3#32, 0x00040513#32, 0x0004b583#32,
  0x00300613#32, 0xde9fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_SG_pack_sig : CodeAt signImage 0x3104#64 CODE_pack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2113).take 237 = CODE_pack_sig := by decide +kernel
  exact h ▸ List.take_prefix 237 (signImage.code.drop 2113)

/-! ### 2,822 appended code and detours (design lane, `M167_2822.Machine.SVImages`)

Each fact states a supplied slice at its supplied PC abbreviation; see work/IM-INTERFACE.md. -/
theorem codeAt_SG_tail : CodeAt signImage 0x34b8#64 ShrincsGolfCandidate.M167_2822.Machine.SVImages.signTail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2350).take 151 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.signTail := by decide +kernel
  exact h ▸ List.take_prefix 151 (signImage.code.drop 2350)
theorem codeAt_SG_build_search : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_build_search ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_build_search := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2350).take 1 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_build_search := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2350)
theorem codeAt_SG_top_search : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_top_search ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_top_search := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2351).take 13 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_top_search := by decide +kernel
  exact h ▸ List.take_prefix 13 (signImage.code.drop 2351)
theorem codeAt_SG_top_trial : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_top_trial ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_top_trial := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2364).take 24 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_top_trial := by decide +kernel
  exact h ▸ List.take_prefix 24 (signImage.code.drop 2364)
theorem codeAt_SG_top_commit : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_top_commit ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_top_commit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2388).take 6 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_top_commit := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 2388)
theorem codeAt_SG_selected : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_selected ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_selected := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2394).take 1 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_selected := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2394)
theorem codeAt_SG_mod161 : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_mod161 ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_mod161 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2395).take 8 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_mod161 := by decide +kernel
  exact h ▸ List.take_prefix 8 (signImage.code.drop 2395)
theorem codeAt_SG_retain_right : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_retain_right ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_retain_right := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2403).take 4 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_retain_right := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 2403)
theorem codeAt_SG_lower_search : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_search ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_search := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2407).take 8 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_search := by decide +kernel
  exact h ▸ List.take_prefix 8 (signImage.code.drop 2407)
theorem codeAt_SG_lower_trial : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_trial ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_trial := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2415).take 5 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_trial := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2415)
theorem codeAt_SG_lower_join : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_join ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_join := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2420).take 26 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_join := by decide +kernel
  exact h ▸ List.take_prefix 26 (signImage.code.drop 2420)
theorem codeAt_SG_lower_exhausted : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_exhausted ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_exhausted := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2446).take 2 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_exhausted := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 2446)
theorem codeAt_SG_lower_hit : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_hit ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_hit := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2448).take 4 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_hit := by decide +kernel
  exact h ▸ List.take_prefix 4 (signImage.code.drop 2448)
theorem codeAt_SG_lower_height : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_height ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_height := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2452).take 6 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_height := by decide +kernel
  exact h ▸ List.take_prefix 6 (signImage.code.drop 2452)
theorem codeAt_SG_lower_patch : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_patch ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_patch := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2458).take 8 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_patch := by decide +kernel
  exact h ▸ List.take_prefix 8 (signImage.code.drop 2458)
theorem codeAt_SG_lower_return : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_lower_return ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_return := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2466).take 2 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_lower_return := by decide +kernel
  exact h ▸ List.take_prefix 2 (signImage.code.drop 2466)
theorem codeAt_SG_finish_attempt : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_finish_attempt ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_finish_attempt := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2468).take 3 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_finish_attempt := by decide +kernel
  exact h ▸ List.take_prefix 3 (signImage.code.drop 2468)
theorem codeAt_SG_pack_compact : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_pack_compact ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_pack_compact := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2471).take 12 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_pack_compact := by decide +kernel
  exact h ▸ List.take_prefix 12 (signImage.code.drop 2471)
theorem codeAt_SG_compact : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_compact ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2483).take 3 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact := by decide +kernel
  exact h ▸ List.take_prefix 3 (signImage.code.drop 2483)
theorem codeAt_SG_compact1 : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_compact1 ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2486).take 5 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact1 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2486)
theorem codeAt_SG_compact2 : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_compact2 ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2491).take 5 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact2 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2491)
theorem codeAt_SG_compact3 : CodeAt signImage ShrincsGolfCandidate.M167_2822.Machine.SVImages.SG_PC_compact3 ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact3 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2496).take 5 = ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_compact3 := by decide +kernel
  exact h ▸ List.take_prefix 5 (signImage.code.drop 2496)
theorem CODE_SG_build_cum_a_eq : ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_build_cum_a = CODE_build_cum_a := by decide +kernel
theorem CODE_SG_unrank_wots_mitm_eq : ShrincsGolfCandidate.M167_2822.Machine.SVImages.CODE_SG_unrank_wots_mitm = CODE_unrank_wots_mitm := by decide +kernel

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
