-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.LayoutKeygen
import ShrincsGolfCandidate.M167_2831.Machine.PilotLayout

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

/-! ### VF labels and function `CodeAt` slices -/
abbrev VF_PC_vf_start : BitVec 64 := 0x1000#64
abbrev VF_PC_vf_fail : BitVec 64 := 0x1164#64
abbrev VF_PC_hout_node_c1 : BitVec 64 := 0x1170#64
abbrev VF_PC_hout_nodem : BitVec 64 := 0x11a0#64
abbrev VF_PC_hash_merge_m : BitVec 64 := 0x11d4#64
abbrev VF_PC_run_chain : BitVec 64 := 0x1224#64
abbrev VF_PC_rc_init_w0 : BitVec 64 := 0x126c#64
abbrev VF_PC_rc_loop : BitVec 64 := 0x127c#64
abbrev VF_PC_rc_done : BitVec 64 := 0x12d4#64
abbrev VF_PC_divmod_144_nhtx : BitVec 64 := 0x12d8#64
abbrev VF_PC_dm144_sub : BitVec 64 := 0x1318#64
abbrev VF_PC_dm144_done : BitVec 64 := 0x132c#64
abbrev VF_PC_divmod_128_64 : BitVec 64 := 0x133c#64
abbrev VF_PC_dm128_loop : BitVec 64 := 0x134c#64
abbrev VF_PC_dm128_skip : BitVec 64 := 0x136c#64
abbrev VF_PC_unrank_cw : BitVec 64 := 0x1384#64
abbrev VF_PC_ucw_i_loop : BitVec 64 := 0x13ac#64
abbrev VF_PC_ucw_lim_ok : BitVec 64 := 0x13bc#64
abbrev VF_PC_ucw_d_loop : BitVec 64 := 0x13cc#64
abbrev VF_PC_ucw_pick : BitVec 64 := 0x13e8#64
abbrev VF_PC_check_hmsg : BitVec 64 := 0x1404#64
abbrev VF_PC_chm_fail : BitVec 64 := 0x149c#64
abbrev VF_PC_decode_hmsg_fields : BitVec 64 := 0x14a4#64
abbrev VF_PC_dhf_lf_loop : BitVec 64 := 0x157c#64
abbrev VF_PC_dhf_ow_loop : BitVec 64 := 0x15cc#64
abbrev VF_PC_dhf_rk2_loop : BitVec 64 := 0x1620#64
abbrev VF_PC_dhf_rk3_loop : BitVec 64 := 0x1640#64
abbrev VF_PC_build_dp0_only : BitVec 64 := 0x1658#64
abbrev VF_PC_dp0_k_loop : BitVec 64 := 0x1670#64
abbrev VF_PC_dp0_maxs_ok : BitVec 64 := 0x1684#64
abbrev VF_PC_dp0_s_loop : BitVec 64 := 0x16a4#64
abbrev VF_PC_build_cum_a : BitVec 64 := 0x1734#64
abbrev VF_PC_bcuma_loop : BitVec 64 := 0x1770#64
abbrev VF_PC_unrank_wots_mitm : BitVec 64 := 0x17ec#64
abbrev VF_PC_uwm_bsearch : BitVec 64 := 0x1864#64
abbrev VF_PC_uwm_bs_lo : BitVec 64 := 0x1894#64
abbrev VF_PC_uwm_bs_hi : BitVec 64 := 0x189c#64
abbrev VF_PC_uwm_bs_done : BitVec 64 := 0x18a4#64
abbrev VF_PC_uwm_shape_b : BitVec 64 := 0x1910#64
abbrev VF_PC_uwm_sb_loop : BitVec 64 := 0x1934#64
abbrev VF_PC_uwm_sb_sub0 : BitVec 64 := 0x1960#64
abbrev VF_PC_uwm_sb_sub1 : BitVec 64 := 0x1990#64
abbrev VF_PC_uwm_sb_hit0 : BitVec 64 := 0x19b8#64
abbrev VF_PC_uwm_sb_hit1 : BitVec 64 := 0x19cc#64
abbrev VF_PC_uwm_have_split : BitVec 64 := 0x19dc#64
abbrev VF_PC_uwm_L_i : BitVec 64 := 0x19fc#64
abbrev VF_PC_uwm_L_d : BitVec 64 := 0x1a2c#64
abbrev VF_PC_uwm_L_pick_b : BitVec 64 := 0x1a44#64
abbrev VF_PC_uwm_L_not_b : BitVec 64 := 0x1a4c#64
abbrev VF_PC_uwm_L_c1 : BitVec 64 := 0x1a58#64
abbrev VF_PC_uwm_L_cmp : BitVec 64 := 0x1a64#64
abbrev VF_PC_uwm_L_d_next : BitVec 64 := 0x1a6c#64
abbrev VF_PC_uwm_L_picked : BitVec 64 := 0x1a7c#64
abbrev VF_PC_uwm_R_i : BitVec 64 := 0x1aa4#64
abbrev VF_PC_uwm_R_d : BitVec 64 := 0x1ad4#64
abbrev VF_PC_uwm_R_pick_b : BitVec 64 := 0x1aec#64
abbrev VF_PC_uwm_R_not_b : BitVec 64 := 0x1af4#64
abbrev VF_PC_uwm_R_cmp : BitVec 64 := 0x1b0c#64
abbrev VF_PC_uwm_R_d_next : BitVec 64 := 0x1b14#64
abbrev VF_PC_uwm_R_picked : BitVec 64 := 0x1b24#64
abbrev VF_PC_uwm_s1i_scan : BitVec 64 := 0x1b4c#64
abbrev VF_PC_uwm_s1i_loop : BitVec 64 := 0x1b54#64
abbrev VF_PC_uwm_s1i_found : BitVec 64 := 0x1b70#64
abbrev VF_PC_uwm_s1i_store : BitVec 64 := 0x1b74#64
abbrev VF_PC_load_le_bytes : BitVec 64 := 0x1bb4#64
abbrev VF_PC_llb_loop : BitVec 64 := 0x1bc0#64
abbrev VF_PC_load_le_15 : BitVec 64 := 0x1be0#64
abbrev VF_PC_divmod_limbs32 : BitVec 64 := 0x1c8c#64
abbrev VF_PC_dml_loop : BitVec 64 := 0x1ca4#64
abbrev VF_PC_unpack_sig : BitVec 64 := 0x1ccc#64
abbrev VF_PC_us_load_limbs : BitVec 64 := 0x1d0c#64
abbrev VF_PC_us_head_loop : BitVec 64 := 0x1d50#64
abbrev VF_PC_us_167_loop : BitVec 64 := 0x1de0#64
abbrev VF_PC_us_167_nl_ok : BitVec 64 := 0x1e14#64
abbrev VF_PC_us_r0c_loop : BitVec 64 := 0x1f2c#64
abbrev VF_PC_us_b120_ge64 : BitVec 64 := 0x1f4c#64
abbrev VF_PC_us_b120_ge128 : BitVec 64 := 0x1f60#64
abbrev VF_PC_us_b120_done : BitVec 64 := 0x1f68#64
abbrev VF_PC_us_r0m_loop : BitVec 64 := 0x1fb0#64
abbrev VF_PC_us_r1_loop : BitVec 64 := 0x2000#64
abbrev VF_PC_us_fail : BitVec 64 := 0x2050#64
abbrev VF_PC_us_ret : BitVec 64 := 0x2054#64
abbrev VF_PC_bgs_verify : BitVec 64 := 0x2080#64
abbrev VF_PC_bv_round_loop : BitVec 64 := 0x20d4#64
abbrev VF_PC_bv_chk11 : BitVec 64 := 0x20e8#64
abbrev VF_PC_bv_unrank : BitVec 64 := 0x20f8#64
abbrev VF_PC_bv_leaf_gl : BitVec 64 := 0x21a0#64
abbrev VF_PC_bv_climb_init : BitVec 64 := 0x21e8#64
abbrev VF_PC_bv_climb_loop : BitVec 64 := 0x21ec#64
abbrev VF_PC_bv_idx_odd : BitVec 64 := 0x22e4#64
abbrev VF_PC_bv_do_merge : BitVec 64 := 0x22fc#64
abbrev VF_PC_bv_node_c1 : BitVec 64 := 0x2334#64
abbrev VF_PC_bv_node_done : BitVec 64 := 0x233c#64
abbrev VF_PC_bv_mk_loop : BitVec 64 := 0x2374#64
abbrev VF_PC_bv_mk_odd : BitVec 64 := 0x23a0#64
abbrev VF_PC_bv_mk_merge : BitVec 64 := 0x23b8#64
abbrev VF_PC_bv_top_odd : BitVec 64 := 0x2420#64
abbrev VF_PC_bv_ret : BitVec 64 := 0x2438#64
abbrev VF_PC_ht_verify : BitVec 64 := 0x2474#64
abbrev VF_PC_hv_layer_loop : BitVec 64 := 0x24c8#64
abbrev VF_PC_hv_zbuf : BitVec 64 := 0x2624#64
abbrev VF_PC_hv_chain_loop : BitVec 64 := 0x2654#64
abbrev VF_PC_hv_ch_reg : BitVec 64 := 0x2660#64
abbrev VF_PC_hv_ch_load : BitVec 64 := 0x2668#64
abbrev VF_PC_hv_climb_n_ok : BitVec 64 := 0x2740#64
abbrev VF_PC_hv_mk_loop : BitVec 64 := 0x274c#64
abbrev VF_PC_hv_sib_auth0 : BitVec 64 := 0x276c#64
abbrev VF_PC_hv_sib_narr : BitVec 64 := 0x2778#64
abbrev VF_PC_hv_sib_ready : BitVec 64 := 0x2788#64
abbrev VF_PC_hv_mk_odd : BitVec 64 := 0x27ac#64
abbrev VF_PC_hv_mk_hash : BitVec 64 := 0x27c4#64
abbrev VF_PC_hv_top_odd : BitVec 64 := 0x2848#64
abbrev VF_PC_hv_next_layer : BitVec 64 := 0x2860#64
abbrev VF_PC_hv_ok : BitVec 64 := 0x2868#64
abbrev VF_PC_hv_fail : BitVec 64 := 0x2870#64
abbrev VF_PC_hv_ret : BitVec 64 := 0x2874#64

-- Pilot: the replaced `vf_start` list (expansion call, late-restore product block).
def CODE_vf_start : List (BitVec 32) := ShrincsGolfCandidate.M167_2831.Machine.PilotLayout.CODE_vf_start
theorem codeAt_VF_vf_start : CodeAt verifyImage 0x1000#64 CODE_vf_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 0).take 92 = CODE_vf_start := by decide +kernel
  exact h ▸ List.take_prefix 92 (verifyImage.code.drop 0)
theorem codeAt_VF_hout_node_c1 : CodeAt verifyImage 0x1170#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 92).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (verifyImage.code.drop 92)
theorem codeAt_VF_hout_nodem : CodeAt verifyImage 0x11a0#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 104).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (verifyImage.code.drop 104)
theorem codeAt_VF_hash_merge_m : CodeAt verifyImage 0x11d4#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 117).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (verifyImage.code.drop 117)
theorem codeAt_VF_run_chain : CodeAt verifyImage 0x1224#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 137).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (verifyImage.code.drop 137)
def CODE_divmod_144_nhtx : List (BitVec 32) := [
  0x03061293#32, 0x01f2d293#32, 0x02f5d313#32, 0x0062e2b3#32, 0x02f2b3b3#32, 0x02d38e33#32, 0x02d3beb3#32, 0x02e38f33#32,
  0x01ee8eb3#32, 0x41c50f33#32, 0x01c53fb3#32, 0x41d58eb3#32, 0x41fe8eb3#32, 0x02eee063#32, 0x00ee9463#32, 0x00df6c63#32,
  0x00df3fb3#32, 0x40df0f33#32, 0x40ee8eb3#32, 0x41fe8eb3#32, 0x00138393#32, 0x00038513#32, 0x000f0593#32, 0x000e8613#32,
  0x00008067#32
]
theorem codeAt_VF_divmod_144_nhtx : CodeAt verifyImage 0x12d8#64 CODE_divmod_144_nhtx := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 182).take 25 = CODE_divmod_144_nhtx := by decide +kernel
  exact h ▸ List.take_prefix 25 (verifyImage.code.drop 182)
def CODE_divmod_128_64 : List (BitVec 32) := [
  0x02c5d6b3#32, 0x02c5f2b3#32, 0x00000313#32, 0x04000393#32, 0x00129293#32, 0x03f55e13#32, 0x01c2e2b3#32, 0x00151513#32,
  0x00131313#32, 0x00c2e663#32, 0x40c282b3#32, 0x00136313#32, 0xfff38393#32, 0xfc039ee3#32, 0x00030513#32, 0x00068593#32,
  0x00028613#32, 0x00008067#32
]
theorem codeAt_VF_divmod_128_64 : CodeAt verifyImage 0x133c#64 CODE_divmod_128_64 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 207).take 18 = CODE_divmod_128_64 := by decide +kernel
  exact h ▸ List.take_prefix 18 (verifyImage.code.drop 207)
def CODE_unrank_cw : List (BitVec 32) := [
  0x010002b7#32, 0xe3028293#32, 0x00351313#32, 0x006282b3#32, 0x0042c683#32, 0x0052c703#32, 0x0062c783#32, 0x01000837#32,
  0xe5080813#32, 0x00000893#32, 0x01128333#32, 0x00034383#32, 0x00e3e463#32, 0x00070393#32, 0x01178e33#32, 0x005e1e13#32,
  0x01c80e33#32, 0x00000e93#32, 0x41d70f33#32, 0x01ee0f33#32, 0x000f4f83#32, 0x01f5e863#32, 0x41f585b3#32, 0x001e8e93#32,
  0xffd3f4e3#32, 0x00389f13#32, 0x01e60f33#32, 0x01df3023#32, 0x41d70733#32, 0x00188893#32, 0xfad8e8e3#32, 0x00008067#32
]
theorem codeAt_VF_unrank_cw : CodeAt verifyImage 0x1384#64 CODE_unrank_cw := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 225).take 32 = CODE_unrank_cw := by decide +kernel
  exact h ▸ List.take_prefix 32 (verifyImage.code.drop 225)
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0xdf030313#32, 0x0082b703#32, 0x00a75713#32, 0x00033383#32, 0x06777e63#32,
  0x0102b783#32, 0x00833e03#32, 0x07c7f863#32, 0x0182b803#32, 0x07c87463#32, 0x01033e83#32, 0x03d75f33#32, 0x01833f83#32,
  0x03f7d8b3#32, 0x02033383#32, 0x027f0f33#32, 0x011f0f33#32, 0x02833e03#32, 0x05cf7263#32, 0x03033f83#32, 0x03ff75b3#32,
  0x03d773b3#32, 0x03833e03#32, 0x03c3f3b3#32, 0x3c100e93#32, 0x03d3d3b3#32, 0x0002bf03#32, 0x013f5f93#32, 0x01ffff93#32,
  0x00539393#32, 0x01f3e633#32, 0x00af5693#32, 0x1ff6f693#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32
]
theorem codeAt_VF_check_hmsg : CodeAt verifyImage 0x1404#64 CODE_check_hmsg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 257).take 40 = CODE_check_hmsg := by decide +kernel
  exact h ▸ List.take_prefix 40 (verifyImage.code.drop 257)
def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0xdf030313#32, 0x000013b7#32, 0x0e038393#32, 0x02a3b423#32, 0x0002b583#32,
  0x0082b603#32, 0x00a65693#32, 0x01033e03#32, 0x03c6f6b3#32, 0x03833e83#32, 0x03d6f733#32, 0x03d6d6b3#32, 0x01f00f13#32,
  0x03e777b3#32, 0x03e75733#32, 0x03e77833#32, 0x03e758b3#32, 0x01f5fe13#32, 0x00579793#32, 0x01c7e7b3#32, 0x0055de13#32,
  0x01fe7e13#32, 0x00581813#32, 0x01c86833#32, 0x00a5de93#32, 0x1ffefe93#32, 0x0135de13#32, 0x01fe7e13#32, 0x00589893#32,
  0x01c8e8b3#32, 0x00f3b423#32, 0x0103b823#32, 0x01d3bc23#32, 0x0313b023#32, 0x00a81e13#32, 0x01c7e7b3#32, 0x014e9e13#32,
  0x01c7e7b3#32, 0x01d89e13#32, 0x01c7e7b3#32, 0x00f3b023#32, 0x0185de13#32, 0x00fe7e13#32, 0x00001eb7#32, 0x110e8e93#32,
  0x01ceb023#32, 0x01c5df13#32, 0x00001fb7#32, 0x120f8f93#32, 0x00001737#32, 0x16870713#32, 0x00ff7793#32, 0x00ffb023#32,
  0x004f5f13#32, 0x008f8f93#32, 0xfeefe8e3#32, 0x00f67793#32, 0x00ffb023#32, 0x00465793#32, 0x00f7f793#32, 0x00ffb423#32,
  0x00865793#32, 0x0037f793#32, 0x00ffb823#32, 0x00001f37#32, 0x180f0f13#32, 0x01cf3023#32, 0x00001fb7#32, 0x120f8f93#32,
  0x00001737#32, 0x17870713#32, 0x00fe7e13#32, 0x004e1e13#32, 0x000fb783#32, 0x00fe6e33#32, 0x008f0f13#32, 0x01cf3023#32,
  0x008f8f93#32, 0xfeefe2e3#32, 0x00001f37#32, 0x1e0f0f13#32, 0x0f800f93#32, 0x03f6f733#32, 0x03f6d7b3#32, 0x00ef3023#32,
  0x04ff3c23#32, 0x01833f83#32, 0x0102b683#32, 0x03f6f6b3#32, 0x11300713#32, 0x008f0793#32, 0x030f0813#32, 0x02e6f8b3#32,
  0x02e6d6b3#32, 0x0117b023#32, 0x00878793#32, 0xff07e8e3#32, 0x0182b683#32, 0x03f6f6b3#32, 0x058f0813#32, 0x02e6f8b3#32,
  0x02e6d6b3#32, 0x0117b023#32, 0x00878793#32, 0xff07e8e3#32, 0x00008067#32
]
theorem codeAt_VF_decode_hmsg_fields : CodeAt verifyImage 0x14a4#64 CODE_decode_hmsg_fields := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 297).take 109 = CODE_decode_hmsg_fields := by decide +kernel
  exact h ▸ List.take_prefix 109 (verifyImage.code.drop 297)
def CODE_build_dp0_only : List (BitVec 32) := [
  0x00100293#32, 0x20553023#32, 0xfff60713#32, 0x00361793#32, 0x00100813#32, 0x20050893#32, 0x00002f37#32, 0x01e88eb3#32,
  0x02e802b3#32, 0x00d2e463#32, 0x00068293#32, 0x00428293#32, 0xffc2f293#32, 0x00329293#32, 0x00588fb3#32, 0x00088e13#32,
  0x40f88f33#32, 0x000e8513#32, 0x00000393#32, 0x000e3283#32, 0x000f3303#32, 0x005383b3#32, 0x010f3283#32, 0x406383b3#32,
  0x405382b3#32, 0x00553023#32, 0x008e3283#32, 0x008f3303#32, 0x005383b3#32, 0x018f3283#32, 0x406383b3#32, 0x405382b3#32,
  0x00553423#32, 0x010e3283#32, 0x010f3303#32, 0x005383b3#32, 0x020f3283#32, 0x406383b3#32, 0x405382b3#32, 0x00553823#32,
  0x018e3283#32, 0x018f3303#32, 0x005383b3#32, 0x028f3283#32, 0x406383b3#32, 0x405382b3#32, 0x00553c23#32, 0x020e0e13#32,
  0x02050513#32, 0x020f0f13#32, 0xf9fe62e3#32, 0x000e8893#32, 0x00180813#32, 0xf505f2e3#32, 0x00008067#32
]
theorem codeAt_VF_build_dp0_only : CodeAt verifyImage 0x1658#64 CODE_build_dp0_only := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 406).take 55 = CODE_build_dp0_only := by decide +kernel
  exact h ▸ List.take_prefix 55 (verifyImage.code.drop 406)
def CODE_build_cum_a : List (BitVec 32) := [
  0x00040537#32, 0x00053023#32, 0x00053423#32, 0x00000593#32, 0x00000613#32, 0x000266b7#32, 0x20068693#32, 0x00024737#32,
  0x0b870713#32, 0x000277b7#32, 0xf1078793#32, 0x00025837#32, 0xdc880813#32, 0x1a300893#32, 0x00b00f93#32, 0x0006b283#32,
  0x0007b303#32, 0x00083383#32, 0x03f383b3#32, 0x00730e33#32, 0x03c28eb3#32, 0x03c2bf33#32, 0x01d585b3#32, 0x01d5beb3#32,
  0x01e60633#32, 0x01d60633#32, 0x00b53823#32, 0x00c53c23#32, 0x00073283#32, 0x03f282b3#32, 0x02628eb3#32, 0x0262bf33#32,
  0x01d585b3#32, 0x01d5beb3#32, 0x01e60633#32, 0x01d60633#32, 0x02b53023#32, 0x02c53423#32, 0x02050513#32, 0x00868693#32,
  0x00870713#32, 0xff878793#32, 0xff880813#32, 0xfff88893#32, 0xf80896e3#32, 0x00008067#32
]
theorem codeAt_VF_build_cum_a : CodeAt verifyImage 0x1734#64 CODE_build_cum_a := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 461).take 46 = CODE_build_cum_a := by decide +kernel
  exact h ▸ List.take_prefix 46 (verifyImage.code.drop 461)
def CODE_unrank_wots_mitm : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x010002b7#32, 0xbf028293#32,
  0x00751313#32, 0x006282b3#32, 0x0182b403#32, 0x0202b483#32, 0x0282b903#32, 0x0602b983#32, 0x0682ba03#32, 0x41440ab3#32,
  0xffe48b13#32, 0x00200313#32, 0x0a650e63#32, 0x00000293#32, 0x34600313#32, 0x000403b7#32, 0x40530e33#32, 0x00100e93#32,
  0x03de0c63#32, 0x00628e33#32, 0x001e5e13#32, 0x004e1e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01f66a63#32,
  0x01f61463#32, 0x01e5e663#32, 0x000e0293#32, 0xfcdff06f#32, 0x000e0313#32, 0xfc5ff06f#32, 0x0012db93#32, 0x0012fc13#32,
  0x00429e93#32, 0x01d38eb3#32, 0x000ebf03#32, 0x008ebf83#32, 0x01e5be33#32, 0x41e58533#32, 0x41f605b3#32, 0x41c585b3#32,
  0x417902b3#32, 0x00026337#32, 0x20030313#32, 0x00329393#32, 0x00730333#32, 0x00033603#32, 0x0e0c1c63#32, 0x416282b3#32,
  0x00329293#32, 0x00024337#32, 0x20030313#32, 0x00530333#32, 0x00033383#32, 0x00b00e13#32, 0x03c383b3#32, 0x00760633#32,
  0x0d00006f#32, 0x00000b93#32, 0x0003c2b7#32, 0x20028293#32, 0x0003a337#32, 0x06030313#32, 0x0003f3b7#32, 0x07838393#32,
  0x0003de37#32, 0xed8e0e13#32, 0x0002b683#32, 0x0003b703#32, 0x000e3783#32, 0x00b00813#32, 0x030787b3#32, 0x00f707b3#32,
  0x02f68833#32, 0x02f6b8b3#32, 0x07166263#32, 0x01161463#32, 0x0505ee63#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32,
  0x41d60633#32, 0x00033683#32, 0x00a00813#32, 0x030686b3#32, 0x02e68833#32, 0x02e6b8b3#32, 0x05166463#32, 0x01161463#32,
  0x0505e063#32, 0x0105beb3#32, 0x410585b3#32, 0x41160633#32, 0x41d60633#32, 0x001b8b93#32, 0x00828293#32, 0x00830313#32,
  0xff838393#32, 0xff8e0e13#32, 0xf81ff06f#32, 0x00000c13#32, 0x00058513#32, 0x00060593#32, 0x00078613#32, 0x0140006f#32,
  0x00100c13#32, 0x00058513#32, 0x00060593#32, 0x00070613#32, 0x961ff0ef#32, 0x00050c93#32, 0x00060d13#32, 0x000b8513#32,
  0x000c0593#32, 0x00000613#32, 0x00001db7#32, 0x260d8d93#32, 0x40ca06b3#32, 0xfff68693#32, 0x00d69293#32, 0x005982b3#32,
  0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32, 0x40730333#32, 0x00000713#32,
  0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cce663#32, 0x41cc8cb3#32, 0x02c0006f#32, 0x00000593#32, 0x0340006f#32,
  0x00059663#32, 0x0002be03#32, 0x0100006f#32, 0x00068a63#32, 0x00033e03#32, 0x02de0e33#32, 0x01ccec63#32, 0x41cc8cb3#32,
  0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32, 0x00361e93#32, 0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32,
  0x00160613#32, 0xf74666e3#32, 0x41790533#32, 0x00100293#32, 0x418285b3#32, 0x00000613#32, 0x40ca86b3#32, 0xfff68693#32,
  0x00d69293#32, 0x005982b3#32, 0x20028293#32, 0x00351313#32, 0x006282b3#32, 0x000023b7#32, 0x40728333#32, 0x003b1393#32,
  0x40730333#32, 0x00000713#32, 0x03671063#32, 0x02058e63#32, 0x0002be03#32, 0x01cd6663#32, 0x41cd0d33#32, 0x02c0006f#32,
  0x00000593#32, 0x0340006f#32, 0x0002be03#32, 0x00058a63#32, 0x00068863#32, 0x00033e83#32, 0x02de8eb3#32, 0x01de0e33#32
] ++
[
  0x01cd6c63#32, 0x41cd0d33#32, 0x00170713#32, 0xff828293#32, 0xff830313#32, 0xfb5ff06f#32, 0x00ca0eb3#32, 0x003e9e93#32,
  0x01dd8eb3#32, 0x00eeb023#32, 0x40e50533#32, 0x00160613#32, 0xf75664e3#32, 0x01600293#32, 0x00540463#32, 0x0a0db423#32,
  0x00000293#32, 0x00000313#32, 0x00329393#32, 0x007d83b3#32, 0x0003be03#32, 0x016e0863#32, 0x00128293#32, 0xfe82e6e3#32,
  0x0080006f#32, 0x00028313#32, 0x0a6db823#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32,
  0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32,
  0x07010113#32, 0x00008067#32
]
theorem codeAt_VF_unrank_wots_mitm : CodeAt verifyImage 0x17ec#64 CODE_unrank_wots_mitm := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 507).take 242 = CODE_unrank_wots_mitm := by decide +kernel
  exact h ▸ List.take_prefix 242 (verifyImage.code.drop 507)
def CODE_load_le_bytes : List (BitVec 32) := [
  0x00000293#32, 0x00000313#32, 0x00b503b3#32, 0x00054e03#32, 0x006e1e33#32, 0x01c2e2b3#32, 0x00830313#32, 0x00150513#32,
  0xfe7566e3#32, 0x00028513#32, 0x00008067#32
]
theorem codeAt_VF_load_le_bytes : CodeAt verifyImage 0x1bb4#64 CODE_load_le_bytes := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 749).take 11 = CODE_load_le_bytes := by decide +kernel
  exact h ▸ List.take_prefix 11 (verifyImage.code.drop 749)
def CODE_load_le_15 : List (BitVec 32) := [
  0x00054283#32, 0x00154303#32, 0x00831313#32, 0x0062e2b3#32, 0x00254303#32, 0x01031313#32, 0x0062e2b3#32, 0x00354303#32,
  0x01831313#32, 0x0062e2b3#32, 0x00454303#32, 0x02031313#32, 0x0062e2b3#32, 0x00554303#32, 0x02831313#32, 0x0062e2b3#32,
  0x00654303#32, 0x03031313#32, 0x0062e2b3#32, 0x00754303#32, 0x03831313#32, 0x0062e2b3#32, 0x00854583#32, 0x00954303#32,
  0x00831313#32, 0x0065e5b3#32, 0x00a54303#32, 0x01031313#32, 0x0065e5b3#32, 0x00b54303#32, 0x01831313#32, 0x0065e5b3#32,
  0x00c54303#32, 0x02031313#32, 0x0065e5b3#32, 0x00d54303#32, 0x02831313#32, 0x0065e5b3#32, 0x00e54303#32, 0x03031313#32,
  0x0065e5b3#32, 0x00028513#32, 0x00008067#32
]
theorem codeAt_VF_load_le_15 : CodeAt verifyImage 0x1be0#64 CODE_load_le_15 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 760).take 43 = CODE_load_le_15 := by decide +kernel
  exact h ▸ List.take_prefix 43 (verifyImage.code.drop 760)
def CODE_divmod_limbs32 : List (BitVec 32) := [
  0x00002337#32, 0x80030313#32, 0xfff58293#32, 0x00329293#32, 0x005302b3#32, 0x00000393#32, 0x0002be03#32, 0x02039393#32,
  0x01c3e3b3#32, 0x02a3deb3#32, 0x02a3f3b3#32, 0x01d2b023#32, 0xff828293#32, 0xfe62f2e3#32, 0x00038513#32, 0x00008067#32
]
theorem codeAt_VF_divmod_limbs32 : CodeAt verifyImage 0x1c8c#64 CODE_divmod_limbs32 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 803).take 16 = CODE_divmod_limbs32 := by decide +kernel
  exact h ▸ List.take_prefix 16 (verifyImage.code.drop 803)
def CODE_unpack_sig : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x00001437#32, 0xab240413#32, 0x000024b7#32, 0x80048493#32, 0x00002937#32, 0x95890913#32,
  0x00040513#32, 0x00400593#32, 0xea1ff0ef#32, 0x00a4b023#32, 0x00440413#32, 0x00848493#32, 0xff24e4e3#32, 0x00040513#32,
  0x00200593#32, 0xe85ff0ef#32, 0x00a4b023#32, 0x00000413#32, 0x00a00493#32, 0x01000937#32, 0xfb090913#32, 0x000029b7#32,
  0xa0098993#32, 0x00341293#32, 0x00590333#32, 0x00033503#32, 0x02c00593#32, 0xf2dff0ef#32, 0x00341293#32, 0x00598333#32,
  0x00a33023#32, 0x00140413#32, 0xfc946ee3#32, 0x00d59537#32, 0x5d150513#32, 0x02800593#32, 0xf09ff0ef#32, 0x0f100293#32,
  0x02557333#32, 0x02555533#32, 0x0469b823#32, 0x02557333#32, 0x02555533#32, 0x0469bc23#32, 0x06a9b023#32, 0x0000e537#32,
  0x2e150513#32, 0x02800593#32, 0xed9ff0ef#32, 0x0f100293#32, 0x02557333#32, 0x02555533#32, 0x0669b423#32, 0x06a9b823#32,
  0x00000413#32, 0x02900493#32, 0x07898913#32, 0x2e5c4a37#32, 0xae1a0a13#32, 0x02700593#32, 0x00a00293#32, 0x02546663#32,
  0x01e00593#32, 0x01400293#32, 0x02546063#32, 0x01400593#32, 0x01e00293#32, 0x00546a63#32, 0x00b00593#32, 0x02800293#32,
  0x00546463#32, 0x00200593#32, 0x000a0513#32, 0xe75ff0ef#32, 0x0a700293#32, 0x02557333#32, 0x02555533#32, 0x00693023#32,
  0x02557333#32, 0x02555533#32, 0x00693423#32, 0x02557333#32, 0x02555533#32, 0x00693823#32, 0x00a93c23#32, 0x02090913#32,
  0x00140413#32, 0xf89468e3#32, 0x00007537#32, 0xcf150513#32, 0x00100593#32, 0xe2dff0ef#32, 0x0a700293#32, 0x02557333#32,
  0x02555533#32, 0x5869bc23#32, 0x5aa9b023#32, 0x000022b7#32, 0x80028293#32, 0x0002b303#32, 0x1c031663#32, 0x000012b7#32,
  0x07028293#32, 0x0009b303#32, 0x0062b023#32, 0x0089b303#32, 0x0062b423#32, 0x0109b303#32, 0x0062b823#32, 0x0189b303#32,
  0x0062bc23#32, 0x0489ba83#32, 0x00001437#32, 0xa9640413#32, 0x00040513#32, 0x00800593#32, 0xcf1ff0ef#32, 0x000012b7#32,
  0x06028293#32, 0x00a2b023#32, 0x00840513#32, 0x00400593#32, 0xcd9ff0ef#32, 0x006ad313#32, 0x00137313#32, 0x02031313#32,
  0x00656533#32, 0x000012b7#32, 0x06028293#32, 0x00a2b423#32, 0x00c40513#32, 0x00800593#32, 0xcb1ff0ef#32, 0x00050b13#32,
  0x01440513#32, 0x00800593#32, 0xca1ff0ef#32, 0x00050b93#32, 0x05000413#32, 0x00000493#32, 0x08600913#32, 0x00002a37#32,
  0x00040513#32, 0xcb1ff0ef#32, 0x00aa3023#32, 0x00058513#32, 0x04000293#32, 0x0054f663#32, 0x009b5333#32, 0x0200006f#32,
  0x08000293#32, 0x0054f863#32, 0xfc048393#32, 0x007bd333#32, 0x00c0006f#32, 0xf8048393#32, 0x007ad333#32, 0x00137313#32,
  0x03831313#32, 0x00656533#32, 0x00a48393#32, 0x00339393#32, 0x007983b3#32, 0x0003be03#32, 0x039e1e93#32, 0x01d56533#32,
  0x00aa3423#32, 0x007e5e93#32, 0x01da3823#32, 0x00f40413#32, 0x020a0a13#32, 0x00148493#32, 0xf924e4e3#32, 0x00000493#32,
  0x02500913#32, 0x00040513#32, 0xc2dff0ef#32, 0x00aa3023#32, 0x00058513#32, 0x09048393#32, 0x00339393#32, 0x007983b3#32,
  0x0003be03#32, 0x038e1e13#32, 0x01c56533#32, 0x00aa3423#32, 0x000a3823#32, 0x00f40413#32, 0x020a0a13#32, 0x00148493#32
] ++
[
  0xfd24e2e3#32, 0x00000493#32, 0x00500913#32, 0x00001a37#32, 0x090a0a13#32, 0x00040513#32, 0x00800593#32, 0xbadff0ef#32,
  0x00aa3023#32, 0x00840513#32, 0x00500593#32, 0xb9dff0ef#32, 0x00448393#32, 0x00339393#32, 0x007983b3#32, 0x0003be03#32,
  0x028e1e13#32, 0x01c56533#32, 0x00aa3423#32, 0x00d40413#32, 0x010a0a13#32, 0x00148493#32, 0xfb24eee3#32, 0x00100513#32,
  0x0080006f#32, 0x00000513#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x05010113#32, 0x00008067#32
]
theorem codeAt_VF_unpack_sig : CodeAt verifyImage 0x1ccc#64 CODE_unpack_sig := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 819).take 237 = CODE_unpack_sig := by decide +kernel
  exact h ▸ List.take_prefix 237 (verifyImage.code.drop 819)
def CODE_bgs_verify : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x000012b7#32, 0x0e028293#32,
  0x0002b403#32, 0x00b00493#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00100513#32, 0x00400a93#32, 0x00049663#32,
  0x00000513#32, 0x0140006f#32, 0x00b00293#32, 0x00549663#32, 0x00200513#32, 0x00200a93#32, 0x06a13423#32, 0x000012b7#32,
  0x1e028293#32, 0x00349313#32, 0x006282b3#32, 0x0002b583#32, 0x00001637#32, 0x24060613#32, 0xa6cff0ef#32, 0x00349293#32,
  0x00001337#32, 0x18030313#32, 0x00530333#32, 0x00033b03#32, 0x00001337#32, 0x12030313#32, 0x00530333#32, 0x00033b83#32,
  0x030b1393#32, 0x00746c33#32, 0x00b00293#32, 0x04549a63#32, 0x000022b7#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x2000b6b7#32, 0x30068693#32, 0x010b9293#32, 0x0056e6b3#32, 0x000c0713#32, 0x000012b7#32, 0x24028293#32, 0x0102b803#32,
  0x01400313#32, 0x410307b3#32, 0x00100893#32, 0x898ff0ef#32, 0x00050913#32, 0x00058993#32, 0x00060a13#32, 0x04c0006f#32,
  0x40000513#32, 0x00c49293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x000c0593#32, 0x00000613#32, 0x00000693#32,
  0x00000713#32, 0x00090793#32, 0x00098813#32, 0x000a0893#32, 0x804ff0ef#32, 0x0a700693#32, 0xf99fe0ef#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x00000c93#32, 0x419a8d33#32, 0xfffd0d13#32, 0x06813283#32, 0x00329293#32, 0x01000337#32,
  0xe3030313#32, 0x005302b3#32, 0x01a282b3#32, 0x0002cd83#32, 0x00090513#32, 0x00098593#32, 0x000a0613#32, 0x30000693#32,
  0x00c49293#32, 0x0056e6b3#32, 0x010b9293#32, 0x0056e6b3#32, 0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32, 0x00000793#32,
  0x000d8813#32, 0x00000893#32, 0xfddfe0ef#32, 0x06a13823#32, 0x06b13c23#32, 0x08c13023#32, 0x00249293#32, 0x00528293#32,
  0x01a282b3#32, 0x00529293#32, 0x00002337#32, 0x005302b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x001bc393#32,
  0x30000693#32, 0x00c49293#32, 0x0056e6b3#32, 0x01039293#32, 0x0056e6b3#32, 0x01cd1293#32, 0x0056e6b3#32, 0x000c0713#32,
  0x000012b7#32, 0x24028293#32, 0x003d1313#32, 0x006282b3#32, 0x0002b803#32, 0x410d87b3#32, 0x00000893#32, 0xf69fe0ef#32,
  0x001bf293#32, 0x02029063#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0x07013603#32, 0x07813683#32, 0x08013703#32,
  0x01c0006f#32, 0x00060713#32, 0x00058693#32, 0x00050613#32, 0x07013783#32, 0x07813803#32, 0x08013883#32, 0x001bdb93#32,
  0x50000513#32, 0x00c49293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x01cd1293#32, 0x00556533#32, 0x000c0593#32,
  0xeb5fe0ef#32, 0x01a4e2b3#32, 0x00029663#32, 0xe75fe0ef#32, 0x00c0006f#32, 0x0a700693#32, 0xe39fe0ef#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x001c8c93#32, 0xeb5ce0e3#32, 0xfff48493#32, 0xd804d0e3#32, 0x000012b7#32, 0x11028293#32,
  0x0002bb83#32, 0x00000c93#32, 0x00300a93#32, 0x00003b37#32, 0x0c0b0b13#32, 0x005c9293#32, 0x005b02b3#32, 0x001bf313#32,
  0x02031063#32, 0x00090613#32, 0x00098693#32, 0x000a0713#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x01c0006f#32
] ++
[
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x00090793#32, 0x00098813#32, 0x000a0893#32, 0x001bdb93#32, 0x60000513#32,
  0x010b9293#32, 0x00556533#32, 0x01cc9293#32, 0x00556533#32, 0x00040593#32, 0xe01fe0ef#32, 0xdc9fe0ef#32, 0x00050913#32,
  0x00058993#32, 0x00060a13#32, 0x001c8c93#32, 0xf95ce4e3#32, 0x060b3283#32, 0x068b3303#32, 0x070b3383#32, 0x001bfe13#32,
  0x020e1063#32, 0x00090513#32, 0x00098593#32, 0x000a0613#32, 0x00028693#32, 0x00030713#32, 0x00038793#32, 0x01c0006f#32,
  0x00028513#32, 0x00030593#32, 0x00038613#32, 0x00090693#32, 0x00098713#32, 0x000a0793#32, 0x00013083#32, 0x00813403#32,
  0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32, 0x00008067#32
]
theorem codeAt_VF_bgs_verify : CodeAt verifyImage 0x2080#64 CODE_bgs_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1056).take 253 = CODE_bgs_verify := by decide +kernel
  exact h ▸ List.take_prefix 253 (verifyImage.code.drop 1056)
-- Pilot: the replaced `ht_verify` list (word 189 jumps to `restore_byte`).
def CODE_ht_verify : List (BitVec 32) := ShrincsGolfCandidate.M167_2831.Machine.PilotLayout.CODE_ht_verify
theorem codeAt_VF_ht_verify : CodeAt verifyImage 0x2474#64 CODE_ht_verify := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1309).take 271 = CODE_ht_verify := by decide +kernel
  exact h ▸ List.take_prefix 271 (verifyImage.code.drop 1309)

/-! ### Pilot verify tail: expansion, late restoration -/
abbrev VF_PC_expand : BitVec 64 := 0x28b0#64
abbrev VF_PC_expand_byte : BitVec 64 := 0x28bc#64
abbrev VF_PC_restore_byte : BitVec 64 := 0x28d4#64
abbrev VF_PC_restore_product : BitVec 64 := 0x107c#64

def CODE_VF_expand : List (BitVec 32) := ShrincsGolfCandidate.M167_2831.Machine.PilotLayout.CODE_VF_expand
def CODE_VF_expand_byte : List (BitVec 32) :=
  ShrincsGolfCandidate.M167_2831.Machine.PilotLayout.CODE_VF_expand_byte
def CODE_VF_restore_byte : List (BitVec 32) :=
  ShrincsGolfCandidate.M167_2831.Machine.PilotLayout.CODE_VF_restore_byte
def CODE_VF_restore_product : List (BitVec 32) :=
  ShrincsGolfCandidate.M167_2831.Machine.PilotLayout.CODE_VF_restore_product

theorem codeAt_VF_expand : CodeAt verifyImage 0x28b0#64 CODE_VF_expand := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1580).take 3 = CODE_VF_expand := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1580)
theorem codeAt_VF_expand_byte : CodeAt verifyImage 0x28bc#64 CODE_VF_expand_byte := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1583).take 6 = CODE_VF_expand_byte := by decide +kernel
  exact h ▸ List.take_prefix 6 (verifyImage.code.drop 1583)
theorem codeAt_VF_restore_byte : CodeAt verifyImage 0x28d4#64 CODE_VF_restore_byte := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1589).take 6 = CODE_VF_restore_byte := by decide +kernel
  exact h ▸ List.take_prefix 6 (verifyImage.code.drop 1589)
theorem codeAt_VF_restore_product : CodeAt verifyImage 0x107c#64 CODE_VF_restore_product := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 31).take 21 = CODE_VF_restore_product := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 31)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
