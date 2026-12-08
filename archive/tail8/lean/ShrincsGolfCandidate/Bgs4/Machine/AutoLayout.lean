import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv
import ShrincsGolfCandidate.Tail7.Machine.Code

/-!
# Auto-generated RV64IM layout (`Wave 9B Tier 1B`, `S = 2,888 B`, `C = 577,600`)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.AutoLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv

/-! ## `keygenImage`: 363 words (1452 B) -/

def KG_WORDS : Nat := 378
set_option maxRecDepth 100000 in
theorem KG_WORDS_eq : keygenCode.length = KG_WORDS := by decide

def KG_PC_run_chain : BitVec 64 := 0x1050#64
def KG_PC_rc_loop : BitVec 64 := 0x1084#64
def KG_PC_rc_red : BitVec 64 := 0x10c8#64
def KG_PC_rc_done : BitVec 64 := 0x10ec#64
def KG_PC_hout_red : BitVec 64 := 0x15ac#64
def KG_PC_write_sig_node : BitVec 64 := 0x112c#64
def KG_PC_ht_build_tree : BitVec 64 := 0x1148#64
def KG_PC_hbt_leaf_loop : BitVec 64 := 0x1170#64
def KG_PC_hbt_chain_loop : BitVec 64 := 0x1190#64
def KG_PC_hbt_odd : BitVec 64 := 0x1228#64
def KG_PC_hbt_seed_ok : BitVec 64 := 0x1238#64
def KG_PC_hbt_ci_done : BitVec 64 := 0x1294#64
def KG_PC_hbt_full_chain : BitVec 64 := 0x12c4#64
def KG_PC_hbt_chain_done : BitVec 64 := 0x12d0#64
def KG_PC_hbt_wl : BitVec 64 := 0x1304#64
def KG_PC_hbt_cp : BitVec 64 := 0x133c#64
def KG_PC_hbt_zp : BitVec 64 := 0x1368#64
def KG_PC_hbt_zp_done : BitVec 64 := 0x1374#64
def KG_PC_hbt_zero_leaf : BitVec 64 := 0x1394#64
def KG_PC_hbt_leaf_ready : BitVec 64 := 0x13a0#64
def KG_PC_hbt_climb : BitVec 64 := 0x13a8#64
def KG_PC_hbt_no_auth : BitVec 64 := 0x13c4#64
def KG_PC_hbt_merge : BitVec 64 := 0x13f0#64
def KG_PC_hbt_mhash : BitVec 64 := 0x1444#64
def KG_PC_hbt_mh_go : BitVec 64 := 0x146c#64
def KG_PC_hbt_next_leaf : BitVec 64 := 0x14e4#64
def KG_PC_hbt_tree_done : BitVec 64 := 0x14ec#64
def KG_PC_hbt_pad_leaf : BitVec 64 := 0x1508#64
def KG_PC_hpl_zero : BitVec 64 := 0x1598#64

def KG_IDX_start : Nat := 0
def KG_LEN_start : Nat := 20
def KG_PC_start : BitVec 64 := 0x1000#64
def KG_CODE_start : List (BitVec 32) := (keygenCode.drop 0).take 20
set_option maxRecDepth 100000 in
theorem codeAt_KG_start : CodeAt keygenImage KG_PC_start KG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_start.toNat - 0x1000) / 4)).take KG_CODE_start.length = KG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_run_chain : Nat := 20
def KG_LEN_run_chain : Nat := 47
def KG_CODE_run_chain : List (BitVec 32) := (keygenCode.drop 20).take 47
set_option maxRecDepth 100000 in
theorem codeAt_KG_run_chain : CodeAt keygenImage KG_PC_run_chain KG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_run_chain.toNat - 0x1000) / 4)).take KG_CODE_run_chain.length = KG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hout_red : Nat := 363
def KG_LEN_hout_red : Nat := 15
def KG_CODE_hout_red : List (BitVec 32) := (keygenCode.drop 363).take 15
set_option maxRecDepth 100000 in
theorem codeAt_KG_hout_red : CodeAt keygenImage KG_PC_hout_red KG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hout_red.toNat - 0x1000) / 4)).take KG_CODE_hout_red.length = KG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_write_sig_node : Nat := 75
def KG_LEN_write_sig_node : Nat := 7
def KG_CODE_write_sig_node : List (BitVec 32) := (keygenCode.drop 75).take 7
set_option maxRecDepth 100000 in
theorem codeAt_KG_write_sig_node : CodeAt keygenImage KG_PC_write_sig_node KG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_write_sig_node.toNat - 0x1000) / 4)).take KG_CODE_write_sig_node.length = KG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_ht_build_tree : Nat := 82
def KG_LEN_ht_build_tree : Nat := 240
def KG_CODE_ht_build_tree : List (BitVec 32) := (keygenCode.drop 82).take 240
set_option maxRecDepth 100000 in
theorem codeAt_KG_ht_build_tree : CodeAt keygenImage KG_PC_ht_build_tree KG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_ht_build_tree.toNat - 0x1000) / 4)).take KG_CODE_ht_build_tree.length = KG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hbt_pad_leaf : Nat := 322
def KG_LEN_hbt_pad_leaf : Nat := 41
def KG_CODE_hbt_pad_leaf : List (BitVec 32) := (keygenCode.drop 322).take 41
set_option maxRecDepth 100000 in
theorem codeAt_KG_hbt_pad_leaf : CodeAt keygenImage KG_PC_hbt_pad_leaf KG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take KG_CODE_hbt_pad_leaf.length = KG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

theorem KG_PC_run_chain_eq_images : KG_PC_run_chain = Images.KG_PC_run_chain := rfl
theorem KG_PC_rc_loop_eq_images : KG_PC_rc_loop = Images.KG_PC_rc_loop := rfl
theorem KG_PC_rc_red_eq_images : KG_PC_rc_red = Images.KG_PC_rc_red := rfl
theorem KG_PC_rc_done_eq_images : KG_PC_rc_done = Images.KG_PC_rc_done := rfl
theorem KG_PC_hout_red_eq_images : KG_PC_hout_red = Images.KG_PC_hout_red := rfl
theorem KG_PC_write_sig_node_eq_images : KG_PC_write_sig_node = Images.KG_PC_write_sig_node := rfl
theorem KG_PC_ht_build_tree_eq_images : KG_PC_ht_build_tree = Images.KG_PC_ht_build_tree := rfl
theorem KG_PC_hbt_leaf_loop_eq_images : KG_PC_hbt_leaf_loop = Images.KG_PC_hbt_leaf_loop := rfl
theorem KG_PC_hbt_chain_loop_eq_images : KG_PC_hbt_chain_loop = Images.KG_PC_hbt_chain_loop := rfl
theorem KG_PC_hbt_odd_eq_images : KG_PC_hbt_odd = Images.KG_PC_hbt_odd := rfl
theorem KG_PC_hbt_seed_ok_eq_images : KG_PC_hbt_seed_ok = Images.KG_PC_hbt_seed_ok := rfl
theorem KG_PC_hbt_ci_done_eq_images : KG_PC_hbt_ci_done = Images.KG_PC_hbt_ci_done := rfl
theorem KG_PC_hbt_full_chain_eq_images : KG_PC_hbt_full_chain = Images.KG_PC_hbt_full_chain := rfl
theorem KG_PC_hbt_chain_done_eq_images : KG_PC_hbt_chain_done = Images.KG_PC_hbt_chain_done := rfl
theorem KG_PC_hbt_wl_eq_images : KG_PC_hbt_wl = Images.KG_PC_hbt_wl := rfl
theorem KG_PC_hbt_cp_eq_images : KG_PC_hbt_cp = Images.KG_PC_hbt_cp := rfl
theorem KG_PC_hbt_zp_eq_images : KG_PC_hbt_zp = Images.KG_PC_hbt_zp := rfl
theorem KG_PC_hbt_zp_done_eq_images : KG_PC_hbt_zp_done = Images.KG_PC_hbt_zp_done := rfl
theorem KG_PC_hbt_zero_leaf_eq_images : KG_PC_hbt_zero_leaf = Images.KG_PC_hbt_zero_leaf := rfl
theorem KG_PC_hbt_leaf_ready_eq_images : KG_PC_hbt_leaf_ready = Images.KG_PC_hbt_leaf_ready := rfl
theorem KG_PC_hbt_climb_eq_images : KG_PC_hbt_climb = Images.KG_PC_hbt_climb := rfl
theorem KG_PC_hbt_no_auth_eq_images : KG_PC_hbt_no_auth = Images.KG_PC_hbt_no_auth := rfl
theorem KG_PC_hbt_merge_eq_images : KG_PC_hbt_merge = Images.KG_PC_hbt_merge := rfl
theorem KG_PC_hbt_mhash_eq_images : KG_PC_hbt_mhash = Images.KG_PC_hbt_mhash := rfl
theorem KG_PC_hbt_mh_go_eq_images : KG_PC_hbt_mh_go = Images.KG_PC_hbt_mh_go := rfl
theorem KG_PC_hbt_next_leaf_eq_images : KG_PC_hbt_next_leaf = Images.KG_PC_hbt_next_leaf := rfl
theorem KG_PC_hbt_tree_done_eq_images : KG_PC_hbt_tree_done = Images.KG_PC_hbt_tree_done := rfl
theorem KG_PC_hbt_pad_leaf_eq_images : KG_PC_hbt_pad_leaf = Images.KG_PC_hbt_pad_leaf := rfl
theorem KG_PC_hpl_zero_eq_images : KG_PC_hpl_zero = Images.KG_PC_hpl_zero := rfl

/-! ## `signImage`: 2332 words (9328 B; Tail7, the parent's 2233 + 99) -/

def SG_WORDS : Nat := 2332
set_option maxRecDepth 100000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := by decide

def SG_PC_sign_hmsg_setup : BitVec 64 := 0x1104#64
def SG_PC_sign_hmsg_loop : BitVec 64 := 0x1134#64
def SG_PC_sign_hmsg_next : BitVec 64 := 0x1164#64
def SG_PC_sign_fail : BitVec 64 := 0x1180#64
def SG_PC_sign_reject : BitVec 64 := 0x118c#64
def SG_PC_sign_hmsg_ok : BitVec 64 := 0x11ac#64
def SG_PC_sign_bgs_layer : BitVec 64 := 0x1204#64
def SG_PC_sbl_top : BitVec 64 := 0x123c#64
def SG_PC_sbl_lf : BitVec 64 := 0x1248#64
def SG_PC_sign_bgs_tau : BitVec 64 := 0x125c#64
def SG_PC_sbt_go : BitVec 64 := 0x1270#64
def SG_PC_sbl_set_cur : BitVec 64 := 0x12a8#64
def SG_PC_sbl_next : BitVec 64 := 0x12ac#64
def SG_PC_sign_u_level : BitVec 64 := 0x12c4#64
def SG_PC_sign_u_pair : BitVec 64 := 0x12f4#64
def SG_PC_sign_u_merged : BitVec 64 := 0x13a4#64
def SG_PC_sign_ht_loop : BitVec 64 := 0x13e0#64
def SG_PC_sh_l3_sib : BitVec 64 := 0x1430#64
def SG_PC_sh_got_sib : BitVec 64 := 0x1448#64
def SG_PC_sign_hwots_loop : BitVec 64 := 0x14cc#64
def SG_PC_sign_hwots_next : BitVec 64 := 0x1504#64
def SG_PC_sign_hwots_ok : BitVec 64 := 0x1510#64
def SG_PC_sh_do_l3 : BitVec 64 := 0x1568#64
def SG_PC_sh_layer_done : BitVec 64 := 0x156c#64
def SG_PC_init_tables : BitVec 64 := 0x158c#64
def SG_PC_bgs_build_dp : BitVec 64 := 0x1840#64
def SG_PC_bdp_z : BitVec 64 := 0x184c#64
def SG_PC_bdp_m : BitVec 64 := 0x1878#64
def SG_PC_bdp_s : BitVec 64 := 0x1888#64
def SG_PC_bdp_d : BitVec 64 := 0x1890#64
def SG_PC_bdp_d_end : BitVec 64 := 0x18bc#64
def SG_PC_bgs_unrank : BitVec 64 := 0x18e4#64
def SG_PC_bu_j : BitVec 64 := 0x1908#64
def SG_PC_bu_d : BitVec 64 := 0x1914#64
def SG_PC_bu_found : BitVec 64 := 0x1944#64
def SG_PC_bgs_check_hmsg : BitVec 64 := 0x1960#64
def SG_PC_bch_fail : BitVec 64 := 0x1a18#64
def SG_PC_bgs_extract_ranks : BitVec 64 := 0x1a20#64
def SG_PC_ber_l0 : BitVec 64 := 0x1a68#64
def SG_PC_ber_l1 : BitVec 64 := 0x1a90#64
def SG_PC_ber_m : BitVec 64 := 0x1aac#64
def SG_PC_check_hwots_carry : BitVec 64 := 0x1adc#64
def SG_PC_chc_sub1 : BitVec 64 := 0x1b54#64
def SG_PC_chc_ge : BitVec 64 := 0x1b7c#64
def SG_PC_chc_ok : BitVec 64 := 0x1b90#64
def SG_PC_chc_fail : BitVec 64 := 0x1ba0#64
def SG_PC_wots_build_dp : BitVec 64 := 0x1ba8#64
def SG_PC_wbd_g1 : BitVec 64 := 0x1bec#64
def SG_PC_wbd_init : BitVec 64 := 0x1c08#64
def SG_PC_wbd_r1 : BitVec 64 := 0x1c18#64
def SG_PC_wbd_row : BitVec 64 := 0x1c50#64
def SG_PC_wbd_lim_ok : BitVec 64 := 0x1c60#64
def SG_PC_wbd_cell : BitVec 64 := 0x1c88#64
def SG_PC_wbd_pref : BitVec 64 := 0x1d34#64
def SG_PC_wbd_pno1 : BitVec 64 := 0x1d84#64
def SG_PC_divmod128_64 : BitVec 64 := 0x1dc8#64
def SG_PC_dm128_loop : BitVec 64 := 0x1dd0#64
def SG_PC_dm128_no : BitVec 64 := 0x1df0#64
def SG_PC_unrank_half0 : BitVec 64 := 0x1e04#64
def SG_PC_uh0_pos : BitVec 64 := 0x1e08#64
def SG_PC_uh0_d : BitVec 64 := 0x1e24#64
def SG_PC_uh0_skip : BitVec 64 := 0x1e34#64
def SG_PC_uh0_pick : BitVec 64 := 0x1e40#64
def SG_PC_uh0_done : BitVec 64 := 0x1e50#64
def SG_PC_unrank_half1 : BitVec 64 := 0x1e54#64
def SG_PC_uh1_sh : BitVec 64 := 0x1ea4#64
def SG_PC_uh1_ins : BitVec 64 := 0x1ebc#64
def SG_PC_wots_unrank : BitVec 64 := 0x1ee4#64
def SG_PC_wu_g1 : BitVec 64 := 0x1f58#64
def SG_PC_wu_sym : BitVec 64 := 0x1f78#64
def SG_PC_wu_mk_back : BitVec 64 := 0x1f98#64
def SG_PC_wu_bs : BitVec 64 := 0x1fb0#64
def SG_PC_wu_bs_loop : BitVec 64 := 0x1fb8#64
def SG_PC_wu_bs_lo : BitVec 64 := 0x1fe4#64
def SG_PC_wu_bs_hi : BitVec 64 := 0x1fec#64
def SG_PC_wu_bs_done : BitVec 64 := 0x1ff4#64
def SG_PC_wu_fix_back : BitVec 64 := 0x201c#64
def SG_PC_wu_have_sa : BitVec 64 := 0x2050#64
def SG_PC_wu_c1 : BitVec 64 := 0x20bc#64
def SG_PC_wu_c0 : BitVec 64 := 0x2124#64
def SG_PC_wu_c00 : BitVec 64 := 0x2178#64
def SG_PC_wu_ret : BitVec 64 := 0x2184#64
def SG_PC_run_chain : BitVec 64 := 0x21ac#64
def SG_PC_rc_loop : BitVec 64 := 0x21e0#64
def SG_PC_rc_red : BitVec 64 := 0x2224#64
def SG_PC_rc_done : BitVec 64 := 0x2248#64
def SG_PC_hout_red : BitVec 64 := 0x32a8#64
def SG_PC_write_sig_node : BitVec 64 := 0x2288#64
def SG_PC_read_sig_node : BitVec 64 := 0x22a4#64
def SG_PC_bgs_edge_guard : BitVec 64 := 0x22c0#64
def SG_PC_beg_full : BitVec 64 := 0x2328#64
def SG_PC_bgs_build_owner : BitVec 64 := 0x2344#64
def SG_PC_bbo_leaf_loop : BitVec 64 := 0x236c#64
def SG_PC_bbo_odd : BitVec 64 := 0x23fc#64
def SG_PC_bbo_seed_ok : BitVec 64 := 0x240c#64
def SG_PC_bbo_lg_go : BitVec 64 := 0x2458#64
def SG_PC_bbo_no_child : BitVec 64 := 0x24bc#64
def SG_PC_bbo_lh_go : BitVec 64 := 0x24c4#64
def SG_PC_bbo_lf_done : BitVec 64 := 0x24e8#64
def SG_PC_bbo_climb : BitVec 64 := 0x24f0#64
def SG_PC_bbo_no_st : BitVec 64 := 0x251c#64
def SG_PC_bbo_gl_go : BitVec 64 := 0x258c#64
def SG_PC_bbo_gr_go : BitVec 64 := 0x2604#64
def SG_PC_bbo_push : BitVec 64 := 0x26a4#64
def SG_PC_ht_build_tree : BitVec 64 := 0x26ec#64
def SG_PC_hbt_leaf_loop : BitVec 64 := 0x2714#64
def SG_PC_hbt_chain_loop : BitVec 64 := 0x2734#64
def SG_PC_hbt_odd : BitVec 64 := 0x27cc#64
def SG_PC_hbt_seed_ok : BitVec 64 := 0x27dc#64
def SG_PC_hbt_ci_done : BitVec 64 := 0x2838#64
def SG_PC_hbt_full_chain : BitVec 64 := 0x2868#64
def SG_PC_hbt_chain_done : BitVec 64 := 0x2874#64
def SG_PC_hbt_wl : BitVec 64 := 0x28a8#64
def SG_PC_hbt_cp : BitVec 64 := 0x28e0#64
def SG_PC_hbt_zp : BitVec 64 := 0x290c#64
def SG_PC_hbt_zp_done : BitVec 64 := 0x2918#64
def SG_PC_hbt_zero_leaf : BitVec 64 := 0x2938#64
def SG_PC_hbt_leaf_ready : BitVec 64 := 0x2944#64
def SG_PC_hbt_climb : BitVec 64 := 0x294c#64
def SG_PC_hbt_no_auth : BitVec 64 := 0x2968#64
def SG_PC_hbt_no_cache : BitVec 64 := 0x299c#64
def SG_PC_hbt_merge : BitVec 64 := 0x29c8#64
def SG_PC_hbt_mhash : BitVec 64 := 0x2a1c#64
def SG_PC_hbt_mh_go : BitVec 64 := 0x2a44#64
def SG_PC_hbt_next_leaf : BitVec 64 := 0x2abc#64
def SG_PC_hbt_tree_done : BitVec 64 := 0x2ac4#64
def SG_PC_muladd_limbs : BitVec 64 := 0x2ae0#64
def SG_PC_mal_loop : BitVec 64 := 0x2aec#64
def SG_PC_put_bits : BitVec 64 := 0x2b10#64
def SG_PC_pack_sig : BitVec 64 := 0x2b60#64
def SG_PC_ps_z : BitVec 64 := 0x2b74#64
def SG_PC_ps_hor : BitVec 64 := 0x2b88#64
def SG_PC_ps_hor_next : BitVec 64 := 0x2bf0#64
def SG_PC_ps_sq : BitVec 64 := 0x2c1c#64
def SG_PC_ps_ctr : BitVec 64 := 0x2c5c#64
def SG_PC_ps_lcp : BitVec 64 := 0x2ca0#64
def SG_PC_ps_walk : BitVec 64 := 0x2cc4#64
def SG_PC_ps_r : BitVec 64 := 0x2d20#64
def SG_PC_ps_c37 : BitVec 64 := 0x2d28#64
def SG_PC_ps_c43 : BitVec 64 := 0x2d30#64
def SG_PC_ps_c42 : BitVec 64 := 0x2d38#64
def SG_PC_ps_lo1 : BitVec 64 := 0x2d3c#64
def SG_PC_ps_cp : BitVec 64 := 0x2d68#64
def SG_PC_memo_hmsg : BitVec 64 := 0x2d8c#64
def SG_PC_mh_tc_ok : BitVec 64 := 0x2dac#64
def SG_PC_mh_skip : BitVec 64 := 0x2e04#64
def SG_PC_mh_ret : BitVec 64 := 0x2e08#64
def SG_PC_memo_reject : BitVec 64 := 0x2e10#64
def SG_PC_mr_set : BitVec 64 := 0x2e24#64
def SG_PC_mr_done : BitVec 64 := 0x2e44#64
def SG_PC_rej_cap : BitVec 64 := 0x2e48#64
def SG_PC_rc_inc : BitVec 64 := 0x2e5c#64
def SG_PC_hbt_pad_leaf : BitVec 64 := 0x2e68#64
def SG_PC_hpl_zero : BitVec 64 := 0x2ef8#64
def SG_PC_ht_build_one_leaf : BitVec 64 := 0x2f0c#64
def SG_PC_hbol_chain_loop : BitVec 64 := 0x2f28#64
def SG_PC_hbol_odd : BitVec 64 := 0x2fc0#64
def SG_PC_hbol_seed_ok : BitVec 64 := 0x2fd0#64
def SG_PC_hbol_cp : BitVec 64 := 0x3058#64
def SG_PC_hbol_zp : BitVec 64 := 0x3084#64
def SG_PC_hbol_zp_done : BitVec 64 := 0x3090#64
def SG_PC_ht_sign_l3_leaf : BitVec 64 := 0x30c0#64
def SG_PC_hsl3_chain : BitVec 64 := 0x30e0#64
def SG_PC_hsl3_odd : BitVec 64 := 0x3178#64
def SG_PC_hsl3_seed_ok : BitVec 64 := 0x3188#64
def SG_PC_hsl3_put : BitVec 64 := 0x31e0#64
def SG_PC_hsl3_auth : BitVec 64 := 0x31f4#64
def SG_PC_gamma_select_body : BitVec 64 := 0x3250#64
def SG_PC_gs_gap : BitVec 64 := 0x325c#64
def SG_PC_gs_bit : BitVec 64 := 0x3264#64
def SG_PC_gs_nz : BitVec 64 := 0x3290#64
def SG_PC_gs_ret : BitVec 64 := 0x32a4#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 355
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 355
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 355
def SG_LEN_init_tables : Nat := 173
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 355).take 173
set_option maxRecDepth 100000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length = SG_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 528
def SG_LEN_bgs_build_dp : Nat := 41
def SG_CODE_bgs_build_dp : List (BitVec 32) := (signCode.drop 528).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp.length = SG_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 569
def SG_LEN_bgs_unrank : Nat := 31
def SG_CODE_bgs_unrank : List (BitVec 32) := (signCode.drop 569).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank.length = SG_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 600
def SG_LEN_bgs_check_hmsg : Nat := 48
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := (signCode.drop 600).take 48
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg.length = SG_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 648
def SG_LEN_bgs_extract_ranks : Nat := 47
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 648).take 47
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length = SG_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_check_hwots_carry : Nat := 695
def SG_LEN_check_hwots_carry : Nat := 51
def SG_CODE_check_hwots_carry : List (BitVec 32) := (signCode.drop 695).take 51
set_option maxRecDepth 100000 in
theorem codeAt_SG_check_hwots_carry : CodeAt signImage SG_PC_check_hwots_carry SG_CODE_check_hwots_carry :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_check_hwots_carry.toNat - 0x1000) / 4)).take SG_CODE_check_hwots_carry.length = SG_CODE_check_hwots_carry
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_wots_build_dp : Nat := 746
def SG_LEN_wots_build_dp : Nat := 136
def SG_CODE_wots_build_dp : List (BitVec 32) := (signCode.drop 746).take 136
set_option maxRecDepth 100000 in
theorem codeAt_SG_wots_build_dp : CodeAt signImage SG_PC_wots_build_dp SG_CODE_wots_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_wots_build_dp.toNat - 0x1000) / 4)).take SG_CODE_wots_build_dp.length = SG_CODE_wots_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_divmod128_64 : Nat := 882
def SG_LEN_divmod128_64 : Nat := 15
def SG_CODE_divmod128_64 : List (BitVec 32) := (signCode.drop 882).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_divmod128_64 : CodeAt signImage SG_PC_divmod128_64 SG_CODE_divmod128_64 :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_divmod128_64.toNat - 0x1000) / 4)).take SG_CODE_divmod128_64.length = SG_CODE_divmod128_64
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_unrank_half0 : Nat := 897
def SG_LEN_unrank_half0 : Nat := 20
def SG_CODE_unrank_half0 : List (BitVec 32) := (signCode.drop 897).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_unrank_half0 : CodeAt signImage SG_PC_unrank_half0 SG_CODE_unrank_half0 :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_unrank_half0.toNat - 0x1000) / 4)).take SG_CODE_unrank_half0.length = SG_CODE_unrank_half0
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_unrank_half1 : Nat := 917
def SG_LEN_unrank_half1 : Nat := 36
def SG_CODE_unrank_half1 : List (BitVec 32) := (signCode.drop 917).take 36
set_option maxRecDepth 100000 in
theorem codeAt_SG_unrank_half1 : CodeAt signImage SG_PC_unrank_half1 SG_CODE_unrank_half1 :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_unrank_half1.toNat - 0x1000) / 4)).take SG_CODE_unrank_half1.length = SG_CODE_unrank_half1
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_wots_unrank : Nat := 953
def SG_LEN_wots_unrank : Nat := 178
def SG_CODE_wots_unrank : List (BitVec 32) := (signCode.drop 953).take 178
set_option maxRecDepth 100000 in
theorem codeAt_SG_wots_unrank : CodeAt signImage SG_PC_wots_unrank SG_CODE_wots_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_wots_unrank.toNat - 0x1000) / 4)).take SG_CODE_wots_unrank.length = SG_CODE_wots_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 1131
def SG_LEN_run_chain : Nat := 47
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 1131).take 47
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 2218
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 2218).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 1186
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 1186).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length = SG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 1193
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 1193).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length = SG_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 1200
def SG_LEN_bgs_edge_guard : Nat := 33
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 1200).take 33
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length = SG_CODE_bgs_edge_guard
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 1233
def SG_LEN_bgs_build_owner : Nat := 234
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 1233).take 234
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length = SG_CODE_bgs_build_owner
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 1467
def SG_LEN_ht_build_tree : Nat := 253
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 1467).take 253
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length = SG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1720
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1720).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1732
def SG_LEN_put_bits : Nat := 20
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1732).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1752
def SG_LEN_pack_sig : Nat := 139
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1752).take 139
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1891
def SG_LEN_memo_hmsg : Nat := 55
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1891).take 55
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length = SG_CODE_memo_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1946
def SG_LEN_hbt_pad_leaf : Nat := 41
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1946).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length = SG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_one_leaf : Nat := 1987
def SG_LEN_ht_build_one_leaf : Nat := 109
def SG_CODE_ht_build_one_leaf : List (BitVec 32) := (signCode.drop 1987).take 109
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_one_leaf : CodeAt signImage SG_PC_ht_build_one_leaf SG_CODE_ht_build_one_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_one_leaf.toNat - 0x1000) / 4)).take SG_CODE_ht_build_one_leaf.length = SG_CODE_ht_build_one_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_sign_l3_leaf : Nat := 2096
def SG_LEN_ht_sign_l3_leaf : Nat := 100
def SG_CODE_ht_sign_l3_leaf : List (BitVec 32) := (signCode.drop 2096).take 100
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_sign_l3_leaf : CodeAt signImage SG_PC_ht_sign_l3_leaf SG_CODE_ht_sign_l3_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_sign_l3_leaf.toNat - 0x1000) / 4)).take SG_CODE_ht_sign_l3_leaf.length = SG_CODE_ht_sign_l3_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_gamma_select_body : Nat := 2196
def SG_LEN_gamma_select_body : Nat := 22
def SG_CODE_gamma_select_body : List (BitVec 32) := (signCode.drop 2196).take 22
set_option maxRecDepth 100000 in
theorem codeAt_SG_gamma_select_body : CodeAt signImage SG_PC_gamma_select_body SG_CODE_gamma_select_body :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_gamma_select_body.toNat - 0x1000) / 4)).take SG_CODE_gamma_select_body.length = SG_CODE_gamma_select_body
      from rfl) ▸ List.take_prefix _ _⟩

theorem SG_PC_sign_hmsg_setup_eq_images : SG_PC_sign_hmsg_setup = Images.SG_PC_sign_hmsg_setup := rfl
theorem SG_PC_sign_hmsg_loop_eq_images : SG_PC_sign_hmsg_loop = Images.SG_PC_sign_hmsg_loop := rfl
theorem SG_PC_sign_hmsg_next_eq_images : SG_PC_sign_hmsg_next = Images.SG_PC_sign_hmsg_next := rfl
theorem SG_PC_sign_fail_eq_images : SG_PC_sign_fail = Images.SG_PC_sign_fail := rfl
theorem SG_PC_sign_reject_eq_images : SG_PC_sign_reject = Images.SG_PC_sign_reject := rfl
theorem SG_PC_sign_hmsg_ok_eq_images : SG_PC_sign_hmsg_ok = Images.SG_PC_sign_hmsg_ok := rfl
theorem SG_PC_sign_bgs_layer_eq_images : SG_PC_sign_bgs_layer = Images.SG_PC_sign_bgs_layer := rfl
theorem SG_PC_sbl_top_eq_images : SG_PC_sbl_top = Images.SG_PC_sbl_top := rfl
theorem SG_PC_sbl_lf_eq_images : SG_PC_sbl_lf = Images.SG_PC_sbl_lf := rfl
theorem SG_PC_sign_bgs_tau_eq_images : SG_PC_sign_bgs_tau = Images.SG_PC_sign_bgs_tau := rfl
theorem SG_PC_sbt_go_eq_images : SG_PC_sbt_go = Images.SG_PC_sbt_go := rfl
theorem SG_PC_sbl_set_cur_eq_images : SG_PC_sbl_set_cur = Images.SG_PC_sbl_set_cur := rfl
theorem SG_PC_sbl_next_eq_images : SG_PC_sbl_next = Images.SG_PC_sbl_next := rfl
theorem SG_PC_sign_u_level_eq_images : SG_PC_sign_u_level = Images.SG_PC_sign_u_level := rfl
theorem SG_PC_sign_u_pair_eq_images : SG_PC_sign_u_pair = Images.SG_PC_sign_u_pair := rfl
theorem SG_PC_sign_u_merged_eq_images : SG_PC_sign_u_merged = Images.SG_PC_sign_u_merged := rfl
theorem SG_PC_sign_ht_loop_eq_images : SG_PC_sign_ht_loop = Images.SG_PC_sign_ht_loop := rfl
theorem SG_PC_sh_l3_sib_eq_images : SG_PC_sh_l3_sib = Images.SG_PC_sh_l3_sib := rfl
theorem SG_PC_sh_got_sib_eq_images : SG_PC_sh_got_sib = Images.SG_PC_sh_got_sib := rfl
theorem SG_PC_sign_hwots_loop_eq_images : SG_PC_sign_hwots_loop = Images.SG_PC_sign_hwots_loop := rfl
theorem SG_PC_sign_hwots_next_eq_images : SG_PC_sign_hwots_next = Images.SG_PC_sign_hwots_next := rfl
theorem SG_PC_sign_hwots_ok_eq_images : SG_PC_sign_hwots_ok = Images.SG_PC_sign_hwots_ok := rfl
theorem SG_PC_sh_do_l3_eq_images : SG_PC_sh_do_l3 = Images.SG_PC_sh_do_l3 := rfl
theorem SG_PC_sh_layer_done_eq_images : SG_PC_sh_layer_done = Images.SG_PC_sh_layer_done := rfl
theorem SG_PC_init_tables_eq_images : SG_PC_init_tables = Images.SG_PC_init_tables := rfl
theorem SG_PC_bgs_build_dp_eq_images : SG_PC_bgs_build_dp = Images.SG_PC_bgs_build_dp := rfl
theorem SG_PC_bdp_z_eq_images : SG_PC_bdp_z = Images.SG_PC_bdp_z := rfl
theorem SG_PC_bdp_m_eq_images : SG_PC_bdp_m = Images.SG_PC_bdp_m := rfl
theorem SG_PC_bdp_s_eq_images : SG_PC_bdp_s = Images.SG_PC_bdp_s := rfl
theorem SG_PC_bdp_d_eq_images : SG_PC_bdp_d = Images.SG_PC_bdp_d := rfl
theorem SG_PC_bdp_d_end_eq_images : SG_PC_bdp_d_end = Images.SG_PC_bdp_d_end := rfl
theorem SG_PC_bgs_unrank_eq_images : SG_PC_bgs_unrank = Images.SG_PC_bgs_unrank := rfl
theorem SG_PC_bu_j_eq_images : SG_PC_bu_j = Images.SG_PC_bu_j := rfl
theorem SG_PC_bu_d_eq_images : SG_PC_bu_d = Images.SG_PC_bu_d := rfl
theorem SG_PC_bu_found_eq_images : SG_PC_bu_found = Images.SG_PC_bu_found := rfl
theorem SG_PC_bgs_check_hmsg_eq_images : SG_PC_bgs_check_hmsg = Images.SG_PC_bgs_check_hmsg := rfl
theorem SG_PC_bch_fail_eq_images : SG_PC_bch_fail = Images.SG_PC_bch_fail := rfl
theorem SG_PC_bgs_extract_ranks_eq_images : SG_PC_bgs_extract_ranks = Images.SG_PC_bgs_extract_ranks := rfl
theorem SG_PC_ber_l0_eq_images : SG_PC_ber_l0 = Images.SG_PC_ber_l0 := rfl
theorem SG_PC_ber_l1_eq_images : SG_PC_ber_l1 = Images.SG_PC_ber_l1 := rfl
theorem SG_PC_ber_m_eq_images : SG_PC_ber_m = Images.SG_PC_ber_m := rfl
theorem SG_PC_check_hwots_carry_eq_images : SG_PC_check_hwots_carry = Images.SG_PC_check_hwots_carry := rfl
theorem SG_PC_chc_sub1_eq_images : SG_PC_chc_sub1 = Images.SG_PC_chc_sub1 := rfl
theorem SG_PC_chc_ge_eq_images : SG_PC_chc_ge = Images.SG_PC_chc_ge := rfl
theorem SG_PC_chc_ok_eq_images : SG_PC_chc_ok = Images.SG_PC_chc_ok := rfl
theorem SG_PC_chc_fail_eq_images : SG_PC_chc_fail = Images.SG_PC_chc_fail := rfl
theorem SG_PC_wots_build_dp_eq_images : SG_PC_wots_build_dp = Images.SG_PC_wots_build_dp := rfl
theorem SG_PC_wbd_g1_eq_images : SG_PC_wbd_g1 = Images.SG_PC_wbd_g1 := rfl
theorem SG_PC_wbd_init_eq_images : SG_PC_wbd_init = Images.SG_PC_wbd_init := rfl
theorem SG_PC_wbd_r1_eq_images : SG_PC_wbd_r1 = Images.SG_PC_wbd_r1 := rfl
theorem SG_PC_wbd_row_eq_images : SG_PC_wbd_row = Images.SG_PC_wbd_row := rfl
theorem SG_PC_wbd_lim_ok_eq_images : SG_PC_wbd_lim_ok = Images.SG_PC_wbd_lim_ok := rfl
theorem SG_PC_wbd_cell_eq_images : SG_PC_wbd_cell = Images.SG_PC_wbd_cell := rfl
theorem SG_PC_wbd_pref_eq_images : SG_PC_wbd_pref = Images.SG_PC_wbd_pref := rfl
theorem SG_PC_wbd_pno1_eq_images : SG_PC_wbd_pno1 = Images.SG_PC_wbd_pno1 := rfl
theorem SG_PC_divmod128_64_eq_images : SG_PC_divmod128_64 = Images.SG_PC_divmod128_64 := rfl
theorem SG_PC_dm128_loop_eq_images : SG_PC_dm128_loop = Images.SG_PC_dm128_loop := rfl
theorem SG_PC_dm128_no_eq_images : SG_PC_dm128_no = Images.SG_PC_dm128_no := rfl
theorem SG_PC_unrank_half0_eq_images : SG_PC_unrank_half0 = Images.SG_PC_unrank_half0 := rfl
theorem SG_PC_uh0_pos_eq_images : SG_PC_uh0_pos = Images.SG_PC_uh0_pos := rfl
theorem SG_PC_uh0_d_eq_images : SG_PC_uh0_d = Images.SG_PC_uh0_d := rfl
theorem SG_PC_uh0_skip_eq_images : SG_PC_uh0_skip = Images.SG_PC_uh0_skip := rfl
theorem SG_PC_uh0_pick_eq_images : SG_PC_uh0_pick = Images.SG_PC_uh0_pick := rfl
theorem SG_PC_uh0_done_eq_images : SG_PC_uh0_done = Images.SG_PC_uh0_done := rfl
theorem SG_PC_unrank_half1_eq_images : SG_PC_unrank_half1 = Images.SG_PC_unrank_half1 := rfl
theorem SG_PC_uh1_sh_eq_images : SG_PC_uh1_sh = Images.SG_PC_uh1_sh := rfl
theorem SG_PC_uh1_ins_eq_images : SG_PC_uh1_ins = Images.SG_PC_uh1_ins := rfl
theorem SG_PC_wots_unrank_eq_images : SG_PC_wots_unrank = Images.SG_PC_wots_unrank := rfl
theorem SG_PC_wu_g1_eq_images : SG_PC_wu_g1 = Images.SG_PC_wu_g1 := rfl
theorem SG_PC_wu_sym_eq_images : SG_PC_wu_sym = Images.SG_PC_wu_sym := rfl
theorem SG_PC_wu_mk_back_eq_images : SG_PC_wu_mk_back = Images.SG_PC_wu_mk_back := rfl
theorem SG_PC_wu_bs_eq_images : SG_PC_wu_bs = Images.SG_PC_wu_bs := rfl
theorem SG_PC_wu_bs_loop_eq_images : SG_PC_wu_bs_loop = Images.SG_PC_wu_bs_loop := rfl
theorem SG_PC_wu_bs_lo_eq_images : SG_PC_wu_bs_lo = Images.SG_PC_wu_bs_lo := rfl
theorem SG_PC_wu_bs_hi_eq_images : SG_PC_wu_bs_hi = Images.SG_PC_wu_bs_hi := rfl
theorem SG_PC_wu_bs_done_eq_images : SG_PC_wu_bs_done = Images.SG_PC_wu_bs_done := rfl
theorem SG_PC_wu_fix_back_eq_images : SG_PC_wu_fix_back = Images.SG_PC_wu_fix_back := rfl
theorem SG_PC_wu_have_sa_eq_images : SG_PC_wu_have_sa = Images.SG_PC_wu_have_sa := rfl
theorem SG_PC_wu_c1_eq_images : SG_PC_wu_c1 = Images.SG_PC_wu_c1 := rfl
theorem SG_PC_wu_c0_eq_images : SG_PC_wu_c0 = Images.SG_PC_wu_c0 := rfl
theorem SG_PC_wu_c00_eq_images : SG_PC_wu_c00 = Images.SG_PC_wu_c00 := rfl
theorem SG_PC_wu_ret_eq_images : SG_PC_wu_ret = Images.SG_PC_wu_ret := rfl
theorem SG_PC_run_chain_eq_images : SG_PC_run_chain = Images.SG_PC_run_chain := rfl
theorem SG_PC_rc_loop_eq_images : SG_PC_rc_loop = Images.SG_PC_rc_loop := rfl
theorem SG_PC_rc_red_eq_images : SG_PC_rc_red = Images.SG_PC_rc_red := rfl
theorem SG_PC_rc_done_eq_images : SG_PC_rc_done = Images.SG_PC_rc_done := rfl
theorem SG_PC_hout_red_eq_images : SG_PC_hout_red = Images.SG_PC_hout_red := rfl
theorem SG_PC_write_sig_node_eq_images : SG_PC_write_sig_node = Images.SG_PC_write_sig_node := rfl
theorem SG_PC_read_sig_node_eq_images : SG_PC_read_sig_node = Images.SG_PC_read_sig_node := rfl
theorem SG_PC_bgs_edge_guard_eq_images : SG_PC_bgs_edge_guard = Images.SG_PC_bgs_edge_guard := rfl
theorem SG_PC_beg_full_eq_images : SG_PC_beg_full = Images.SG_PC_beg_full := rfl
theorem SG_PC_bgs_build_owner_eq_images : SG_PC_bgs_build_owner = Images.SG_PC_bgs_build_owner := rfl
theorem SG_PC_bbo_leaf_loop_eq_images : SG_PC_bbo_leaf_loop = Images.SG_PC_bbo_leaf_loop := rfl
theorem SG_PC_bbo_odd_eq_images : SG_PC_bbo_odd = Images.SG_PC_bbo_odd := rfl
theorem SG_PC_bbo_seed_ok_eq_images : SG_PC_bbo_seed_ok = Images.SG_PC_bbo_seed_ok := rfl
theorem SG_PC_bbo_lg_go_eq_images : SG_PC_bbo_lg_go = Images.SG_PC_bbo_lg_go := rfl
theorem SG_PC_bbo_no_child_eq_images : SG_PC_bbo_no_child = Images.SG_PC_bbo_no_child := rfl
theorem SG_PC_bbo_lh_go_eq_images : SG_PC_bbo_lh_go = Images.SG_PC_bbo_lh_go := rfl
theorem SG_PC_bbo_lf_done_eq_images : SG_PC_bbo_lf_done = Images.SG_PC_bbo_lf_done := rfl
theorem SG_PC_bbo_climb_eq_images : SG_PC_bbo_climb = Images.SG_PC_bbo_climb := rfl
theorem SG_PC_bbo_no_st_eq_images : SG_PC_bbo_no_st = Images.SG_PC_bbo_no_st := rfl
theorem SG_PC_bbo_gl_go_eq_images : SG_PC_bbo_gl_go = Images.SG_PC_bbo_gl_go := rfl
theorem SG_PC_bbo_gr_go_eq_images : SG_PC_bbo_gr_go = Images.SG_PC_bbo_gr_go := rfl
theorem SG_PC_bbo_push_eq_images : SG_PC_bbo_push = Images.SG_PC_bbo_push := rfl
theorem SG_PC_ht_build_tree_eq_images : SG_PC_ht_build_tree = Images.SG_PC_ht_build_tree := rfl
theorem SG_PC_hbt_leaf_loop_eq_images : SG_PC_hbt_leaf_loop = Images.SG_PC_hbt_leaf_loop := rfl
theorem SG_PC_hbt_chain_loop_eq_images : SG_PC_hbt_chain_loop = Images.SG_PC_hbt_chain_loop := rfl
theorem SG_PC_hbt_odd_eq_images : SG_PC_hbt_odd = Images.SG_PC_hbt_odd := rfl
theorem SG_PC_hbt_seed_ok_eq_images : SG_PC_hbt_seed_ok = Images.SG_PC_hbt_seed_ok := rfl
theorem SG_PC_hbt_ci_done_eq_images : SG_PC_hbt_ci_done = Images.SG_PC_hbt_ci_done := rfl
theorem SG_PC_hbt_full_chain_eq_images : SG_PC_hbt_full_chain = Images.SG_PC_hbt_full_chain := rfl
theorem SG_PC_hbt_chain_done_eq_images : SG_PC_hbt_chain_done = Images.SG_PC_hbt_chain_done := rfl
theorem SG_PC_hbt_wl_eq_images : SG_PC_hbt_wl = Images.SG_PC_hbt_wl := rfl
theorem SG_PC_hbt_cp_eq_images : SG_PC_hbt_cp = Images.SG_PC_hbt_cp := rfl
theorem SG_PC_hbt_zp_eq_images : SG_PC_hbt_zp = Images.SG_PC_hbt_zp := rfl
theorem SG_PC_hbt_zp_done_eq_images : SG_PC_hbt_zp_done = Images.SG_PC_hbt_zp_done := rfl
theorem SG_PC_hbt_zero_leaf_eq_images : SG_PC_hbt_zero_leaf = Images.SG_PC_hbt_zero_leaf := rfl
theorem SG_PC_hbt_leaf_ready_eq_images : SG_PC_hbt_leaf_ready = Images.SG_PC_hbt_leaf_ready := rfl
theorem SG_PC_hbt_climb_eq_images : SG_PC_hbt_climb = Images.SG_PC_hbt_climb := rfl
theorem SG_PC_hbt_no_auth_eq_images : SG_PC_hbt_no_auth = Images.SG_PC_hbt_no_auth := rfl
theorem SG_PC_hbt_no_cache_eq_images : SG_PC_hbt_no_cache = Images.SG_PC_hbt_no_cache := rfl
theorem SG_PC_hbt_merge_eq_images : SG_PC_hbt_merge = Images.SG_PC_hbt_merge := rfl
theorem SG_PC_hbt_mhash_eq_images : SG_PC_hbt_mhash = Images.SG_PC_hbt_mhash := rfl
theorem SG_PC_hbt_mh_go_eq_images : SG_PC_hbt_mh_go = Images.SG_PC_hbt_mh_go := rfl
theorem SG_PC_hbt_next_leaf_eq_images : SG_PC_hbt_next_leaf = Images.SG_PC_hbt_next_leaf := rfl
theorem SG_PC_hbt_tree_done_eq_images : SG_PC_hbt_tree_done = Images.SG_PC_hbt_tree_done := rfl
theorem SG_PC_muladd_limbs_eq_images : SG_PC_muladd_limbs = Images.SG_PC_muladd_limbs := rfl
theorem SG_PC_mal_loop_eq_images : SG_PC_mal_loop = Images.SG_PC_mal_loop := rfl
theorem SG_PC_put_bits_eq_images : SG_PC_put_bits = Images.SG_PC_put_bits := rfl
theorem SG_PC_pack_sig_eq_images : SG_PC_pack_sig = Images.SG_PC_pack_sig := rfl
theorem SG_PC_ps_z_eq_images : SG_PC_ps_z = Images.SG_PC_ps_z := rfl
theorem SG_PC_ps_hor_eq_images : SG_PC_ps_hor = Images.SG_PC_ps_hor := rfl
theorem SG_PC_ps_hor_next_eq_images : SG_PC_ps_hor_next = Images.SG_PC_ps_hor_next := rfl
theorem SG_PC_ps_sq_eq_images : SG_PC_ps_sq = Images.SG_PC_ps_sq := rfl
theorem SG_PC_ps_ctr_eq_images : SG_PC_ps_ctr = Images.SG_PC_ps_ctr := rfl
theorem SG_PC_ps_lcp_eq_images : SG_PC_ps_lcp = Images.SG_PC_ps_lcp := rfl
theorem SG_PC_ps_walk_eq_images : SG_PC_ps_walk = Images.SG_PC_ps_walk := rfl
theorem SG_PC_ps_r_eq_images : SG_PC_ps_r = Images.SG_PC_ps_r := rfl
theorem SG_PC_ps_c37_eq_images : SG_PC_ps_c37 = Images.SG_PC_ps_c37 := rfl
theorem SG_PC_ps_c43_eq_images : SG_PC_ps_c43 = Images.SG_PC_ps_c43 := rfl
theorem SG_PC_ps_c42_eq_images : SG_PC_ps_c42 = Images.SG_PC_ps_c42 := rfl
theorem SG_PC_ps_lo1_eq_images : SG_PC_ps_lo1 = Images.SG_PC_ps_lo1 := rfl
theorem SG_PC_ps_cp_eq_images : SG_PC_ps_cp = Images.SG_PC_ps_cp := rfl
theorem SG_PC_memo_hmsg_eq_images : SG_PC_memo_hmsg = Images.SG_PC_memo_hmsg := rfl
theorem SG_PC_mh_tc_ok_eq_images : SG_PC_mh_tc_ok = Images.SG_PC_mh_tc_ok := rfl
theorem SG_PC_mh_skip_eq_images : SG_PC_mh_skip = Images.SG_PC_mh_skip := rfl
theorem SG_PC_mh_ret_eq_images : SG_PC_mh_ret = Images.SG_PC_mh_ret := rfl
theorem SG_PC_memo_reject_eq_images : SG_PC_memo_reject = Images.SG_PC_memo_reject := rfl
theorem SG_PC_mr_set_eq_images : SG_PC_mr_set = Images.SG_PC_mr_set := rfl
theorem SG_PC_mr_done_eq_images : SG_PC_mr_done = Images.SG_PC_mr_done := rfl
theorem SG_PC_rej_cap_eq_images : SG_PC_rej_cap = Images.SG_PC_rej_cap := rfl
theorem SG_PC_rc_inc_eq_images : SG_PC_rc_inc = Images.SG_PC_rc_inc := rfl
theorem SG_PC_hbt_pad_leaf_eq_images : SG_PC_hbt_pad_leaf = Images.SG_PC_hbt_pad_leaf := rfl
theorem SG_PC_hpl_zero_eq_images : SG_PC_hpl_zero = Images.SG_PC_hpl_zero := rfl
theorem SG_PC_ht_build_one_leaf_eq_images : SG_PC_ht_build_one_leaf = Images.SG_PC_ht_build_one_leaf := rfl
theorem SG_PC_hbol_chain_loop_eq_images : SG_PC_hbol_chain_loop = Images.SG_PC_hbol_chain_loop := rfl
theorem SG_PC_hbol_odd_eq_images : SG_PC_hbol_odd = Images.SG_PC_hbol_odd := rfl
theorem SG_PC_hbol_seed_ok_eq_images : SG_PC_hbol_seed_ok = Images.SG_PC_hbol_seed_ok := rfl
theorem SG_PC_hbol_cp_eq_images : SG_PC_hbol_cp = Images.SG_PC_hbol_cp := rfl
theorem SG_PC_hbol_zp_eq_images : SG_PC_hbol_zp = Images.SG_PC_hbol_zp := rfl
theorem SG_PC_hbol_zp_done_eq_images : SG_PC_hbol_zp_done = Images.SG_PC_hbol_zp_done := rfl
theorem SG_PC_ht_sign_l3_leaf_eq_images : SG_PC_ht_sign_l3_leaf = Images.SG_PC_ht_sign_l3_leaf := rfl
theorem SG_PC_hsl3_chain_eq_images : SG_PC_hsl3_chain = Images.SG_PC_hsl3_chain := rfl
theorem SG_PC_hsl3_odd_eq_images : SG_PC_hsl3_odd = Images.SG_PC_hsl3_odd := rfl
theorem SG_PC_hsl3_seed_ok_eq_images : SG_PC_hsl3_seed_ok = Images.SG_PC_hsl3_seed_ok := rfl
theorem SG_PC_hsl3_put_eq_images : SG_PC_hsl3_put = Images.SG_PC_hsl3_put := rfl
theorem SG_PC_hsl3_auth_eq_images : SG_PC_hsl3_auth = Images.SG_PC_hsl3_auth := rfl
theorem SG_PC_gamma_select_body_eq_images : SG_PC_gamma_select_body = Images.SG_PC_gamma_select_body := rfl
theorem SG_PC_gs_gap_eq_images : SG_PC_gs_gap = Images.SG_PC_gs_gap := rfl
theorem SG_PC_gs_bit_eq_images : SG_PC_gs_bit = Images.SG_PC_gs_bit := rfl
theorem SG_PC_gs_nz_eq_images : SG_PC_gs_nz = Images.SG_PC_gs_nz := rfl
theorem SG_PC_gs_ret_eq_images : SG_PC_gs_ret = Images.SG_PC_gs_ret := rfl

/-! ## `verifyImage`: 1710 words (6840 B; Tail7, the parent's 1660 + 50) -/

def VR_WORDS : Nat := 1710
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide

def VR_PC_ver_bgs_layer : BitVec 64 := 0x10ec#64
def VR_PC_vbl_top : BitVec 64 := 0x1120#64
def VR_PC_vbl_lf : BitVec 64 := 0x1128#64
def VR_PC_vbl_lh_done : BitVec 64 := 0x11f8#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x1200#64
def VR_PC_vbc_right : BitVec 64 := 0x12cc#64
def VR_PC_vbc_hdr : BitVec 64 := 0x12e4#64
def VR_PC_ver_u_loop : BitVec 64 := 0x136c#64
def VR_PC_vu_go : BitVec 64 := 0x1394#64
def VR_PC_vu_right : BitVec 64 := 0x13bc#64
def VR_PC_vu_hdr : BitVec 64 := 0x13d4#64
def VR_PC_vu_done : BitVec 64 := 0x1438#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x143c#64
def VR_PC_ver_fail : BitVec 64 := 0x15bc#64
def VR_PC_init_tables : BitVec 64 := 0x15c8#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x187c#64
def VR_PC_bdp_z : BitVec 64 := 0x1888#64
def VR_PC_bdp_m : BitVec 64 := 0x18b4#64
def VR_PC_bdp_s : BitVec 64 := 0x18c4#64
def VR_PC_bdp_d : BitVec 64 := 0x18cc#64
def VR_PC_bdp_d_end : BitVec 64 := 0x18f8#64
def VR_PC_bgs_unrank : BitVec 64 := 0x1920#64
def VR_PC_bu_j : BitVec 64 := 0x1944#64
def VR_PC_bu_d : BitVec 64 := 0x1950#64
def VR_PC_bu_found : BitVec 64 := 0x1980#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x199c#64
def VR_PC_bch_fail : BitVec 64 := 0x1a54#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x1a5c#64
def VR_PC_ber_l0 : BitVec 64 := 0x1aa4#64
def VR_PC_ber_l1 : BitVec 64 := 0x1acc#64
def VR_PC_ber_m : BitVec 64 := 0x1ae8#64
def VR_PC_check_hwots_carry : BitVec 64 := 0x1b18#64
def VR_PC_chc_sub1 : BitVec 64 := 0x1b90#64
def VR_PC_chc_ge : BitVec 64 := 0x1bb8#64
def VR_PC_chc_ok : BitVec 64 := 0x1bcc#64
def VR_PC_chc_fail : BitVec 64 := 0x1bdc#64
def VR_PC_wots_build_dp : BitVec 64 := 0x1be4#64
def VR_PC_wbd_g1 : BitVec 64 := 0x1c28#64
def VR_PC_wbd_init : BitVec 64 := 0x1c44#64
def VR_PC_wbd_r1 : BitVec 64 := 0x1c54#64
def VR_PC_wbd_row : BitVec 64 := 0x1c8c#64
def VR_PC_wbd_lim_ok : BitVec 64 := 0x1c9c#64
def VR_PC_wbd_cell : BitVec 64 := 0x1cc4#64
def VR_PC_wbd_pref : BitVec 64 := 0x1d70#64
def VR_PC_wbd_pno1 : BitVec 64 := 0x1dc0#64
def VR_PC_divmod128_64 : BitVec 64 := 0x1e04#64
def VR_PC_dm128_loop : BitVec 64 := 0x1e0c#64
def VR_PC_dm128_no : BitVec 64 := 0x1e2c#64
def VR_PC_unrank_half0 : BitVec 64 := 0x1e40#64
def VR_PC_uh0_pos : BitVec 64 := 0x1e44#64
def VR_PC_uh0_d : BitVec 64 := 0x1e60#64
def VR_PC_uh0_skip : BitVec 64 := 0x1e70#64
def VR_PC_uh0_pick : BitVec 64 := 0x1e7c#64
def VR_PC_uh0_done : BitVec 64 := 0x1e8c#64
def VR_PC_unrank_half1 : BitVec 64 := 0x1e90#64
def VR_PC_uh1_sh : BitVec 64 := 0x1ee0#64
def VR_PC_uh1_ins : BitVec 64 := 0x1ef8#64
def VR_PC_wots_unrank : BitVec 64 := 0x1f20#64
def VR_PC_wu_g1 : BitVec 64 := 0x1f94#64
def VR_PC_wu_sym : BitVec 64 := 0x1fb4#64
def VR_PC_wu_mk_back : BitVec 64 := 0x1fd4#64
def VR_PC_wu_bs : BitVec 64 := 0x1fec#64
def VR_PC_wu_bs_loop : BitVec 64 := 0x1ff4#64
def VR_PC_wu_bs_lo : BitVec 64 := 0x2020#64
def VR_PC_wu_bs_hi : BitVec 64 := 0x2028#64
def VR_PC_wu_bs_done : BitVec 64 := 0x2030#64
def VR_PC_wu_fix_back : BitVec 64 := 0x2058#64
def VR_PC_wu_have_sa : BitVec 64 := 0x208c#64
def VR_PC_wu_c1 : BitVec 64 := 0x20f8#64
def VR_PC_wu_c0 : BitVec 64 := 0x2160#64
def VR_PC_wu_c00 : BitVec 64 := 0x21b4#64
def VR_PC_wu_ret : BitVec 64 := 0x21c0#64
def VR_PC_run_chain : BitVec 64 := 0x21e8#64
def VR_PC_rc_loop : BitVec 64 := 0x221c#64
def VR_PC_rc_red : BitVec 64 := 0x2260#64
def VR_PC_rc_done : BitVec 64 := 0x2284#64
def VR_PC_hout_red : BitVec 64 := 0x2994#64
def VR_PC_write_sig_node : BitVec 64 := 0x22c4#64
def VR_PC_read_sig_node : BitVec 64 := 0x22e0#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x22fc#64
def VR_PC_hvt_chain_loop : BitVec 64 := 0x2318#64
def VR_PC_hvt_ci_done : BitVec 64 := 0x2334#64
def VR_PC_hvt_cp : BitVec 64 := 0x23c8#64
def VR_PC_hvt_zp : BitVec 64 := 0x23f4#64
def VR_PC_hvt_zp_done : BitVec 64 := 0x2400#64
def VR_PC_hvt_auth_loop : BitVec 64 := 0x2424#64
def VR_PC_hvt_go : BitVec 64 := 0x2454#64
def VR_PC_hvt_cur_right : BitVec 64 := 0x247c#64
def VR_PC_hvt_hdr : BitVec 64 := 0x2494#64
def VR_PC_hvt_done : BitVec 64 := 0x24f4#64
def VR_PC_store_child : BitVec 64 := 0x2508#64
def VR_PC_sc_right : BitVec 64 := 0x2530#64
def VR_PC_get_bits : BitVec 64 := 0x254c#64
def VR_PC_divmod_limbs : BitVec 64 := 0x2588#64
def VR_PC_dml_loop : BitVec 64 := 0x25a4#64
def VR_PC_check_zero_limbs : BitVec 64 := 0x25d0#64
def VR_PC_czl_loop : BitVec 64 := 0x25e4#64
def VR_PC_unpack_66_5_stage : BitVec 64 := 0x25fc#64
def VR_PC_u66_ch : BitVec 64 := 0x260c#64
def VR_PC_u66_sp : BitVec 64 := 0x2620#64
def VR_PC_unpack_sig : BitVec 64 := 0x2650#64
def VR_PC_us_lcp : BitVec 64 := 0x267c#64
def VR_PC_us_ctr : BitVec 64 := 0x26a0#64
def VR_PC_us_chunk0 : BitVec 64 := 0x2738#64
def VR_PC_us_split0 : BitVec 64 := 0x274c#64
def VR_PC_us_sp3 : BitVec 64 := 0x27d8#64
def VR_PC_us_walk : BitVec 64 := 0x2814#64
def VR_PC_us_c0 : BitVec 64 := 0x2898#64
def VR_PC_us_c1 : BitVec 64 := 0x28a4#64
def VR_PC_us_c2 : BitVec 64 := 0x28b0#64
def VR_PC_us_c3 : BitVec 64 := 0x28bc#64
def VR_PC_us_c38 : BitVec 64 := 0x28c8#64
def VR_PC_us_carry : BitVec 64 := 0x28d0#64
def VR_PC_us_r : BitVec 64 := 0x28fc#64
def VR_PC_us_put : BitVec 64 := 0x2914#64
def VR_PC_us_fail : BitVec 64 := 0x292c#64
def VR_PC_us_ret : BitVec 64 := 0x2930#64
def VR_PC_gamma_select_body : BitVec 64 := 0x293c#64
def VR_PC_gs_gap : BitVec 64 := 0x2948#64
def VR_PC_gs_bit : BitVec 64 := 0x2950#64
def VR_PC_gs_nz : BitVec 64 := 0x297c#64
def VR_PC_gs_ret : BitVec 64 := 0x2990#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 370
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 370
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 370
def VR_LEN_init_tables : Nat := 173
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 370).take 173
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 543
def VR_LEN_bgs_build_dp : Nat := 41
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 543).take 41
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 584
def VR_LEN_bgs_unrank : Nat := 31
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 584).take 31
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 615
def VR_LEN_bgs_check_hmsg : Nat := 48
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 615).take 48
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 663
def VR_LEN_bgs_extract_ranks : Nat := 47
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 663).take 47
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_hwots_carry : Nat := 710
def VR_LEN_check_hwots_carry : Nat := 51
def VR_CODE_check_hwots_carry : List (BitVec 32) := (verifyCode.drop 710).take 51
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_hwots_carry : CodeAt verifyImage VR_PC_check_hwots_carry VR_CODE_check_hwots_carry :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_hwots_carry.toNat - 0x1000) / 4)).take VR_CODE_check_hwots_carry.length = VR_CODE_check_hwots_carry
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_build_dp : Nat := 761
def VR_LEN_wots_build_dp : Nat := 136
def VR_CODE_wots_build_dp : List (BitVec 32) := (verifyCode.drop 761).take 136
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_build_dp : CodeAt verifyImage VR_PC_wots_build_dp VR_CODE_wots_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_build_dp.toNat - 0x1000) / 4)).take VR_CODE_wots_build_dp.length = VR_CODE_wots_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod128_64 : Nat := 897
def VR_LEN_divmod128_64 : Nat := 15
def VR_CODE_divmod128_64 : List (BitVec 32) := (verifyCode.drop 897).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod128_64 : CodeAt verifyImage VR_PC_divmod128_64 VR_CODE_divmod128_64 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod128_64.toNat - 0x1000) / 4)).take VR_CODE_divmod128_64.length = VR_CODE_divmod128_64
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half0 : Nat := 912
def VR_LEN_unrank_half0 : Nat := 20
def VR_CODE_unrank_half0 : List (BitVec 32) := (verifyCode.drop 912).take 20
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half0 : CodeAt verifyImage VR_PC_unrank_half0 VR_CODE_unrank_half0 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half0.toNat - 0x1000) / 4)).take VR_CODE_unrank_half0.length = VR_CODE_unrank_half0
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unrank_half1 : Nat := 932
def VR_LEN_unrank_half1 : Nat := 36
def VR_CODE_unrank_half1 : List (BitVec 32) := (verifyCode.drop 932).take 36
set_option maxRecDepth 100000 in
theorem codeAt_VR_unrank_half1 : CodeAt verifyImage VR_PC_unrank_half1 VR_CODE_unrank_half1 :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unrank_half1.toNat - 0x1000) / 4)).take VR_CODE_unrank_half1.length = VR_CODE_unrank_half1
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_wots_unrank : Nat := 968
def VR_LEN_wots_unrank : Nat := 178
def VR_CODE_wots_unrank : List (BitVec 32) := (verifyCode.drop 968).take 178
set_option maxRecDepth 100000 in
theorem codeAt_VR_wots_unrank : CodeAt verifyImage VR_PC_wots_unrank VR_CODE_wots_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_wots_unrank.toNat - 0x1000) / 4)).take VR_CODE_wots_unrank.length = VR_CODE_wots_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 1146
def VR_LEN_run_chain : Nat := 47
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 1146).take 47
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 1637
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 1637).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 1201
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 1201).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 1208
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 1208).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 1215
def VR_LEN_ht_ver_tree : Nat := 131
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 1215).take 131
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 1346
def VR_LEN_store_child : Nat := 17
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 1346).take 17
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 1363
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 1363).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 1378
def VR_LEN_divmod_limbs : Nat := 18
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 1378).take 18
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_check_zero_limbs : Nat := 1396
def VR_LEN_check_zero_limbs : Nat := 11
def VR_CODE_check_zero_limbs : List (BitVec 32) := (verifyCode.drop 1396).take 11
set_option maxRecDepth 100000 in
theorem codeAt_VR_check_zero_limbs : CodeAt verifyImage VR_PC_check_zero_limbs VR_CODE_check_zero_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_check_zero_limbs.toNat - 0x1000) / 4)).take VR_CODE_check_zero_limbs.length = VR_CODE_check_zero_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_66_5_stage : Nat := 1407
def VR_LEN_unpack_66_5_stage : Nat := 21
def VR_CODE_unpack_66_5_stage : List (BitVec 32) := (verifyCode.drop 1407).take 21
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_66_5_stage : CodeAt verifyImage VR_PC_unpack_66_5_stage VR_CODE_unpack_66_5_stage :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_66_5_stage.toNat - 0x1000) / 4)).take VR_CODE_unpack_66_5_stage.length = VR_CODE_unpack_66_5_stage
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 1428
def VR_LEN_unpack_sig : Nat := 187
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 1428).take 187
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_gamma_select_body : Nat := 1615
def VR_LEN_gamma_select_body : Nat := 22
def VR_CODE_gamma_select_body : List (BitVec 32) := (verifyCode.drop 1615).take 22
set_option maxRecDepth 100000 in
theorem codeAt_VR_gamma_select_body : CodeAt verifyImage VR_PC_gamma_select_body VR_CODE_gamma_select_body :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_gamma_select_body.toNat - 0x1000) / 4)).take VR_CODE_gamma_select_body.length = VR_CODE_gamma_select_body
      from rfl) ▸ List.take_prefix _ _⟩

theorem VR_PC_ver_bgs_layer_eq_images : VR_PC_ver_bgs_layer = Images.VR_PC_ver_bgs_layer := rfl
theorem VR_PC_vbl_top_eq_images : VR_PC_vbl_top = Images.VR_PC_vbl_top := rfl
theorem VR_PC_vbl_lf_eq_images : VR_PC_vbl_lf = Images.VR_PC_vbl_lf := rfl
theorem VR_PC_vbl_lh_done_eq_images : VR_PC_vbl_lh_done = Images.VR_PC_vbl_lh_done := rfl
theorem VR_PC_ver_bgs_climb_eq_images : VR_PC_ver_bgs_climb = Images.VR_PC_ver_bgs_climb := rfl
theorem VR_PC_vbc_right_eq_images : VR_PC_vbc_right = Images.VR_PC_vbc_right := rfl
theorem VR_PC_vbc_hdr_eq_images : VR_PC_vbc_hdr = Images.VR_PC_vbc_hdr := rfl
theorem VR_PC_ver_u_loop_eq_images : VR_PC_ver_u_loop = Images.VR_PC_ver_u_loop := rfl
theorem VR_PC_vu_go_eq_images : VR_PC_vu_go = Images.VR_PC_vu_go := rfl
theorem VR_PC_vu_right_eq_images : VR_PC_vu_right = Images.VR_PC_vu_right := rfl
theorem VR_PC_vu_hdr_eq_images : VR_PC_vu_hdr = Images.VR_PC_vu_hdr := rfl
theorem VR_PC_vu_done_eq_images : VR_PC_vu_done = Images.VR_PC_vu_done := rfl
theorem VR_PC_ver_ht_loop_eq_images : VR_PC_ver_ht_loop = Images.VR_PC_ver_ht_loop := rfl
theorem VR_PC_ver_fail_eq_images : VR_PC_ver_fail = Images.VR_PC_ver_fail := rfl
theorem VR_PC_init_tables_eq_images : VR_PC_init_tables = Images.VR_PC_init_tables := rfl
theorem VR_PC_bgs_build_dp_eq_images : VR_PC_bgs_build_dp = Images.VR_PC_bgs_build_dp := rfl
theorem VR_PC_bdp_z_eq_images : VR_PC_bdp_z = Images.VR_PC_bdp_z := rfl
theorem VR_PC_bdp_m_eq_images : VR_PC_bdp_m = Images.VR_PC_bdp_m := rfl
theorem VR_PC_bdp_s_eq_images : VR_PC_bdp_s = Images.VR_PC_bdp_s := rfl
theorem VR_PC_bdp_d_eq_images : VR_PC_bdp_d = Images.VR_PC_bdp_d := rfl
theorem VR_PC_bdp_d_end_eq_images : VR_PC_bdp_d_end = Images.VR_PC_bdp_d_end := rfl
theorem VR_PC_bgs_unrank_eq_images : VR_PC_bgs_unrank = Images.VR_PC_bgs_unrank := rfl
theorem VR_PC_bu_j_eq_images : VR_PC_bu_j = Images.VR_PC_bu_j := rfl
theorem VR_PC_bu_d_eq_images : VR_PC_bu_d = Images.VR_PC_bu_d := rfl
theorem VR_PC_bu_found_eq_images : VR_PC_bu_found = Images.VR_PC_bu_found := rfl
theorem VR_PC_bgs_check_hmsg_eq_images : VR_PC_bgs_check_hmsg = Images.VR_PC_bgs_check_hmsg := rfl
theorem VR_PC_bch_fail_eq_images : VR_PC_bch_fail = Images.VR_PC_bch_fail := rfl
theorem VR_PC_bgs_extract_ranks_eq_images : VR_PC_bgs_extract_ranks = Images.VR_PC_bgs_extract_ranks := rfl
theorem VR_PC_ber_l0_eq_images : VR_PC_ber_l0 = Images.VR_PC_ber_l0 := rfl
theorem VR_PC_ber_l1_eq_images : VR_PC_ber_l1 = Images.VR_PC_ber_l1 := rfl
theorem VR_PC_ber_m_eq_images : VR_PC_ber_m = Images.VR_PC_ber_m := rfl
theorem VR_PC_check_hwots_carry_eq_images : VR_PC_check_hwots_carry = Images.VR_PC_check_hwots_carry := rfl
theorem VR_PC_chc_sub1_eq_images : VR_PC_chc_sub1 = Images.VR_PC_chc_sub1 := rfl
theorem VR_PC_chc_ge_eq_images : VR_PC_chc_ge = Images.VR_PC_chc_ge := rfl
theorem VR_PC_chc_ok_eq_images : VR_PC_chc_ok = Images.VR_PC_chc_ok := rfl
theorem VR_PC_chc_fail_eq_images : VR_PC_chc_fail = Images.VR_PC_chc_fail := rfl
theorem VR_PC_wots_build_dp_eq_images : VR_PC_wots_build_dp = Images.VR_PC_wots_build_dp := rfl
theorem VR_PC_wbd_g1_eq_images : VR_PC_wbd_g1 = Images.VR_PC_wbd_g1 := rfl
theorem VR_PC_wbd_init_eq_images : VR_PC_wbd_init = Images.VR_PC_wbd_init := rfl
theorem VR_PC_wbd_r1_eq_images : VR_PC_wbd_r1 = Images.VR_PC_wbd_r1 := rfl
theorem VR_PC_wbd_row_eq_images : VR_PC_wbd_row = Images.VR_PC_wbd_row := rfl
theorem VR_PC_wbd_lim_ok_eq_images : VR_PC_wbd_lim_ok = Images.VR_PC_wbd_lim_ok := rfl
theorem VR_PC_wbd_cell_eq_images : VR_PC_wbd_cell = Images.VR_PC_wbd_cell := rfl
theorem VR_PC_wbd_pref_eq_images : VR_PC_wbd_pref = Images.VR_PC_wbd_pref := rfl
theorem VR_PC_wbd_pno1_eq_images : VR_PC_wbd_pno1 = Images.VR_PC_wbd_pno1 := rfl
theorem VR_PC_divmod128_64_eq_images : VR_PC_divmod128_64 = Images.VR_PC_divmod128_64 := rfl
theorem VR_PC_dm128_loop_eq_images : VR_PC_dm128_loop = Images.VR_PC_dm128_loop := rfl
theorem VR_PC_dm128_no_eq_images : VR_PC_dm128_no = Images.VR_PC_dm128_no := rfl
theorem VR_PC_unrank_half0_eq_images : VR_PC_unrank_half0 = Images.VR_PC_unrank_half0 := rfl
theorem VR_PC_uh0_pos_eq_images : VR_PC_uh0_pos = Images.VR_PC_uh0_pos := rfl
theorem VR_PC_uh0_d_eq_images : VR_PC_uh0_d = Images.VR_PC_uh0_d := rfl
theorem VR_PC_uh0_skip_eq_images : VR_PC_uh0_skip = Images.VR_PC_uh0_skip := rfl
theorem VR_PC_uh0_pick_eq_images : VR_PC_uh0_pick = Images.VR_PC_uh0_pick := rfl
theorem VR_PC_uh0_done_eq_images : VR_PC_uh0_done = Images.VR_PC_uh0_done := rfl
theorem VR_PC_unrank_half1_eq_images : VR_PC_unrank_half1 = Images.VR_PC_unrank_half1 := rfl
theorem VR_PC_uh1_sh_eq_images : VR_PC_uh1_sh = Images.VR_PC_uh1_sh := rfl
theorem VR_PC_uh1_ins_eq_images : VR_PC_uh1_ins = Images.VR_PC_uh1_ins := rfl
theorem VR_PC_wots_unrank_eq_images : VR_PC_wots_unrank = Images.VR_PC_wots_unrank := rfl
theorem VR_PC_wu_g1_eq_images : VR_PC_wu_g1 = Images.VR_PC_wu_g1 := rfl
theorem VR_PC_wu_sym_eq_images : VR_PC_wu_sym = Images.VR_PC_wu_sym := rfl
theorem VR_PC_wu_mk_back_eq_images : VR_PC_wu_mk_back = Images.VR_PC_wu_mk_back := rfl
theorem VR_PC_wu_bs_eq_images : VR_PC_wu_bs = Images.VR_PC_wu_bs := rfl
theorem VR_PC_wu_bs_loop_eq_images : VR_PC_wu_bs_loop = Images.VR_PC_wu_bs_loop := rfl
theorem VR_PC_wu_bs_lo_eq_images : VR_PC_wu_bs_lo = Images.VR_PC_wu_bs_lo := rfl
theorem VR_PC_wu_bs_hi_eq_images : VR_PC_wu_bs_hi = Images.VR_PC_wu_bs_hi := rfl
theorem VR_PC_wu_bs_done_eq_images : VR_PC_wu_bs_done = Images.VR_PC_wu_bs_done := rfl
theorem VR_PC_wu_fix_back_eq_images : VR_PC_wu_fix_back = Images.VR_PC_wu_fix_back := rfl
theorem VR_PC_wu_have_sa_eq_images : VR_PC_wu_have_sa = Images.VR_PC_wu_have_sa := rfl
theorem VR_PC_wu_c1_eq_images : VR_PC_wu_c1 = Images.VR_PC_wu_c1 := rfl
theorem VR_PC_wu_c0_eq_images : VR_PC_wu_c0 = Images.VR_PC_wu_c0 := rfl
theorem VR_PC_wu_c00_eq_images : VR_PC_wu_c00 = Images.VR_PC_wu_c00 := rfl
theorem VR_PC_wu_ret_eq_images : VR_PC_wu_ret = Images.VR_PC_wu_ret := rfl
theorem VR_PC_run_chain_eq_images : VR_PC_run_chain = Images.VR_PC_run_chain := rfl
theorem VR_PC_rc_loop_eq_images : VR_PC_rc_loop = Images.VR_PC_rc_loop := rfl
theorem VR_PC_rc_red_eq_images : VR_PC_rc_red = Images.VR_PC_rc_red := rfl
theorem VR_PC_rc_done_eq_images : VR_PC_rc_done = Images.VR_PC_rc_done := rfl
theorem VR_PC_hout_red_eq_images : VR_PC_hout_red = Images.VR_PC_hout_red := rfl
theorem VR_PC_write_sig_node_eq_images : VR_PC_write_sig_node = Images.VR_PC_write_sig_node := rfl
theorem VR_PC_read_sig_node_eq_images : VR_PC_read_sig_node = Images.VR_PC_read_sig_node := rfl
theorem VR_PC_ht_ver_tree_eq_images : VR_PC_ht_ver_tree = Images.VR_PC_ht_ver_tree := rfl
theorem VR_PC_hvt_chain_loop_eq_images : VR_PC_hvt_chain_loop = Images.VR_PC_hvt_chain_loop := rfl
theorem VR_PC_hvt_ci_done_eq_images : VR_PC_hvt_ci_done = Images.VR_PC_hvt_ci_done := rfl
theorem VR_PC_hvt_cp_eq_images : VR_PC_hvt_cp = Images.VR_PC_hvt_cp := rfl
theorem VR_PC_hvt_zp_eq_images : VR_PC_hvt_zp = Images.VR_PC_hvt_zp := rfl
theorem VR_PC_hvt_zp_done_eq_images : VR_PC_hvt_zp_done = Images.VR_PC_hvt_zp_done := rfl
theorem VR_PC_hvt_auth_loop_eq_images : VR_PC_hvt_auth_loop = Images.VR_PC_hvt_auth_loop := rfl
theorem VR_PC_hvt_go_eq_images : VR_PC_hvt_go = Images.VR_PC_hvt_go := rfl
theorem VR_PC_hvt_cur_right_eq_images : VR_PC_hvt_cur_right = Images.VR_PC_hvt_cur_right := rfl
theorem VR_PC_hvt_hdr_eq_images : VR_PC_hvt_hdr = Images.VR_PC_hvt_hdr := rfl
theorem VR_PC_hvt_done_eq_images : VR_PC_hvt_done = Images.VR_PC_hvt_done := rfl
theorem VR_PC_store_child_eq_images : VR_PC_store_child = Images.VR_PC_store_child := rfl
theorem VR_PC_sc_right_eq_images : VR_PC_sc_right = Images.VR_PC_sc_right := rfl
theorem VR_PC_get_bits_eq_images : VR_PC_get_bits = Images.VR_PC_get_bits := rfl
theorem VR_PC_divmod_limbs_eq_images : VR_PC_divmod_limbs = Images.VR_PC_divmod_limbs := rfl
theorem VR_PC_dml_loop_eq_images : VR_PC_dml_loop = Images.VR_PC_dml_loop := rfl
theorem VR_PC_check_zero_limbs_eq_images : VR_PC_check_zero_limbs = Images.VR_PC_check_zero_limbs := rfl
theorem VR_PC_czl_loop_eq_images : VR_PC_czl_loop = Images.VR_PC_czl_loop := rfl
theorem VR_PC_unpack_66_5_stage_eq_images : VR_PC_unpack_66_5_stage = Images.VR_PC_unpack_66_5_stage := rfl
theorem VR_PC_u66_ch_eq_images : VR_PC_u66_ch = Images.VR_PC_u66_ch := rfl
theorem VR_PC_u66_sp_eq_images : VR_PC_u66_sp = Images.VR_PC_u66_sp := rfl
theorem VR_PC_unpack_sig_eq_images : VR_PC_unpack_sig = Images.VR_PC_unpack_sig := rfl
theorem VR_PC_us_lcp_eq_images : VR_PC_us_lcp = Images.VR_PC_us_lcp := rfl
theorem VR_PC_us_ctr_eq_images : VR_PC_us_ctr = Images.VR_PC_us_ctr := rfl
theorem VR_PC_us_chunk0_eq_images : VR_PC_us_chunk0 = Images.VR_PC_us_chunk0 := rfl
theorem VR_PC_us_split0_eq_images : VR_PC_us_split0 = Images.VR_PC_us_split0 := rfl
theorem VR_PC_us_sp3_eq_images : VR_PC_us_sp3 = Images.VR_PC_us_sp3 := rfl
theorem VR_PC_us_walk_eq_images : VR_PC_us_walk = Images.VR_PC_us_walk := rfl
theorem VR_PC_us_c0_eq_images : VR_PC_us_c0 = Images.VR_PC_us_c0 := rfl
theorem VR_PC_us_c1_eq_images : VR_PC_us_c1 = Images.VR_PC_us_c1 := rfl
theorem VR_PC_us_c2_eq_images : VR_PC_us_c2 = Images.VR_PC_us_c2 := rfl
theorem VR_PC_us_c3_eq_images : VR_PC_us_c3 = Images.VR_PC_us_c3 := rfl
theorem VR_PC_us_c38_eq_images : VR_PC_us_c38 = Images.VR_PC_us_c38 := rfl
theorem VR_PC_us_carry_eq_images : VR_PC_us_carry = Images.VR_PC_us_carry := rfl
theorem VR_PC_us_r_eq_images : VR_PC_us_r = Images.VR_PC_us_r := rfl
theorem VR_PC_us_put_eq_images : VR_PC_us_put = Images.VR_PC_us_put := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl
theorem VR_PC_gamma_select_body_eq_images : VR_PC_gamma_select_body = Images.VR_PC_gamma_select_body := rfl
theorem VR_PC_gs_gap_eq_images : VR_PC_gs_gap = Images.VR_PC_gs_gap := rfl
theorem VR_PC_gs_bit_eq_images : VR_PC_gs_bit = Images.VR_PC_gs_bit := rfl
theorem VR_PC_gs_nz_eq_images : VR_PC_gs_nz = Images.VR_PC_gs_nz := rfl
theorem VR_PC_gs_ret_eq_images : VR_PC_gs_ret = Images.VR_PC_gs_ret := rfl

/-! ## Tail7 (package M-asm): labels and slices of the new code

Generated by `tail8/asm/emit_lean.py` on the parent #403. Every label above keeps its parent value; `SG_WORDS` and
`VR_WORDS` are the new lengths. The fragments themselves are `ShrincsGolfCandidate.Tail7.Machine`
(`Tail7/Machine/Code.lean`). The call sites are sign word 44 and verify word 352, as on #375. -/

open ShrincsGolfCandidate.Tail7.Machine (matchSearchCode signTrampCode verifyTailCode keygenGlueCode signWord44
  verifyWord352)

/-! ### `signImage`: the replaced call and the appended `sign_tramp`, `match_search` -/

def SG_PC_call_l3 : BitVec 64 := 0x10b0#64
def SG_PC_post_l3 : BitVec 64 := 0x10b4#64
def SG_PC_sign_tramp : BitVec 64 := 0x32e4#64
def SG_PC_w_fail : BitVec 64 := 0x32f4#64
def SG_PC_match_search : BitVec 64 := 0x32f8#64
def SG_PC_ms_loop : BitVec 64 := 0x33a0#64
def SG_PC_ms_found : BitVec 64 := 0x3430#64

set_option maxRecDepth 100000 in
/-- Sign word 44 (`0x10b0`) is `jal ra, sign_tramp`. -/
theorem signCode_word44 : signCode[44]? = some signWord44 := rfl

def SG_IDX_sign_tramp : Nat := 2233
def SG_LEN_sign_tramp : Nat := 5
def SG_CODE_sign_tramp : List (BitVec 32) := (signCode.drop 2233).take 5
set_option maxRecDepth 100000 in
theorem codeAt_SG_sign_tramp : CodeAt signImage SG_PC_sign_tramp SG_CODE_sign_tramp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_sign_tramp.toNat - 0x1000) / 4)).take SG_CODE_sign_tramp.length = SG_CODE_sign_tramp
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
theorem SG_CODE_sign_tramp_eq : SG_CODE_sign_tramp = signTrampCode := rfl

def SG_IDX_match_search : Nat := 2238
def SG_LEN_match_search : Nat := 94
def SG_CODE_match_search : List (BitVec 32) := (signCode.drop 2238).take 94
set_option maxRecDepth 100000 in
theorem codeAt_SG_match_search : CodeAt signImage SG_PC_match_search SG_CODE_match_search :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_match_search.toNat - 0x1000) / 4)).take SG_CODE_match_search.length = SG_CODE_match_search
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
theorem SG_CODE_match_search_eq : SG_CODE_match_search = matchSearchCode := rfl

/-! ### `verifyImage`: the replaced call and the appended `verify_tail` -/

def VR_PC_call_tree : BitVec 64 := 0x1580#64
def VR_PC_post_tree : BitVec 64 := 0x1584#64
def VR_PC_verify_tail : BitVec 64 := 0x29f0#64
def VR_PC_vw_top : BitVec 64 := 0x29fc#64
def VR_PC_vw_cur_right : BitVec 64 := 0x2a64#64
def VR_PC_vw_hdr : BitVec 64 := 0x2a7c#64

set_option maxRecDepth 100000 in
/-- Verify word 352 (`0x1580`) is `jal ra, verify_tail`. -/
theorem verifyCode_word352 : verifyCode[352]? = some verifyWord352 := rfl

def VR_IDX_verify_tail : Nat := 1660
def VR_LEN_verify_tail : Nat := 50
def VR_CODE_verify_tail : List (BitVec 32) := (verifyCode.drop 1660).take 50
set_option maxRecDepth 100000 in
theorem codeAt_VR_verify_tail : CodeAt verifyImage VR_PC_verify_tail VR_CODE_verify_tail :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_verify_tail.toNat - 0x1000) / 4)).take VR_CODE_verify_tail.length = VR_CODE_verify_tail
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
theorem VR_CODE_verify_tail_eq : VR_CODE_verify_tail = verifyTailCode := rfl

/-! ### `keygenImage7` (K1): 494 words (1976 B)

Layout: `keygen_glue` (37 words), the sign image's `run_chain` (47 words: the parent #403's 40 and the step-1 tail
it branches to), `hout_red` (15 words; at the end of `signCode` on #403), `write_sig_node` (7 words),
`ht_build_tree` (253 words, cache hook included, `cs = 13`), `hbt_pad_leaf` (41 words), `match_search`.
The copied routines' inner labels are the sign image's, moved by the same offset. -/

def KG7_WORDS : Nat := 494
set_option maxRecDepth 100000 in
theorem KG7_WORDS_eq : keygenCode7.length = KG7_WORDS := by decide

def KG7_PC_keygen_glue : BitVec 64 := 0x1000#64
def KG7_PC_kg_halt : BitVec 64 := 0x108c#64
def KG7_PC_run_chain : BitVec 64 := 0x1094#64
def KG7_PC_rc_loop : BitVec 64 := 0x10c8#64
def KG7_PC_rc_red : BitVec 64 := 0x110c#64
def KG7_PC_rc_done : BitVec 64 := 0x1130#64
def KG7_PC_hout_red : BitVec 64 := 0x1150#64
def KG7_PC_write_sig_node : BitVec 64 := 0x118c#64
def KG7_PC_ht_build_tree : BitVec 64 := 0x11a8#64
def KG7_PC_hbt_leaf_loop : BitVec 64 := 0x11d0#64
def KG7_PC_hbt_chain_loop : BitVec 64 := 0x11f0#64
def KG7_PC_hbt_odd : BitVec 64 := 0x1288#64
def KG7_PC_hbt_seed_ok : BitVec 64 := 0x1298#64
def KG7_PC_hbt_ci_done : BitVec 64 := 0x12f4#64
def KG7_PC_hbt_full_chain : BitVec 64 := 0x1324#64
def KG7_PC_hbt_chain_done : BitVec 64 := 0x1330#64
def KG7_PC_hbt_wl : BitVec 64 := 0x1364#64
def KG7_PC_hbt_cp : BitVec 64 := 0x139c#64
def KG7_PC_hbt_zp : BitVec 64 := 0x13c8#64
def KG7_PC_hbt_zp_done : BitVec 64 := 0x13d4#64
def KG7_PC_hbt_zero_leaf : BitVec 64 := 0x13f4#64
def KG7_PC_hbt_leaf_ready : BitVec 64 := 0x1400#64
def KG7_PC_hbt_climb : BitVec 64 := 0x1408#64
def KG7_PC_hbt_no_auth : BitVec 64 := 0x1424#64
def KG7_PC_hbt_no_cache : BitVec 64 := 0x1458#64
def KG7_PC_hbt_merge : BitVec 64 := 0x1484#64
def KG7_PC_hbt_mhash : BitVec 64 := 0x14d8#64
def KG7_PC_hbt_mh_go : BitVec 64 := 0x1500#64
def KG7_PC_hbt_next_leaf : BitVec 64 := 0x1578#64
def KG7_PC_hbt_tree_done : BitVec 64 := 0x1580#64
def KG7_PC_hbt_pad_leaf : BitVec 64 := 0x159c#64
def KG7_PC_hpl_zero : BitVec 64 := 0x162c#64
def KG7_PC_match_search : BitVec 64 := 0x1640#64
def KG7_PC_ms_loop : BitVec 64 := 0x16e8#64
def KG7_PC_ms_found : BitVec 64 := 0x1778#64

def KG7_IDX_keygen_glue : Nat := 0
def KG7_LEN_keygen_glue : Nat := 37
def KG7_CODE_keygen_glue : List (BitVec 32) := (keygenCode7.drop 0).take 37
set_option maxRecDepth 100000 in
theorem codeAt_KG7_keygen_glue : CodeAt keygenImage7 KG7_PC_keygen_glue KG7_CODE_keygen_glue :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_keygen_glue.toNat - 0x1000) / 4)).take KG7_CODE_keygen_glue.length = KG7_CODE_keygen_glue
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
theorem KG7_CODE_keygen_glue_eq : KG7_CODE_keygen_glue = keygenGlueCode := rfl

def KG7_IDX_run_chain : Nat := 37
def KG7_LEN_run_chain : Nat := 47
def KG7_CODE_run_chain : List (BitVec 32) := (keygenCode7.drop 37).take 47
set_option maxRecDepth 100000 in
theorem codeAt_KG7_run_chain : CodeAt keygenImage7 KG7_PC_run_chain KG7_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_run_chain.toNat - 0x1000) / 4)).take KG7_CODE_run_chain.length = KG7_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
/-- `run_chain` in K1: identical to the sign image's. -/
theorem KG7_CODE_run_chain_eq : KG7_CODE_run_chain = SG_CODE_run_chain := rfl

def KG7_IDX_hout_red : Nat := 84
def KG7_LEN_hout_red : Nat := 15
def KG7_CODE_hout_red : List (BitVec 32) := (keygenCode7.drop 84).take 15
set_option maxRecDepth 100000 in
theorem codeAt_KG7_hout_red : CodeAt keygenImage7 KG7_PC_hout_red KG7_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_hout_red.toNat - 0x1000) / 4)).take KG7_CODE_hout_red.length = KG7_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
/-- `hout_red` in K1: identical to the sign image's. -/
theorem KG7_CODE_hout_red_eq : KG7_CODE_hout_red = SG_CODE_hout_red := rfl

def KG7_IDX_write_sig_node : Nat := 99
def KG7_LEN_write_sig_node : Nat := 7
def KG7_CODE_write_sig_node : List (BitVec 32) := (keygenCode7.drop 99).take 7
set_option maxRecDepth 100000 in
theorem codeAt_KG7_write_sig_node : CodeAt keygenImage7 KG7_PC_write_sig_node KG7_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_write_sig_node.toNat - 0x1000) / 4)).take KG7_CODE_write_sig_node.length = KG7_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
/-- `write_sig_node` in K1: identical to the sign image's. -/
theorem KG7_CODE_write_sig_node_eq : KG7_CODE_write_sig_node = SG_CODE_write_sig_node := rfl

def KG7_IDX_ht_build_tree : Nat := 106
def KG7_LEN_ht_build_tree : Nat := 253
def KG7_CODE_ht_build_tree : List (BitVec 32) := (keygenCode7.drop 106).take 253
set_option maxRecDepth 100000 in
theorem codeAt_KG7_ht_build_tree : CodeAt keygenImage7 KG7_PC_ht_build_tree KG7_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_ht_build_tree.toNat - 0x1000) / 4)).take KG7_CODE_ht_build_tree.length = KG7_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
/-- `ht_build_tree` in K1: the sign image's with the relinked words at rel 15, 75, 83, 93, 97, 145, 158, 241. -/
theorem KG7_CODE_ht_build_tree_eq : KG7_CODE_ht_build_tree = ((((((((SG_CODE_ht_build_tree.set 15 0x3a5b7c63#32).set 75 0xdc1ff0ef#32).set 83 0xe99ff0ef#32).set 93 0xd79ff0ef#32).set 97 0xd69ff0ef#32).set 145 0xd65ff0ef#32).set 158 0xd6dff0ef#32).set 241 0xbe5ff0ef#32) := rfl

def KG7_IDX_hbt_pad_leaf : Nat := 359
def KG7_LEN_hbt_pad_leaf : Nat := 41
def KG7_CODE_hbt_pad_leaf : List (BitVec 32) := (keygenCode7.drop 359).take 41
set_option maxRecDepth 100000 in
theorem codeAt_KG7_hbt_pad_leaf : CodeAt keygenImage7 KG7_PC_hbt_pad_leaf KG7_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take KG7_CODE_hbt_pad_leaf.length = KG7_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
/-- `hbt_pad_leaf` in K1: the sign image's with the relinked words at rel 40. -/
theorem KG7_CODE_hbt_pad_leaf_eq : KG7_CODE_hbt_pad_leaf = (SG_CODE_hbt_pad_leaf.set 40 0xd29ff06f#32) := rfl

def KG7_IDX_match_search : Nat := 400
def KG7_LEN_match_search : Nat := 94
def KG7_CODE_match_search : List (BitVec 32) := (keygenCode7.drop 400).take 94
set_option maxRecDepth 100000 in
theorem codeAt_KG7_match_search : CodeAt keygenImage7 KG7_PC_match_search KG7_CODE_match_search :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage7.code.drop ((KG7_PC_match_search.toNat - 0x1000) / 4)).take KG7_CODE_match_search.length = KG7_CODE_match_search
      from rfl) ▸ List.take_prefix _ _⟩
set_option maxRecDepth 100000 in
theorem KG7_CODE_match_search_eq : KG7_CODE_match_search = matchSearchCode := rfl

end ShrincsGolfCandidate.Bgs4.Machine.AutoLayout
