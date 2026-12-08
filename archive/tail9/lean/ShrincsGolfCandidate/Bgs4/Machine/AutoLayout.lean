import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Machine.Rv
import ShrincsGolfCandidate.Tail7.Machine.Code

/-!
# Auto-generated 9L5 Layout, Basic Blocks, and Call Sites
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.AutoLayout

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Bgs4.Machine.Images ShrincsGolfCandidate.Bgs4.Machine.Rv

def KG_WORDS : Nat := 363
set_option maxRecDepth 100000 in
theorem KG_WORDS_eq : keygenCode.length = KG_WORDS := by decide
def KG_PC_start : BitVec 64 := 0x1000#64
def KG_PC_run_chain : BitVec 64 := 0x1050#64
def KG_PC_rc_loop : BitVec 64 := 0x1084#64
def KG_PC_rc_red : BitVec 64 := 0x10c8#64
def KG_PC_rc_done : BitVec 64 := 0x10ec#64
def KG_PC_hout_red : BitVec 64 := 0x10f0#64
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
def KG_CODE_start : List (BitVec 32) := (keygenCode.drop 0).take 20
set_option maxRecDepth 100000 in
theorem codeAt_KG_start : CodeAt keygenImage KG_PC_start KG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_start.toNat - 0x1000) / 4)).take KG_CODE_start.length = KG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_run_chain : Nat := 20
def KG_LEN_run_chain : Nat := 40
def KG_CODE_run_chain : List (BitVec 32) := (keygenCode.drop 20).take 40
set_option maxRecDepth 100000 in
theorem codeAt_KG_run_chain : CodeAt keygenImage KG_PC_run_chain KG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (keygenImage.code.drop ((KG_PC_run_chain.toNat - 0x1000) / 4)).take KG_CODE_run_chain.length = KG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def KG_IDX_hout_red : Nat := 60
def KG_LEN_hout_red : Nat := 15
def KG_CODE_hout_red : List (BitVec 32) := (keygenCode.drop 60).take 15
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

def KG_BB_start_0 : Nat × Nat := (0, 11)  -- straight @ +0
def KG_BB_start_1 : Nat × Nat := (11, 1)  -- call @ +11
def KG_BB_start_2 : Nat × Nat := (12, 7)  -- straight @ +12
def KG_BB_start_3 : Nat × Nat := (19, 1)  -- ecall @ +19
def KG_BB_run_chain_0 : Nat × Nat := (20, 1)  -- branch-terminated @ +0
def KG_BB_run_chain_1 : Nat × Nat := (21, 12)  -- straight @ +1
def KG_BB_run_chain_2 : Nat × Nat := (33, 10)  -- straight @ +13
def KG_BB_run_chain_3 : Nat × Nat := (43, 1)  -- ecall @ +23
def KG_BB_run_chain_4 : Nat × Nat := (44, 5)  -- branch-terminated @ +24
def KG_BB_run_chain_5 : Nat × Nat := (49, 1)  -- straight @ +29
def KG_BB_run_chain_6 : Nat × Nat := (50, 9)  -- branch-terminated @ +30
def KG_BB_run_chain_7 : Nat × Nat := (59, 1)  -- ret @ +39
def KG_BB_hout_red_0 : Nat × Nat := (60, 14)  -- straight @ +0
def KG_BB_hout_red_1 : Nat × Nat := (74, 1)  -- ret @ +14
def KG_BB_write_sig_node_0 : Nat × Nat := (75, 6)  -- straight @ +0
def KG_BB_write_sig_node_1 : Nat × Nat := (81, 1)  -- ret @ +6
def KG_BB_ht_build_tree_0 : Nat × Nat := (82, 10)  -- straight @ +0
def KG_BB_ht_build_tree_1 : Nat × Nat := (92, 6)  -- branch-terminated @ +10
def KG_BB_ht_build_tree_2 : Nat × Nat := (98, 2)  -- straight @ +16
def KG_BB_ht_build_tree_3 : Nat × Nat := (100, 2)  -- branch-terminated @ +18
def KG_BB_ht_build_tree_4 : Nat × Nat := (102, 24)  -- straight @ +20
def KG_BB_ht_build_tree_5 : Nat × Nat := (126, 1)  -- ecall @ +44
def KG_BB_ht_build_tree_6 : Nat × Nat := (127, 10)  -- straight @ +45
def KG_BB_ht_build_tree_7 : Nat × Nat := (137, 1)  -- j @ +55
def KG_BB_ht_build_tree_8 : Nat × Nat := (138, 4)  -- straight @ +56
def KG_BB_ht_build_tree_9 : Nat × Nat := (142, 8)  -- branch-terminated @ +60
def KG_BB_ht_build_tree_10 : Nat × Nat := (150, 7)  -- straight @ +68
def KG_BB_ht_build_tree_11 : Nat × Nat := (157, 1)  -- call @ +75
def KG_BB_ht_build_tree_12 : Nat × Nat := (158, 4)  -- branch-terminated @ +76
def KG_BB_ht_build_tree_13 : Nat × Nat := (162, 3)  -- straight @ +80
def KG_BB_ht_build_tree_14 : Nat × Nat := (165, 1)  -- call @ +83
def KG_BB_ht_build_tree_15 : Nat × Nat := (166, 2)  -- branch-terminated @ +84
def KG_BB_ht_build_tree_16 : Nat × Nat := (168, 7)  -- straight @ +86
def KG_BB_ht_build_tree_17 : Nat × Nat := (175, 1)  -- call @ +93
def KG_BB_ht_build_tree_18 : Nat × Nat := (176, 1)  -- j @ +94
def KG_BB_ht_build_tree_19 : Nat × Nat := (177, 2)  -- straight @ +95
def KG_BB_ht_build_tree_20 : Nat × Nat := (179, 1)  -- call @ +97
def KG_BB_ht_build_tree_21 : Nat × Nat := (180, 10)  -- branch-terminated @ +98
def KG_BB_ht_build_tree_22 : Nat × Nat := (190, 1)  -- branch-terminated @ +108
def KG_BB_ht_build_tree_23 : Nat × Nat := (191, 2)  -- branch-terminated @ +109
def KG_BB_ht_build_tree_24 : Nat × Nat := (193, 14)  -- straight @ +111
def KG_BB_ht_build_tree_25 : Nat × Nat := (207, 6)  -- branch-terminated @ +125
def KG_BB_ht_build_tree_26 : Nat × Nat := (213, 5)  -- branch-terminated @ +131
def KG_BB_ht_build_tree_27 : Nat × Nat := (218, 3)  -- branch-terminated @ +136
def KG_BB_ht_build_tree_28 : Nat × Nat := (221, 4)  -- straight @ +139
def KG_BB_ht_build_tree_29 : Nat × Nat := (225, 1)  -- ecall @ +143
def KG_BB_ht_build_tree_30 : Nat × Nat := (226, 1)  -- straight @ +144
def KG_BB_ht_build_tree_31 : Nat × Nat := (227, 1)  -- call @ +145
def KG_BB_ht_build_tree_32 : Nat × Nat := (228, 1)  -- j @ +146
def KG_BB_ht_build_tree_33 : Nat × Nat := (229, 3)  -- straight @ +147
def KG_BB_ht_build_tree_34 : Nat × Nat := (232, 2)  -- straight @ +150
def KG_BB_ht_build_tree_35 : Nat × Nat := (234, 1)  -- branch-terminated @ +152
def KG_BB_ht_build_tree_36 : Nat × Nat := (235, 1)  -- branch-terminated @ +153
def KG_BB_ht_build_tree_37 : Nat × Nat := (236, 3)  -- branch-terminated @ +154
def KG_BB_ht_build_tree_38 : Nat × Nat := (239, 1)  -- straight @ +157
def KG_BB_ht_build_tree_39 : Nat × Nat := (240, 1)  -- call @ +158
def KG_BB_ht_build_tree_40 : Nat × Nat := (241, 1)  -- branch-terminated @ +159
def KG_BB_ht_build_tree_41 : Nat × Nat := (242, 2)  -- branch-terminated @ +160
def KG_BB_ht_build_tree_42 : Nat × Nat := (244, 7)  -- straight @ +162
def KG_BB_ht_build_tree_43 : Nat × Nat := (251, 1)  -- j @ +169
def KG_BB_ht_build_tree_44 : Nat × Nat := (252, 10)  -- branch-terminated @ +170
def KG_BB_ht_build_tree_45 : Nat × Nat := (262, 2)  -- branch-terminated @ +180
def KG_BB_ht_build_tree_46 : Nat × Nat := (264, 8)  -- straight @ +182
def KG_BB_ht_build_tree_47 : Nat × Nat := (272, 1)  -- j @ +190
def KG_BB_ht_build_tree_48 : Nat × Nat := (273, 2)  -- branch-terminated @ +191
def KG_BB_ht_build_tree_49 : Nat × Nat := (275, 3)  -- branch-terminated @ +193
def KG_BB_ht_build_tree_50 : Nat × Nat := (278, 4)  -- straight @ +196
def KG_BB_ht_build_tree_51 : Nat × Nat := (282, 1)  -- j @ +200
def KG_BB_ht_build_tree_52 : Nat × Nat := (283, 25)  -- straight @ +201
def KG_BB_ht_build_tree_53 : Nat × Nat := (308, 1)  -- ecall @ +226
def KG_BB_ht_build_tree_54 : Nat × Nat := (309, 1)  -- straight @ +227
def KG_BB_ht_build_tree_55 : Nat × Nat := (310, 1)  -- call @ +228
def KG_BB_ht_build_tree_56 : Nat × Nat := (311, 1)  -- straight @ +229
def KG_BB_ht_build_tree_57 : Nat × Nat := (312, 1)  -- j @ +230
def KG_BB_ht_build_tree_58 : Nat × Nat := (313, 2)  -- branch-terminated @ +231
def KG_BB_ht_build_tree_59 : Nat × Nat := (315, 6)  -- straight @ +233
def KG_BB_ht_build_tree_60 : Nat × Nat := (321, 1)  -- ret @ +239
def KG_BB_hbt_pad_leaf_0 : Nat × Nat := (322, 21)  -- straight @ +0
def KG_BB_hbt_pad_leaf_1 : Nat × Nat := (343, 1)  -- ecall @ +21
def KG_BB_hbt_pad_leaf_2 : Nat × Nat := (344, 14)  -- straight @ +22
def KG_BB_hbt_pad_leaf_3 : Nat × Nat := (358, 3)  -- branch-terminated @ +36
def KG_BB_hbt_pad_leaf_4 : Nat × Nat := (361, 1)  -- straight @ +39
def KG_BB_hbt_pad_leaf_5 : Nat × Nat := (362, 1)  -- j @ +40

def KG_CALL_start_ht_build_tree : Nat := 11
def KG_CALLPC_start_ht_build_tree : BitVec 64 := 0x102c#64
def KG_CALL_ht_build_tree_run_chain_1 : Nat := 157
def KG_CALLPC_ht_build_tree_run_chain_1 : BitVec 64 := 0x1274#64
def KG_CALL_ht_build_tree_write_sig_node_1 : Nat := 165
def KG_CALLPC_ht_build_tree_write_sig_node_1 : BitVec 64 := 0x1294#64
def KG_CALL_ht_build_tree_run_chain_2 : Nat := 175
def KG_CALLPC_ht_build_tree_run_chain_2 : BitVec 64 := 0x12bc#64
def KG_CALL_ht_build_tree_run_chain_3 : Nat := 179
def KG_CALLPC_ht_build_tree_run_chain_3 : BitVec 64 := 0x12cc#64
def KG_CALL_ht_build_tree_hout_red_1 : Nat := 227
def KG_CALLPC_ht_build_tree_hout_red_1 : BitVec 64 := 0x138c#64
def KG_CALL_ht_build_tree_write_sig_node_2 : Nat := 240
def KG_CALLPC_ht_build_tree_write_sig_node_2 : BitVec 64 := 0x13c0#64
def KG_CALL_ht_build_tree_hout_red_2 : Nat := 310
def KG_CALLPC_ht_build_tree_hout_red_2 : BitVec 64 := 0x14d8#64

theorem KG_PC_start_eq_images : KG_PC_start = Images.KG_PC_start := rfl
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

<<<<<<< tail8
/-! ## `signImage`: 2332 words (9328 B; Tail7, the parent's 2233 + 99) -/

def SG_WORDS : Nat := 2332
||||||| parent403
/-! ## `signImage`: 2218 words (8872 B) -/

def SG_WORDS : Nat := 2233
=======
def SG_WORDS : Nat := 1538
>>>>>>> parent883
set_option maxRecDepth 100000 in
theorem SG_WORDS_eq : signCode.length = SG_WORDS := by decide
def SG_PC_start : BitVec 64 := 0x1000#64
def SG_PC_sign_hmsg_setup : BitVec 64 := 0x1084#64
def SG_PC_sign_hmsg_loop : BitVec 64 := 0x10b4#64
def SG_PC_sign_hmsg_next : BitVec 64 := 0x10e4#64
def SG_PC_sign_fail : BitVec 64 := 0x1100#64
def SG_PC_sign_reject : BitVec 64 := 0x110c#64
def SG_PC_sign_hmsg_ok : BitVec 64 := 0x112c#64
def SG_PC_sign_bgs_layer : BitVec 64 := 0x1180#64
def SG_PC_bo_l1 : BitVec 64 := 0x11d4#64
def SG_PC_bo_top : BitVec 64 := 0x11f0#64
def SG_PC_bo_leaf : BitVec 64 := 0x11f8#64
def SG_PC_sign_bgs_tau : BitVec 64 := 0x1210#64
def SG_PC_sbt_not_open : BitVec 64 := 0x1224#64
def SG_PC_sbl_swap_rcur : BitVec 64 := 0x1258#64
def SG_PC_sbl_next : BitVec 64 := 0x125c#64
def SG_PC_sign_u_level : BitVec 64 := 0x1274#64
def SG_PC_sign_u_pair : BitVec 64 := 0x12a4#64
def SG_PC_sign_u_merged : BitVec 64 := 0x1354#64
def SG_PC_sign_ht_loop : BitVec 64 := 0x1390#64
def SG_PC_sign_hwots_loop : BitVec 64 := 0x142c#64
def SG_PC_sign_hwots_ok : BitVec 64 := 0x146c#64
def SG_PC_init_tables : BitVec 64 := 0x14d0#64
def SG_PC_bgs_build_dp : BitVec 64 := 0x1800#64
def SG_PC_bdp_z : BitVec 64 := 0x180c#64
def SG_PC_bdp_m : BitVec 64 := 0x1838#64
def SG_PC_bdp_s : BitVec 64 := 0x1848#64
def SG_PC_bdp_d : BitVec 64 := 0x1850#64
def SG_PC_bdp_d_end : BitVec 64 := 0x187c#64
def SG_PC_bgs_unrank : BitVec 64 := 0x18a4#64
def SG_PC_bu_j : BitVec 64 := 0x18c8#64
def SG_PC_bu_d : BitVec 64 := 0x18d4#64
def SG_PC_bu_found : BitVec 64 := 0x1904#64
def SG_PC_bgs_check_hmsg : BitVec 64 := 0x1920#64
def SG_PC_bch_fail : BitVec 64 := 0x19b0#64
def SG_PC_bgs_extract_ranks : BitVec 64 := 0x19b8#64
def SG_PC_ber_l0 : BitVec 64 := 0x1a00#64
def SG_PC_ber_l1 : BitVec 64 := 0x1a40#64
def SG_PC_ber_m : BitVec 64 := 0x1a64#64
def SG_PC_decode_wots : BitVec 64 := 0x1a8c#64
def SG_PC_dw_lim_ok : BitVec 64 := 0x1ad0#64
def SG_PC_dw_red : BitVec 64 := 0x1ae4#64
def SG_PC_dw_red_ns : BitVec 64 := 0x1af0#64
def SG_PC_dw_red_done : BitVec 64 := 0x1af8#64
def SG_PC_dw_loop0 : BitVec 64 := 0x1b2c#64
def SG_PC_dw_n0 : BitVec 64 := 0x1b48#64
def SG_PC_dw_loop1 : BitVec 64 := 0x1b5c#64
def SG_PC_dw_n1 : BitVec 64 := 0x1b78#64
def SG_PC_dw_fail : BitVec 64 := 0x1ba4#64
def SG_PC_run_chain : BitVec 64 := 0x1bac#64
def SG_PC_rc_loop : BitVec 64 := 0x1be0#64
def SG_PC_rc_red : BitVec 64 := 0x1c24#64
def SG_PC_rc_done : BitVec 64 := 0x1c48#64
def SG_PC_hout_red : BitVec 64 := 0x1c4c#64
def SG_PC_write_sig_node : BitVec 64 := 0x1c88#64
def SG_PC_read_sig_node : BitVec 64 := 0x1ca4#64
def SG_PC_bgs_edge_guard : BitVec 64 := 0x1cc0#64
def SG_PC_beg_full : BitVec 64 := 0x1d28#64
def SG_PC_bgs_build_owner : BitVec 64 := 0x1d44#64
def SG_PC_bbo_leaf : BitVec 64 := 0x1d6c#64
def SG_PC_bbo_odd : BitVec 64 := 0x1dfc#64
def SG_PC_bbo_seed_ok : BitVec 64 := 0x1e0c#64
def SG_PC_bbo_lg_call : BitVec 64 := 0x1e58#64
def SG_PC_bbo_lf_done : BitVec 64 := 0x1eec#64
def SG_PC_bbo_climb : BitVec 64 := 0x1ef4#64
def SG_PC_bbo_no_sib : BitVec 64 := 0x1f20#64
def SG_PC_bbo_l_call : BitVec 64 := 0x1f90#64
def SG_PC_bbo_r_call : BitVec 64 := 0x2008#64
def SG_PC_bbo_push : BitVec 64 := 0x20a8#64
def SG_PC_ht_build_tree : BitVec 64 := 0x20f0#64
def SG_PC_hbt_leaf_loop : BitVec 64 := 0x2118#64
def SG_PC_hbt_chain_loop : BitVec 64 := 0x2138#64
def SG_PC_hbt_odd : BitVec 64 := 0x21d0#64
def SG_PC_hbt_seed_ok : BitVec 64 := 0x21e0#64
def SG_PC_hbt_ci_done : BitVec 64 := 0x223c#64
def SG_PC_hbt_full_chain : BitVec 64 := 0x226c#64
def SG_PC_hbt_chain_done : BitVec 64 := 0x2278#64
def SG_PC_hbt_wl : BitVec 64 := 0x22ac#64
def SG_PC_hbt_cp : BitVec 64 := 0x22e4#64
def SG_PC_hbt_zp : BitVec 64 := 0x2310#64
def SG_PC_hbt_zp_done : BitVec 64 := 0x231c#64
def SG_PC_hbt_zero_leaf : BitVec 64 := 0x233c#64
def SG_PC_hbt_leaf_ready : BitVec 64 := 0x2348#64
def SG_PC_hbt_climb : BitVec 64 := 0x2350#64
def SG_PC_hbt_no_auth : BitVec 64 := 0x236c#64
def SG_PC_hbt_merge : BitVec 64 := 0x2398#64
def SG_PC_hbt_mhash : BitVec 64 := 0x23ec#64
def SG_PC_hbt_mh_go : BitVec 64 := 0x2414#64
def SG_PC_hbt_next_leaf : BitVec 64 := 0x248c#64
def SG_PC_hbt_tree_done : BitVec 64 := 0x2494#64
def SG_PC_muladd_limbs : BitVec 64 := 0x24b0#64
def SG_PC_mal_loop : BitVec 64 := 0x24bc#64
def SG_PC_put_bits : BitVec 64 := 0x24e0#64
def SG_PC_pack_sig : BitVec 64 := 0x2530#64
def SG_PC_ps_z : BitVec 64 := 0x2544#64
def SG_PC_ps_hor : BitVec 64 := 0x2558#64
def SG_PC_ps_hor_next : BitVec 64 := 0x25a0#64
def SG_PC_ps_ctr : BitVec 64 := 0x25ac#64
def SG_PC_ps_cp_l : BitVec 64 := 0x25e0#64
def SG_PC_ps_raw : BitVec 64 := 0x260c#64
def SG_PC_ps_raw_r : BitVec 64 := 0x2654#64
def SG_PC_ps_raw_next : BitVec 64 := 0x2668#64
def SG_PC_ps_out : BitVec 64 := 0x2680#64
def SG_PC_memo_hmsg : BitVec 64 := 0x26a4#64
def SG_PC_mh_bad : BitVec 64 := 0x2704#64
def SG_PC_mh_ret : BitVec 64 := 0x2708#64
def SG_PC_memo_reject : BitVec 64 := 0x2710#64
def SG_PC_mr_do_mark : BitVec 64 := 0x2724#64
def SG_PC_mr_no_mark : BitVec 64 := 0x2744#64
def SG_PC_mr_inc : BitVec 64 := 0x2758#64
def SG_PC_hbt_pad_leaf : BitVec 64 := 0x2764#64
def SG_PC_hpl_zero : BitVec 64 := 0x27f4#64

def SG_IDX_start : Nat := 0
def SG_LEN_start : Nat := 308
def SG_CODE_start : List (BitVec 32) := (signCode.drop 0).take 308
set_option maxRecDepth 100000 in
theorem codeAt_SG_start : CodeAt signImage SG_PC_start SG_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_start.toNat - 0x1000) / 4)).take SG_CODE_start.length = SG_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_init_tables : Nat := 308
def SG_LEN_init_tables : Nat := 204
def SG_CODE_init_tables : List (BitVec 32) := (signCode.drop 308).take 204
set_option maxRecDepth 100000 in
theorem codeAt_SG_init_tables : CodeAt signImage SG_PC_init_tables SG_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_init_tables.toNat - 0x1000) / 4)).take SG_CODE_init_tables.length = SG_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_dp : Nat := 512
def SG_LEN_bgs_build_dp : Nat := 41
def SG_CODE_bgs_build_dp : List (BitVec 32) := (signCode.drop 512).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_dp : CodeAt signImage SG_PC_bgs_build_dp SG_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_dp.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_dp.length = SG_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_unrank : Nat := 553
def SG_LEN_bgs_unrank : Nat := 31
def SG_CODE_bgs_unrank : List (BitVec 32) := (signCode.drop 553).take 31
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_unrank : CodeAt signImage SG_PC_bgs_unrank SG_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_unrank.toNat - 0x1000) / 4)).take SG_CODE_bgs_unrank.length = SG_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_check_hmsg : Nat := 584
def SG_LEN_bgs_check_hmsg : Nat := 38
def SG_CODE_bgs_check_hmsg : List (BitVec 32) := (signCode.drop 584).take 38
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_check_hmsg : CodeAt signImage SG_PC_bgs_check_hmsg SG_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take SG_CODE_bgs_check_hmsg.length = SG_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_extract_ranks : Nat := 622
def SG_LEN_bgs_extract_ranks : Nat := 53
def SG_CODE_bgs_extract_ranks : List (BitVec 32) := (signCode.drop 622).take 53
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_extract_ranks : CodeAt signImage SG_PC_bgs_extract_ranks SG_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take SG_CODE_bgs_extract_ranks.length = SG_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_decode_wots : Nat := 675
def SG_LEN_decode_wots : Nat := 72
def SG_CODE_decode_wots : List (BitVec 32) := (signCode.drop 675).take 72
set_option maxRecDepth 100000 in
theorem codeAt_SG_decode_wots : CodeAt signImage SG_PC_decode_wots SG_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_decode_wots.toNat - 0x1000) / 4)).take SG_CODE_decode_wots.length = SG_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_run_chain : Nat := 747
def SG_LEN_run_chain : Nat := 40
def SG_CODE_run_chain : List (BitVec 32) := (signCode.drop 747).take 40
set_option maxRecDepth 100000 in
theorem codeAt_SG_run_chain : CodeAt signImage SG_PC_run_chain SG_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_run_chain.toNat - 0x1000) / 4)).take SG_CODE_run_chain.length = SG_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hout_red : Nat := 787
def SG_LEN_hout_red : Nat := 15
def SG_CODE_hout_red : List (BitVec 32) := (signCode.drop 787).take 15
set_option maxRecDepth 100000 in
theorem codeAt_SG_hout_red : CodeAt signImage SG_PC_hout_red SG_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hout_red.toNat - 0x1000) / 4)).take SG_CODE_hout_red.length = SG_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_write_sig_node : Nat := 802
def SG_LEN_write_sig_node : Nat := 7
def SG_CODE_write_sig_node : List (BitVec 32) := (signCode.drop 802).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_write_sig_node : CodeAt signImage SG_PC_write_sig_node SG_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_write_sig_node.toNat - 0x1000) / 4)).take SG_CODE_write_sig_node.length = SG_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_read_sig_node : Nat := 809
def SG_LEN_read_sig_node : Nat := 7
def SG_CODE_read_sig_node : List (BitVec 32) := (signCode.drop 809).take 7
set_option maxRecDepth 100000 in
theorem codeAt_SG_read_sig_node : CodeAt signImage SG_PC_read_sig_node SG_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_read_sig_node.toNat - 0x1000) / 4)).take SG_CODE_read_sig_node.length = SG_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_edge_guard : Nat := 816
def SG_LEN_bgs_edge_guard : Nat := 33
def SG_CODE_bgs_edge_guard : List (BitVec 32) := (signCode.drop 816).take 33
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_edge_guard : CodeAt signImage SG_PC_bgs_edge_guard SG_CODE_bgs_edge_guard :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_edge_guard.toNat - 0x1000) / 4)).take SG_CODE_bgs_edge_guard.length = SG_CODE_bgs_edge_guard
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_bgs_build_owner : Nat := 849
def SG_LEN_bgs_build_owner : Nat := 235
def SG_CODE_bgs_build_owner : List (BitVec 32) := (signCode.drop 849).take 235
set_option maxRecDepth 100000 in
theorem codeAt_SG_bgs_build_owner : CodeAt signImage SG_PC_bgs_build_owner SG_CODE_bgs_build_owner :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take SG_CODE_bgs_build_owner.length = SG_CODE_bgs_build_owner
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_ht_build_tree : Nat := 1084
def SG_LEN_ht_build_tree : Nat := 240
def SG_CODE_ht_build_tree : List (BitVec 32) := (signCode.drop 1084).take 240
set_option maxRecDepth 100000 in
theorem codeAt_SG_ht_build_tree : CodeAt signImage SG_PC_ht_build_tree SG_CODE_ht_build_tree :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_ht_build_tree.toNat - 0x1000) / 4)).take SG_CODE_ht_build_tree.length = SG_CODE_ht_build_tree
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_muladd_limbs : Nat := 1324
def SG_LEN_muladd_limbs : Nat := 12
def SG_CODE_muladd_limbs : List (BitVec 32) := (signCode.drop 1324).take 12
set_option maxRecDepth 100000 in
theorem codeAt_SG_muladd_limbs : CodeAt signImage SG_PC_muladd_limbs SG_CODE_muladd_limbs :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_muladd_limbs.toNat - 0x1000) / 4)).take SG_CODE_muladd_limbs.length = SG_CODE_muladd_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_put_bits : Nat := 1336
def SG_LEN_put_bits : Nat := 20
def SG_CODE_put_bits : List (BitVec 32) := (signCode.drop 1336).take 20
set_option maxRecDepth 100000 in
theorem codeAt_SG_put_bits : CodeAt signImage SG_PC_put_bits SG_CODE_put_bits :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_put_bits.toNat - 0x1000) / 4)).take SG_CODE_put_bits.length = SG_CODE_put_bits
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_pack_sig : Nat := 1356
def SG_LEN_pack_sig : Nat := 93
def SG_CODE_pack_sig : List (BitVec 32) := (signCode.drop 1356).take 93
set_option maxRecDepth 100000 in
theorem codeAt_SG_pack_sig : CodeAt signImage SG_PC_pack_sig SG_CODE_pack_sig :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_pack_sig.toNat - 0x1000) / 4)).take SG_CODE_pack_sig.length = SG_CODE_pack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_memo_hmsg : Nat := 1449
def SG_LEN_memo_hmsg : Nat := 48
def SG_CODE_memo_hmsg : List (BitVec 32) := (signCode.drop 1449).take 48
set_option maxRecDepth 100000 in
theorem codeAt_SG_memo_hmsg : CodeAt signImage SG_PC_memo_hmsg SG_CODE_memo_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_memo_hmsg.toNat - 0x1000) / 4)).take SG_CODE_memo_hmsg.length = SG_CODE_memo_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def SG_IDX_hbt_pad_leaf : Nat := 1497
def SG_LEN_hbt_pad_leaf : Nat := 41
def SG_CODE_hbt_pad_leaf : List (BitVec 32) := (signCode.drop 1497).take 41
set_option maxRecDepth 100000 in
theorem codeAt_SG_hbt_pad_leaf : CodeAt signImage SG_PC_hbt_pad_leaf SG_CODE_hbt_pad_leaf :=
  ⟨by decide, by decide, by decide,
    (show (signImage.code.drop ((SG_PC_hbt_pad_leaf.toNat - 0x1000) / 4)).take SG_CODE_hbt_pad_leaf.length = SG_CODE_hbt_pad_leaf
      from rfl) ▸ List.take_prefix _ _⟩

def SG_BB_start_0 : Nat × Nat := (0, 1)  -- call @ +0
def SG_BB_start_1 : Nat × Nat := (1, 1)  -- call @ +1
def SG_BB_start_2 : Nat × Nat := (2, 21)  -- straight @ +2
def SG_BB_start_3 : Nat × Nat := (23, 1)  -- ecall @ +23
def SG_BB_start_4 : Nat × Nat := (24, 9)  -- straight @ +24
def SG_BB_start_5 : Nat × Nat := (33, 12)  -- branch-terminated @ +33
def SG_BB_start_6 : Nat × Nat := (45, 9)  -- straight @ +45
def SG_BB_start_7 : Nat × Nat := (54, 1)  -- ecall @ +54
def SG_BB_start_8 : Nat × Nat := (55, 1)  -- call @ +55
def SG_BB_start_9 : Nat × Nat := (56, 1)  -- branch-terminated @ +56
def SG_BB_start_10 : Nat × Nat := (57, 7)  -- branch-terminated @ +57
def SG_BB_start_11 : Nat × Nat := (64, 2)  -- straight @ +64
def SG_BB_start_12 : Nat × Nat := (66, 1)  -- ecall @ +66
def SG_BB_start_13 : Nat × Nat := (67, 7)  -- straight @ +67
def SG_BB_start_14 : Nat × Nat := (74, 1)  -- j @ +74
def SG_BB_start_15 : Nat × Nat := (75, 1)  -- call @ +75
def SG_BB_start_16 : Nat × Nat := (76, 10)  -- straight @ +76
def SG_BB_start_17 : Nat × Nat := (86, 1)  -- call @ +86
def SG_BB_start_18 : Nat × Nat := (87, 9)  -- straight @ +87
def SG_BB_start_19 : Nat × Nat := (96, 5)  -- straight @ +96
def SG_BB_start_20 : Nat × Nat := (101, 1)  -- call @ +101
def SG_BB_start_21 : Nat × Nat := (102, 1)  -- branch-terminated @ +102
def SG_BB_start_22 : Nat × Nat := (103, 2)  -- branch-terminated @ +103
def SG_BB_start_23 : Nat × Nat := (105, 11)  -- straight @ +105
def SG_BB_start_24 : Nat × Nat := (116, 1)  -- j @ +116
def SG_BB_start_25 : Nat × Nat := (117, 6)  -- straight @ +117
def SG_BB_start_26 : Nat × Nat := (123, 1)  -- j @ +123
def SG_BB_start_27 : Nat × Nat := (124, 2)  -- straight @ +124
def SG_BB_start_28 : Nat × Nat := (126, 6)  -- straight @ +126
def SG_BB_start_29 : Nat × Nat := (132, 4)  -- branch-terminated @ +132
def SG_BB_start_30 : Nat × Nat := (136, 1)  -- straight @ +136
def SG_BB_start_31 : Nat × Nat := (137, 1)  -- call @ +137
def SG_BB_start_32 : Nat × Nat := (138, 7)  -- branch-terminated @ +138
def SG_BB_start_33 : Nat × Nat := (145, 3)  -- branch-terminated @ +145
def SG_BB_start_34 : Nat × Nat := (148, 1)  -- straight @ +148
def SG_BB_start_35 : Nat × Nat := (149, 1)  -- j @ +149
def SG_BB_start_36 : Nat × Nat := (150, 1)  -- straight @ +150
def SG_BB_start_37 : Nat × Nat := (151, 3)  -- branch-terminated @ +151
def SG_BB_start_38 : Nat × Nat := (154, 3)  -- straight @ +154
def SG_BB_start_39 : Nat × Nat := (157, 7)  -- straight @ +157
def SG_BB_start_40 : Nat × Nat := (164, 1)  -- call @ +164
def SG_BB_start_41 : Nat × Nat := (165, 2)  -- branch-terminated @ +165
def SG_BB_start_42 : Nat × Nat := (167, 2)  -- straight @ +167
def SG_BB_start_43 : Nat × Nat := (169, 31)  -- straight @ +169
def SG_BB_start_44 : Nat × Nat := (200, 1)  -- ecall @ +200
def SG_BB_start_45 : Nat × Nat := (201, 1)  -- straight @ +201
def SG_BB_start_46 : Nat × Nat := (202, 1)  -- call @ +202
def SG_BB_start_47 : Nat × Nat := (203, 7)  -- branch-terminated @ +203
def SG_BB_start_48 : Nat × Nat := (210, 2)  -- straight @ +210
def SG_BB_start_49 : Nat × Nat := (212, 1)  -- j @ +212
def SG_BB_start_50 : Nat × Nat := (213, 15)  -- straight @ +213
def SG_BB_start_51 : Nat × Nat := (228, 39)  -- straight @ +228
def SG_BB_start_52 : Nat × Nat := (267, 9)  -- straight @ +267
def SG_BB_start_53 : Nat × Nat := (276, 1)  -- ecall @ +276
def SG_BB_start_54 : Nat × Nat := (277, 1)  -- straight @ +277
def SG_BB_start_55 : Nat × Nat := (278, 1)  -- call @ +278
def SG_BB_start_56 : Nat × Nat := (279, 1)  -- branch-terminated @ +279
def SG_BB_start_57 : Nat × Nat := (280, 2)  -- branch-terminated @ +280
def SG_BB_start_58 : Nat × Nat := (282, 1)  -- j @ +282
def SG_BB_start_59 : Nat × Nat := (283, 16)  -- straight @ +283
def SG_BB_start_60 : Nat × Nat := (299, 1)  -- call @ +299
def SG_BB_start_61 : Nat × Nat := (300, 4)  -- branch-terminated @ +300
def SG_BB_start_62 : Nat × Nat := (304, 1)  -- call @ +304
def SG_BB_start_63 : Nat × Nat := (305, 2)  -- straight @ +305
def SG_BB_start_64 : Nat × Nat := (307, 1)  -- ecall @ +307
def SG_BB_init_tables_0 : Nat × Nat := (308, 203)  -- straight @ +0
def SG_BB_init_tables_1 : Nat × Nat := (511, 1)  -- ret @ +203
def SG_BB_bgs_build_dp_0 : Nat × Nat := (512, 3)  -- straight @ +0
def SG_BB_bgs_build_dp_1 : Nat × Nat := (515, 4)  -- branch-terminated @ +3
def SG_BB_bgs_build_dp_2 : Nat × Nat := (519, 7)  -- straight @ +7
def SG_BB_bgs_build_dp_3 : Nat × Nat := (526, 4)  -- straight @ +14
def SG_BB_bgs_build_dp_4 : Nat × Nat := (530, 2)  -- straight @ +18
def SG_BB_bgs_build_dp_5 : Nat × Nat := (532, 10)  -- branch-terminated @ +20
def SG_BB_bgs_build_dp_6 : Nat × Nat := (542, 1)  -- branch-terminated @ +30
def SG_BB_bgs_build_dp_7 : Nat × Nat := (543, 7)  -- branch-terminated @ +31
def SG_BB_bgs_build_dp_8 : Nat × Nat := (550, 2)  -- branch-terminated @ +38
def SG_BB_bgs_build_dp_9 : Nat × Nat := (552, 1)  -- ret @ +40
def SG_BB_bgs_unrank_0 : Nat × Nat := (553, 9)  -- straight @ +0
def SG_BB_bgs_unrank_1 : Nat × Nat := (562, 3)  -- straight @ +9
def SG_BB_bgs_unrank_2 : Nat × Nat := (565, 9)  -- branch-terminated @ +12
def SG_BB_bgs_unrank_3 : Nat × Nat := (574, 2)  -- straight @ +21
def SG_BB_bgs_unrank_4 : Nat × Nat := (576, 1)  -- j @ +23
def SG_BB_bgs_unrank_5 : Nat × Nat := (577, 5)  -- branch-terminated @ +24
def SG_BB_bgs_unrank_6 : Nat × Nat := (582, 1)  -- straight @ +29
def SG_BB_bgs_unrank_7 : Nat × Nat := (583, 1)  -- ret @ +30
def SG_BB_bgs_check_hmsg_0 : Nat × Nat := (584, 12)  -- branch-terminated @ +0
def SG_BB_bgs_check_hmsg_1 : Nat × Nat := (596, 4)  -- branch-terminated @ +12
def SG_BB_bgs_check_hmsg_2 : Nat × Nat := (600, 10)  -- branch-terminated @ +16
def SG_BB_bgs_check_hmsg_3 : Nat × Nat := (610, 8)  -- branch-terminated @ +26
def SG_BB_bgs_check_hmsg_4 : Nat × Nat := (618, 1)  -- straight @ +34
def SG_BB_bgs_check_hmsg_5 : Nat × Nat := (619, 1)  -- ret @ +35
def SG_BB_bgs_check_hmsg_6 : Nat × Nat := (620, 1)  -- straight @ +36
def SG_BB_bgs_check_hmsg_7 : Nat × Nat := (621, 1)  -- ret @ +37
def SG_BB_bgs_extract_ranks_0 : Nat × Nat := (622, 18)  -- straight @ +0
def SG_BB_bgs_extract_ranks_1 : Nat × Nat := (640, 7)  -- branch-terminated @ +18
def SG_BB_bgs_extract_ranks_2 : Nat × Nat := (647, 9)  -- straight @ +25
def SG_BB_bgs_extract_ranks_3 : Nat × Nat := (656, 7)  -- branch-terminated @ +34
def SG_BB_bgs_extract_ranks_4 : Nat × Nat := (663, 2)  -- straight @ +41
def SG_BB_bgs_extract_ranks_5 : Nat × Nat := (665, 9)  -- branch-terminated @ +43
def SG_BB_bgs_extract_ranks_6 : Nat × Nat := (674, 1)  -- ret @ +52
def SG_BB_decode_wots_0 : Nat × Nat := (675, 9)  -- branch-terminated @ +0
def SG_BB_decode_wots_1 : Nat × Nat := (684, 5)  -- branch-terminated @ +9
def SG_BB_decode_wots_2 : Nat × Nat := (689, 1)  -- branch-terminated @ +14
def SG_BB_decode_wots_3 : Nat × Nat := (690, 2)  -- branch-terminated @ +15
def SG_BB_decode_wots_4 : Nat × Nat := (692, 5)  -- branch-terminated @ +17
def SG_BB_decode_wots_5 : Nat × Nat := (697, 2)  -- branch-terminated @ +22
def SG_BB_decode_wots_6 : Nat × Nat := (699, 1)  -- straight @ +24
def SG_BB_decode_wots_7 : Nat × Nat := (700, 2)  -- branch-terminated @ +25
def SG_BB_decode_wots_8 : Nat × Nat := (702, 13)  -- straight @ +27
def SG_BB_decode_wots_9 : Nat × Nat := (715, 5)  -- branch-terminated @ +40
def SG_BB_decode_wots_10 : Nat × Nat := (720, 2)  -- straight @ +45
def SG_BB_decode_wots_11 : Nat × Nat := (722, 3)  -- branch-terminated @ +47
def SG_BB_decode_wots_12 : Nat × Nat := (725, 2)  -- straight @ +50
def SG_BB_decode_wots_13 : Nat × Nat := (727, 5)  -- branch-terminated @ +52
def SG_BB_decode_wots_14 : Nat × Nat := (732, 2)  -- straight @ +57
def SG_BB_decode_wots_15 : Nat × Nat := (734, 3)  -- branch-terminated @ +59
def SG_BB_decode_wots_16 : Nat × Nat := (737, 1)  -- branch-terminated @ +62
def SG_BB_decode_wots_17 : Nat × Nat := (738, 2)  -- branch-terminated @ +63
def SG_BB_decode_wots_18 : Nat × Nat := (740, 4)  -- straight @ +65
def SG_BB_decode_wots_19 : Nat × Nat := (744, 1)  -- ret @ +69
def SG_BB_decode_wots_20 : Nat × Nat := (745, 1)  -- straight @ +70
def SG_BB_decode_wots_21 : Nat × Nat := (746, 1)  -- ret @ +71
def SG_BB_run_chain_0 : Nat × Nat := (747, 1)  -- branch-terminated @ +0
def SG_BB_run_chain_1 : Nat × Nat := (748, 12)  -- straight @ +1
def SG_BB_run_chain_2 : Nat × Nat := (760, 10)  -- straight @ +13
def SG_BB_run_chain_3 : Nat × Nat := (770, 1)  -- ecall @ +23
def SG_BB_run_chain_4 : Nat × Nat := (771, 5)  -- branch-terminated @ +24
def SG_BB_run_chain_5 : Nat × Nat := (776, 1)  -- straight @ +29
def SG_BB_run_chain_6 : Nat × Nat := (777, 9)  -- branch-terminated @ +30
def SG_BB_run_chain_7 : Nat × Nat := (786, 1)  -- ret @ +39
def SG_BB_hout_red_0 : Nat × Nat := (787, 14)  -- straight @ +0
def SG_BB_hout_red_1 : Nat × Nat := (801, 1)  -- ret @ +14
def SG_BB_write_sig_node_0 : Nat × Nat := (802, 6)  -- straight @ +0
def SG_BB_write_sig_node_1 : Nat × Nat := (808, 1)  -- ret @ +6
def SG_BB_read_sig_node_0 : Nat × Nat := (809, 6)  -- straight @ +0
def SG_BB_read_sig_node_1 : Nat × Nat := (815, 1)  -- ret @ +6
def SG_BB_bgs_edge_guard_0 : Nat × Nat := (816, 6)  -- branch-terminated @ +0
def SG_BB_bgs_edge_guard_1 : Nat × Nat := (822, 8)  -- straight @ +6
def SG_BB_bgs_edge_guard_2 : Nat × Nat := (830, 1)  -- call @ +14
def SG_BB_bgs_edge_guard_3 : Nat × Nat := (831, 1)  -- straight @ +15
def SG_BB_bgs_edge_guard_4 : Nat × Nat := (832, 1)  -- call @ +16
def SG_BB_bgs_edge_guard_5 : Nat × Nat := (833, 5)  -- straight @ +17
def SG_BB_bgs_edge_guard_6 : Nat × Nat := (838, 1)  -- call @ +22
def SG_BB_bgs_edge_guard_7 : Nat × Nat := (839, 2)  -- straight @ +23
def SG_BB_bgs_edge_guard_8 : Nat × Nat := (841, 1)  -- ret @ +25
def SG_BB_bgs_edge_guard_9 : Nat × Nat := (842, 3)  -- straight @ +26
def SG_BB_bgs_edge_guard_10 : Nat × Nat := (845, 1)  -- call @ +29
def SG_BB_bgs_edge_guard_11 : Nat × Nat := (846, 2)  -- straight @ +30
def SG_BB_bgs_edge_guard_12 : Nat × Nat := (848, 1)  -- ret @ +32
def SG_BB_bgs_build_owner_0 : Nat × Nat := (849, 10)  -- straight @ +0
def SG_BB_bgs_build_owner_1 : Nat × Nat := (859, 2)  -- branch-terminated @ +10
def SG_BB_bgs_build_owner_2 : Nat × Nat := (861, 22)  -- straight @ +12
def SG_BB_bgs_build_owner_3 : Nat × Nat := (883, 1)  -- ecall @ +34
def SG_BB_bgs_build_owner_4 : Nat × Nat := (884, 10)  -- straight @ +35
def SG_BB_bgs_build_owner_5 : Nat × Nat := (894, 1)  -- j @ +45
def SG_BB_bgs_build_owner_6 : Nat × Nat := (895, 4)  -- straight @ +46
def SG_BB_bgs_build_owner_7 : Nat × Nat := (899, 15)  -- branch-terminated @ +50
def SG_BB_bgs_build_owner_8 : Nat × Nat := (914, 4)  -- straight @ +65
def SG_BB_bgs_build_owner_9 : Nat × Nat := (918, 1)  -- call @ +69
def SG_BB_bgs_build_owner_10 : Nat × Nat := (919, 1)  -- branch-terminated @ +70
def SG_BB_bgs_build_owner_11 : Nat × Nat := (920, 32)  -- straight @ +71
def SG_BB_bgs_build_owner_12 : Nat × Nat := (952, 1)  -- ecall @ +103
def SG_BB_bgs_build_owner_13 : Nat × Nat := (953, 1)  -- straight @ +104
def SG_BB_bgs_build_owner_14 : Nat × Nat := (954, 1)  -- call @ +105
def SG_BB_bgs_build_owner_15 : Nat × Nat := (955, 2)  -- straight @ +106
def SG_BB_bgs_build_owner_16 : Nat × Nat := (957, 2)  -- branch-terminated @ +108
def SG_BB_bgs_build_owner_17 : Nat × Nat := (959, 7)  -- branch-terminated @ +110
def SG_BB_bgs_build_owner_18 : Nat × Nat := (966, 2)  -- straight @ +117
def SG_BB_bgs_build_owner_19 : Nat × Nat := (968, 23)  -- branch-terminated @ +119
def SG_BB_bgs_build_owner_20 : Nat × Nat := (991, 5)  -- straight @ +142
def SG_BB_bgs_build_owner_21 : Nat × Nat := (996, 1)  -- call @ +147
def SG_BB_bgs_build_owner_22 : Nat × Nat := (997, 24)  -- branch-terminated @ +148
def SG_BB_bgs_build_owner_23 : Nat × Nat := (1021, 5)  -- straight @ +172
def SG_BB_bgs_build_owner_24 : Nat × Nat := (1026, 1)  -- call @ +177
def SG_BB_bgs_build_owner_25 : Nat × Nat := (1027, 33)  -- straight @ +178
def SG_BB_bgs_build_owner_26 : Nat × Nat := (1060, 1)  -- ecall @ +211
def SG_BB_bgs_build_owner_27 : Nat × Nat := (1061, 2)  -- straight @ +212
def SG_BB_bgs_build_owner_28 : Nat × Nat := (1063, 1)  -- call @ +214
def SG_BB_bgs_build_owner_29 : Nat × Nat := (1064, 1)  -- straight @ +215
def SG_BB_bgs_build_owner_30 : Nat × Nat := (1065, 1)  -- j @ +216
def SG_BB_bgs_build_owner_31 : Nat × Nat := (1066, 9)  -- branch-terminated @ +217
def SG_BB_bgs_build_owner_32 : Nat × Nat := (1075, 8)  -- straight @ +226
def SG_BB_bgs_build_owner_33 : Nat × Nat := (1083, 1)  -- ret @ +234
def SG_BB_ht_build_tree_0 : Nat × Nat := (1084, 10)  -- straight @ +0
def SG_BB_ht_build_tree_1 : Nat × Nat := (1094, 6)  -- branch-terminated @ +10
def SG_BB_ht_build_tree_2 : Nat × Nat := (1100, 2)  -- straight @ +16
def SG_BB_ht_build_tree_3 : Nat × Nat := (1102, 2)  -- branch-terminated @ +18
def SG_BB_ht_build_tree_4 : Nat × Nat := (1104, 24)  -- straight @ +20
def SG_BB_ht_build_tree_5 : Nat × Nat := (1128, 1)  -- ecall @ +44
def SG_BB_ht_build_tree_6 : Nat × Nat := (1129, 10)  -- straight @ +45
def SG_BB_ht_build_tree_7 : Nat × Nat := (1139, 1)  -- j @ +55
def SG_BB_ht_build_tree_8 : Nat × Nat := (1140, 4)  -- straight @ +56
def SG_BB_ht_build_tree_9 : Nat × Nat := (1144, 8)  -- branch-terminated @ +60
def SG_BB_ht_build_tree_10 : Nat × Nat := (1152, 7)  -- straight @ +68
def SG_BB_ht_build_tree_11 : Nat × Nat := (1159, 1)  -- call @ +75
def SG_BB_ht_build_tree_12 : Nat × Nat := (1160, 4)  -- branch-terminated @ +76
def SG_BB_ht_build_tree_13 : Nat × Nat := (1164, 3)  -- straight @ +80
def SG_BB_ht_build_tree_14 : Nat × Nat := (1167, 1)  -- call @ +83
def SG_BB_ht_build_tree_15 : Nat × Nat := (1168, 2)  -- branch-terminated @ +84
def SG_BB_ht_build_tree_16 : Nat × Nat := (1170, 7)  -- straight @ +86
def SG_BB_ht_build_tree_17 : Nat × Nat := (1177, 1)  -- call @ +93
def SG_BB_ht_build_tree_18 : Nat × Nat := (1178, 1)  -- j @ +94
def SG_BB_ht_build_tree_19 : Nat × Nat := (1179, 2)  -- straight @ +95
def SG_BB_ht_build_tree_20 : Nat × Nat := (1181, 1)  -- call @ +97
def SG_BB_ht_build_tree_21 : Nat × Nat := (1182, 10)  -- branch-terminated @ +98
def SG_BB_ht_build_tree_22 : Nat × Nat := (1192, 1)  -- branch-terminated @ +108
def SG_BB_ht_build_tree_23 : Nat × Nat := (1193, 2)  -- branch-terminated @ +109
def SG_BB_ht_build_tree_24 : Nat × Nat := (1195, 14)  -- straight @ +111
def SG_BB_ht_build_tree_25 : Nat × Nat := (1209, 6)  -- branch-terminated @ +125
def SG_BB_ht_build_tree_26 : Nat × Nat := (1215, 5)  -- branch-terminated @ +131
def SG_BB_ht_build_tree_27 : Nat × Nat := (1220, 3)  -- branch-terminated @ +136
def SG_BB_ht_build_tree_28 : Nat × Nat := (1223, 4)  -- straight @ +139
def SG_BB_ht_build_tree_29 : Nat × Nat := (1227, 1)  -- ecall @ +143
def SG_BB_ht_build_tree_30 : Nat × Nat := (1228, 1)  -- straight @ +144
def SG_BB_ht_build_tree_31 : Nat × Nat := (1229, 1)  -- call @ +145
def SG_BB_ht_build_tree_32 : Nat × Nat := (1230, 1)  -- j @ +146
def SG_BB_ht_build_tree_33 : Nat × Nat := (1231, 3)  -- straight @ +147
def SG_BB_ht_build_tree_34 : Nat × Nat := (1234, 2)  -- straight @ +150
def SG_BB_ht_build_tree_35 : Nat × Nat := (1236, 1)  -- branch-terminated @ +152
def SG_BB_ht_build_tree_36 : Nat × Nat := (1237, 1)  -- branch-terminated @ +153
def SG_BB_ht_build_tree_37 : Nat × Nat := (1238, 3)  -- branch-terminated @ +154
def SG_BB_ht_build_tree_38 : Nat × Nat := (1241, 1)  -- straight @ +157
def SG_BB_ht_build_tree_39 : Nat × Nat := (1242, 1)  -- call @ +158
def SG_BB_ht_build_tree_40 : Nat × Nat := (1243, 1)  -- branch-terminated @ +159
def SG_BB_ht_build_tree_41 : Nat × Nat := (1244, 2)  -- branch-terminated @ +160
def SG_BB_ht_build_tree_42 : Nat × Nat := (1246, 7)  -- straight @ +162
def SG_BB_ht_build_tree_43 : Nat × Nat := (1253, 1)  -- j @ +169
def SG_BB_ht_build_tree_44 : Nat × Nat := (1254, 10)  -- branch-terminated @ +170
def SG_BB_ht_build_tree_45 : Nat × Nat := (1264, 2)  -- branch-terminated @ +180
def SG_BB_ht_build_tree_46 : Nat × Nat := (1266, 8)  -- straight @ +182
def SG_BB_ht_build_tree_47 : Nat × Nat := (1274, 1)  -- j @ +190
def SG_BB_ht_build_tree_48 : Nat × Nat := (1275, 2)  -- branch-terminated @ +191
def SG_BB_ht_build_tree_49 : Nat × Nat := (1277, 3)  -- branch-terminated @ +193
def SG_BB_ht_build_tree_50 : Nat × Nat := (1280, 4)  -- straight @ +196
def SG_BB_ht_build_tree_51 : Nat × Nat := (1284, 1)  -- j @ +200
def SG_BB_ht_build_tree_52 : Nat × Nat := (1285, 25)  -- straight @ +201
def SG_BB_ht_build_tree_53 : Nat × Nat := (1310, 1)  -- ecall @ +226
def SG_BB_ht_build_tree_54 : Nat × Nat := (1311, 1)  -- straight @ +227
def SG_BB_ht_build_tree_55 : Nat × Nat := (1312, 1)  -- call @ +228
def SG_BB_ht_build_tree_56 : Nat × Nat := (1313, 1)  -- straight @ +229
def SG_BB_ht_build_tree_57 : Nat × Nat := (1314, 1)  -- j @ +230
def SG_BB_ht_build_tree_58 : Nat × Nat := (1315, 2)  -- branch-terminated @ +231
def SG_BB_ht_build_tree_59 : Nat × Nat := (1317, 6)  -- straight @ +233
def SG_BB_ht_build_tree_60 : Nat × Nat := (1323, 1)  -- ret @ +239
def SG_BB_muladd_limbs_0 : Nat × Nat := (1324, 3)  -- straight @ +0
def SG_BB_muladd_limbs_1 : Nat × Nat := (1327, 8)  -- branch-terminated @ +3
def SG_BB_muladd_limbs_2 : Nat × Nat := (1335, 1)  -- ret @ +11
def SG_BB_put_bits_0 : Nat × Nat := (1336, 19)  -- straight @ +0
def SG_BB_put_bits_1 : Nat × Nat := (1355, 1)  -- ret @ +19
def SG_BB_pack_sig_0 : Nat × Nat := (1356, 5)  -- straight @ +0
def SG_BB_pack_sig_1 : Nat × Nat := (1361, 4)  -- branch-terminated @ +5
def SG_BB_pack_sig_2 : Nat × Nat := (1365, 1)  -- straight @ +9
def SG_BB_pack_sig_3 : Nat × Nat := (1366, 2)  -- branch-terminated @ +10
def SG_BB_pack_sig_4 : Nat × Nat := (1368, 1)  -- straight @ +12
def SG_BB_pack_sig_5 : Nat × Nat := (1369, 1)  -- call @ +13
def SG_BB_pack_sig_6 : Nat × Nat := (1370, 13)  -- straight @ +14
def SG_BB_pack_sig_7 : Nat × Nat := (1383, 1)  -- call @ +27
def SG_BB_pack_sig_8 : Nat × Nat := (1384, 2)  -- branch-terminated @ +28
def SG_BB_pack_sig_9 : Nat × Nat := (1386, 1)  -- straight @ +30
def SG_BB_pack_sig_10 : Nat × Nat := (1387, 6)  -- straight @ +31
def SG_BB_pack_sig_11 : Nat × Nat := (1393, 1)  -- call @ +37
def SG_BB_pack_sig_12 : Nat × Nat := (1394, 2)  -- branch-terminated @ +38
def SG_BB_pack_sig_13 : Nat × Nat := (1396, 4)  -- straight @ +40
def SG_BB_pack_sig_14 : Nat × Nat := (1400, 6)  -- branch-terminated @ +44
def SG_BB_pack_sig_15 : Nat × Nat := (1406, 5)  -- straight @ +50
def SG_BB_pack_sig_16 : Nat × Nat := (1411, 1)  -- straight @ +55
def SG_BB_pack_sig_17 : Nat × Nat := (1412, 1)  -- call @ +56
def SG_BB_pack_sig_18 : Nat × Nat := (1413, 3)  -- straight @ +57
def SG_BB_pack_sig_19 : Nat × Nat := (1416, 1)  -- call @ +60
def SG_BB_pack_sig_20 : Nat × Nat := (1417, 2)  -- branch-terminated @ +61
def SG_BB_pack_sig_21 : Nat × Nat := (1419, 6)  -- straight @ +63
def SG_BB_pack_sig_22 : Nat × Nat := (1425, 1)  -- call @ +69
def SG_BB_pack_sig_23 : Nat × Nat := (1426, 2)  -- straight @ +70
def SG_BB_pack_sig_24 : Nat × Nat := (1428, 1)  -- j @ +72
def SG_BB_pack_sig_25 : Nat × Nat := (1429, 3)  -- straight @ +73
def SG_BB_pack_sig_26 : Nat × Nat := (1432, 1)  -- call @ +76
def SG_BB_pack_sig_27 : Nat × Nat := (1433, 1)  -- straight @ +77
def SG_BB_pack_sig_28 : Nat × Nat := (1434, 2)  -- branch-terminated @ +78
def SG_BB_pack_sig_29 : Nat × Nat := (1436, 4)  -- straight @ +80
def SG_BB_pack_sig_30 : Nat × Nat := (1440, 6)  -- branch-terminated @ +84
def SG_BB_pack_sig_31 : Nat × Nat := (1446, 2)  -- straight @ +90
def SG_BB_pack_sig_32 : Nat × Nat := (1448, 1)  -- ret @ +92
def SG_BB_memo_hmsg_0 : Nat × Nat := (1449, 1)  -- straight @ +0
def SG_BB_memo_hmsg_1 : Nat × Nat := (1450, 1)  -- call @ +1
def SG_BB_memo_hmsg_2 : Nat × Nat := (1451, 1)  -- branch-terminated @ +2
def SG_BB_memo_hmsg_3 : Nat × Nat := (1452, 12)  -- branch-terminated @ +3
def SG_BB_memo_hmsg_4 : Nat × Nat := (1464, 9)  -- branch-terminated @ +15
def SG_BB_memo_hmsg_5 : Nat × Nat := (1473, 1)  -- straight @ +24
def SG_BB_memo_hmsg_6 : Nat × Nat := (1474, 1)  -- straight @ +25
def SG_BB_memo_hmsg_7 : Nat × Nat := (1475, 1)  -- ret @ +26
def SG_BB_memo_hmsg_8 : Nat × Nat := (1476, 2)  -- branch-terminated @ +27
def SG_BB_memo_hmsg_9 : Nat × Nat := (1478, 2)  -- branch-terminated @ +29
def SG_BB_memo_hmsg_10 : Nat × Nat := (1480, 1)  -- straight @ +31
def SG_BB_memo_hmsg_11 : Nat × Nat := (1481, 8)  -- straight @ +32
def SG_BB_memo_hmsg_12 : Nat × Nat := (1489, 4)  -- branch-terminated @ +40
def SG_BB_memo_hmsg_13 : Nat × Nat := (1493, 1)  -- j @ +44
def SG_BB_memo_hmsg_14 : Nat × Nat := (1494, 2)  -- straight @ +45
def SG_BB_memo_hmsg_15 : Nat × Nat := (1496, 1)  -- j @ +47
def SG_BB_hbt_pad_leaf_0 : Nat × Nat := (1497, 21)  -- straight @ +0
def SG_BB_hbt_pad_leaf_1 : Nat × Nat := (1518, 1)  -- ecall @ +21
def SG_BB_hbt_pad_leaf_2 : Nat × Nat := (1519, 14)  -- straight @ +22
def SG_BB_hbt_pad_leaf_3 : Nat × Nat := (1533, 3)  -- branch-terminated @ +36
def SG_BB_hbt_pad_leaf_4 : Nat × Nat := (1536, 1)  -- straight @ +39
def SG_BB_hbt_pad_leaf_5 : Nat × Nat := (1537, 1)  -- j @ +40

def SG_CALL_start_init_tables : Nat := 0
def SG_CALLPC_start_init_tables : BitVec 64 := 0x1000#64
def SG_CALL_start_bgs_build_dp : Nat := 1
def SG_CALLPC_start_bgs_build_dp : BitVec 64 := 0x1004#64
def SG_CALL_start_memo_hmsg : Nat := 55
def SG_CALLPC_start_memo_hmsg : BitVec 64 := 0x10dc#64
def SG_CALL_start_bgs_extract_ranks : Nat := 75
def SG_CALLPC_start_bgs_extract_ranks : BitVec 64 := 0x112c#64
def SG_CALL_start_write_sig_node_1 : Nat := 86
def SG_CALLPC_start_write_sig_node_1 : BitVec 64 := 0x1158#64
def SG_CALL_start_bgs_unrank : Nat := 101
def SG_CALLPC_start_bgs_unrank : BitVec 64 := 0x1194#64
def SG_CALL_start_bgs_build_owner : Nat := 137
def SG_CALLPC_start_bgs_build_owner : BitVec 64 := 0x1224#64
def SG_CALL_start_write_sig_node_2 : Nat := 164
def SG_CALLPC_start_write_sig_node_2 : BitVec 64 := 0x1290#64
def SG_CALL_start_hout_red : Nat := 202
def SG_CALLPC_start_hout_red : BitVec 64 := 0x1328#64
def SG_CALL_start_decode_wots : Nat := 278
def SG_CALLPC_start_decode_wots : BitVec 64 := 0x1458#64
def SG_CALL_start_ht_build_tree : Nat := 299
def SG_CALLPC_start_ht_build_tree : BitVec 64 := 0x14ac#64
def SG_CALL_start_pack_sig : Nat := 304
def SG_CALLPC_start_pack_sig : BitVec 64 := 0x14c0#64
def SG_CALL_bgs_edge_guard_run_chain_1 : Nat := 830
def SG_CALLPC_bgs_edge_guard_run_chain_1 : BitVec 64 := 0x1cf8#64
def SG_CALL_bgs_edge_guard_write_sig_node : Nat := 832
def SG_CALLPC_bgs_edge_guard_write_sig_node : BitVec 64 := 0x1d00#64
def SG_CALL_bgs_edge_guard_run_chain_2 : Nat := 838
def SG_CALLPC_bgs_edge_guard_run_chain_2 : BitVec 64 := 0x1d18#64
def SG_CALL_bgs_edge_guard_run_chain_3 : Nat := 845
def SG_CALLPC_bgs_edge_guard_run_chain_3 : BitVec 64 := 0x1d34#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_1 : Nat := 918
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_1 : BitVec 64 := 0x1e58#64
def SG_CALL_bgs_build_owner_hout_red_1 : Nat := 954
def SG_CALLPC_bgs_build_owner_hout_red_1 : BitVec 64 := 0x1ee8#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_2 : Nat := 996
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_2 : BitVec 64 := 0x1f90#64
def SG_CALL_bgs_build_owner_bgs_edge_guard_3 : Nat := 1026
def SG_CALLPC_bgs_build_owner_bgs_edge_guard_3 : BitVec 64 := 0x2008#64
def SG_CALL_bgs_build_owner_hout_red_2 : Nat := 1063
def SG_CALLPC_bgs_build_owner_hout_red_2 : BitVec 64 := 0x209c#64
def SG_CALL_ht_build_tree_run_chain_1 : Nat := 1159
def SG_CALLPC_ht_build_tree_run_chain_1 : BitVec 64 := 0x221c#64
def SG_CALL_ht_build_tree_write_sig_node_1 : Nat := 1167
def SG_CALLPC_ht_build_tree_write_sig_node_1 : BitVec 64 := 0x223c#64
def SG_CALL_ht_build_tree_run_chain_2 : Nat := 1177
def SG_CALLPC_ht_build_tree_run_chain_2 : BitVec 64 := 0x2264#64
def SG_CALL_ht_build_tree_run_chain_3 : Nat := 1181
def SG_CALLPC_ht_build_tree_run_chain_3 : BitVec 64 := 0x2274#64
def SG_CALL_ht_build_tree_hout_red_1 : Nat := 1229
def SG_CALLPC_ht_build_tree_hout_red_1 : BitVec 64 := 0x2334#64
def SG_CALL_ht_build_tree_write_sig_node_2 : Nat := 1242
def SG_CALLPC_ht_build_tree_write_sig_node_2 : BitVec 64 := 0x2368#64
def SG_CALL_ht_build_tree_hout_red_2 : Nat := 1312
def SG_CALLPC_ht_build_tree_hout_red_2 : BitVec 64 := 0x2480#64
def SG_CALL_pack_sig_read_sig_node_1 : Nat := 1369
def SG_CALLPC_pack_sig_read_sig_node_1 : BitVec 64 := 0x2564#64
def SG_CALL_pack_sig_muladd_limbs_1 : Nat := 1383
def SG_CALLPC_pack_sig_muladd_limbs_1 : BitVec 64 := 0x259c#64
def SG_CALL_pack_sig_muladd_limbs_2 : Nat := 1393
def SG_CALLPC_pack_sig_muladd_limbs_2 : BitVec 64 := 0x25c4#64
def SG_CALL_pack_sig_read_sig_node_2 : Nat := 1412
def SG_CALLPC_pack_sig_read_sig_node_2 : BitVec 64 := 0x2610#64
def SG_CALL_pack_sig_put_bits_1 : Nat := 1416
def SG_CALLPC_pack_sig_put_bits_1 : BitVec 64 := 0x2620#64
def SG_CALL_pack_sig_put_bits_2 : Nat := 1425
def SG_CALLPC_pack_sig_put_bits_2 : BitVec 64 := 0x2644#64
def SG_CALL_pack_sig_put_bits_3 : Nat := 1432
def SG_CALLPC_pack_sig_put_bits_3 : BitVec 64 := 0x2660#64
def SG_CALL_memo_hmsg_bgs_check_hmsg : Nat := 1450
def SG_CALLPC_memo_hmsg_bgs_check_hmsg : BitVec 64 := 0x26a8#64

theorem SG_PC_start_eq_images : SG_PC_start = Images.SG_PC_start := rfl
theorem SG_PC_sign_hmsg_setup_eq_images : SG_PC_sign_hmsg_setup = Images.SG_PC_sign_hmsg_setup := rfl
theorem SG_PC_sign_hmsg_loop_eq_images : SG_PC_sign_hmsg_loop = Images.SG_PC_sign_hmsg_loop := rfl
theorem SG_PC_sign_hmsg_next_eq_images : SG_PC_sign_hmsg_next = Images.SG_PC_sign_hmsg_next := rfl
theorem SG_PC_sign_fail_eq_images : SG_PC_sign_fail = Images.SG_PC_sign_fail := rfl
theorem SG_PC_sign_reject_eq_images : SG_PC_sign_reject = Images.SG_PC_sign_reject := rfl
theorem SG_PC_sign_hmsg_ok_eq_images : SG_PC_sign_hmsg_ok = Images.SG_PC_sign_hmsg_ok := rfl
theorem SG_PC_sign_bgs_layer_eq_images : SG_PC_sign_bgs_layer = Images.SG_PC_sign_bgs_layer := rfl
theorem SG_PC_bo_l1_eq_images : SG_PC_bo_l1 = Images.SG_PC_bo_l1 := rfl
theorem SG_PC_bo_top_eq_images : SG_PC_bo_top = Images.SG_PC_bo_top := rfl
theorem SG_PC_bo_leaf_eq_images : SG_PC_bo_leaf = Images.SG_PC_bo_leaf := rfl
theorem SG_PC_sign_bgs_tau_eq_images : SG_PC_sign_bgs_tau = Images.SG_PC_sign_bgs_tau := rfl
theorem SG_PC_sbt_not_open_eq_images : SG_PC_sbt_not_open = Images.SG_PC_sbt_not_open := rfl
theorem SG_PC_sbl_swap_rcur_eq_images : SG_PC_sbl_swap_rcur = Images.SG_PC_sbl_swap_rcur := rfl
theorem SG_PC_sbl_next_eq_images : SG_PC_sbl_next = Images.SG_PC_sbl_next := rfl
theorem SG_PC_sign_u_level_eq_images : SG_PC_sign_u_level = Images.SG_PC_sign_u_level := rfl
theorem SG_PC_sign_u_pair_eq_images : SG_PC_sign_u_pair = Images.SG_PC_sign_u_pair := rfl
theorem SG_PC_sign_u_merged_eq_images : SG_PC_sign_u_merged = Images.SG_PC_sign_u_merged := rfl
theorem SG_PC_sign_ht_loop_eq_images : SG_PC_sign_ht_loop = Images.SG_PC_sign_ht_loop := rfl
theorem SG_PC_sign_hwots_loop_eq_images : SG_PC_sign_hwots_loop = Images.SG_PC_sign_hwots_loop := rfl
theorem SG_PC_sign_hwots_ok_eq_images : SG_PC_sign_hwots_ok = Images.SG_PC_sign_hwots_ok := rfl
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
theorem SG_PC_decode_wots_eq_images : SG_PC_decode_wots = Images.SG_PC_decode_wots := rfl
theorem SG_PC_dw_lim_ok_eq_images : SG_PC_dw_lim_ok = Images.SG_PC_dw_lim_ok := rfl
theorem SG_PC_dw_red_eq_images : SG_PC_dw_red = Images.SG_PC_dw_red := rfl
theorem SG_PC_dw_red_ns_eq_images : SG_PC_dw_red_ns = Images.SG_PC_dw_red_ns := rfl
theorem SG_PC_dw_red_done_eq_images : SG_PC_dw_red_done = Images.SG_PC_dw_red_done := rfl
theorem SG_PC_dw_loop0_eq_images : SG_PC_dw_loop0 = Images.SG_PC_dw_loop0 := rfl
theorem SG_PC_dw_n0_eq_images : SG_PC_dw_n0 = Images.SG_PC_dw_n0 := rfl
theorem SG_PC_dw_loop1_eq_images : SG_PC_dw_loop1 = Images.SG_PC_dw_loop1 := rfl
theorem SG_PC_dw_n1_eq_images : SG_PC_dw_n1 = Images.SG_PC_dw_n1 := rfl
theorem SG_PC_dw_fail_eq_images : SG_PC_dw_fail = Images.SG_PC_dw_fail := rfl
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
theorem SG_PC_bbo_leaf_eq_images : SG_PC_bbo_leaf = Images.SG_PC_bbo_leaf := rfl
theorem SG_PC_bbo_odd_eq_images : SG_PC_bbo_odd = Images.SG_PC_bbo_odd := rfl
theorem SG_PC_bbo_seed_ok_eq_images : SG_PC_bbo_seed_ok = Images.SG_PC_bbo_seed_ok := rfl
theorem SG_PC_bbo_lg_call_eq_images : SG_PC_bbo_lg_call = Images.SG_PC_bbo_lg_call := rfl
theorem SG_PC_bbo_lf_done_eq_images : SG_PC_bbo_lf_done = Images.SG_PC_bbo_lf_done := rfl
theorem SG_PC_bbo_climb_eq_images : SG_PC_bbo_climb = Images.SG_PC_bbo_climb := rfl
theorem SG_PC_bbo_no_sib_eq_images : SG_PC_bbo_no_sib = Images.SG_PC_bbo_no_sib := rfl
theorem SG_PC_bbo_l_call_eq_images : SG_PC_bbo_l_call = Images.SG_PC_bbo_l_call := rfl
theorem SG_PC_bbo_r_call_eq_images : SG_PC_bbo_r_call = Images.SG_PC_bbo_r_call := rfl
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
theorem SG_PC_ps_ctr_eq_images : SG_PC_ps_ctr = Images.SG_PC_ps_ctr := rfl
theorem SG_PC_ps_cp_l_eq_images : SG_PC_ps_cp_l = Images.SG_PC_ps_cp_l := rfl
theorem SG_PC_ps_raw_eq_images : SG_PC_ps_raw = Images.SG_PC_ps_raw := rfl
theorem SG_PC_ps_raw_r_eq_images : SG_PC_ps_raw_r = Images.SG_PC_ps_raw_r := rfl
theorem SG_PC_ps_raw_next_eq_images : SG_PC_ps_raw_next = Images.SG_PC_ps_raw_next := rfl
theorem SG_PC_ps_out_eq_images : SG_PC_ps_out = Images.SG_PC_ps_out := rfl
theorem SG_PC_memo_hmsg_eq_images : SG_PC_memo_hmsg = Images.SG_PC_memo_hmsg := rfl
theorem SG_PC_mh_bad_eq_images : SG_PC_mh_bad = Images.SG_PC_mh_bad := rfl
theorem SG_PC_mh_ret_eq_images : SG_PC_mh_ret = Images.SG_PC_mh_ret := rfl
theorem SG_PC_memo_reject_eq_images : SG_PC_memo_reject = Images.SG_PC_memo_reject := rfl
theorem SG_PC_mr_do_mark_eq_images : SG_PC_mr_do_mark = Images.SG_PC_mr_do_mark := rfl
theorem SG_PC_mr_no_mark_eq_images : SG_PC_mr_no_mark = Images.SG_PC_mr_no_mark := rfl
theorem SG_PC_mr_inc_eq_images : SG_PC_mr_inc = Images.SG_PC_mr_inc := rfl
theorem SG_PC_hbt_pad_leaf_eq_images : SG_PC_hbt_pad_leaf = Images.SG_PC_hbt_pad_leaf := rfl
theorem SG_PC_hpl_zero_eq_images : SG_PC_hpl_zero = Images.SG_PC_hpl_zero := rfl
<<<<<<< tail8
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
||||||| parent403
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

/-! ## `verifyImage`: 1637 words (6548 B) -/
=======
>>>>>>> parent883

<<<<<<< tail8
def VR_WORDS : Nat := 1710
||||||| parent403
def VR_WORDS : Nat := 1660
=======
def VR_WORDS : Nat := 1165
>>>>>>> parent883
set_option maxRecDepth 100000 in
theorem VR_WORDS_eq : verifyCode.length = VR_WORDS := by decide
def VR_PC_start : BitVec 64 := 0x1000#64
def VR_PC_ver_bgs_layer : BitVec 64 := 0x1094#64
def VR_PC_bo_l1 : BitVec 64 := 0x10e4#64
def VR_PC_bo_top : BitVec 64 := 0x10fc#64
def VR_PC_bo_leaf : BitVec 64 := 0x1100#64
def VR_PC_ver_bgs_climb_init : BitVec 64 := 0x11dc#64
def VR_PC_ver_bgs_climb : BitVec 64 := 0x11e4#64
def VR_PC_vbc_odd : BitVec 64 := 0x12b4#64
def VR_PC_vbc_node_ecall : BitVec 64 := 0x12cc#64
def VR_PC_ver_u_loop : BitVec 64 := 0x1354#64
def VR_PC_vu_do_h : BitVec 64 := 0x137c#64
def VR_PC_vu_odd : BitVec 64 := 0x13a4#64
def VR_PC_vu_ecall : BitVec 64 := 0x13bc#64
def VR_PC_ver_ht_init : BitVec 64 := 0x1420#64
def VR_PC_ver_ht_loop : BitVec 64 := 0x1424#64
def VR_PC_ver_ht_retry : BitVec 64 := 0x1550#64
def VR_PC_ver_fail : BitVec 64 := 0x1578#64
def VR_PC_init_tables : BitVec 64 := 0x1584#64
def VR_PC_bgs_build_dp : BitVec 64 := 0x18b4#64
def VR_PC_bdp_z : BitVec 64 := 0x18c0#64
def VR_PC_bdp_m : BitVec 64 := 0x18ec#64
def VR_PC_bdp_s : BitVec 64 := 0x18fc#64
def VR_PC_bdp_d : BitVec 64 := 0x1904#64
def VR_PC_bdp_d_end : BitVec 64 := 0x1930#64
def VR_PC_bgs_unrank : BitVec 64 := 0x1958#64
def VR_PC_bu_j : BitVec 64 := 0x197c#64
def VR_PC_bu_d : BitVec 64 := 0x1988#64
def VR_PC_bu_found : BitVec 64 := 0x19b8#64
def VR_PC_bgs_check_hmsg : BitVec 64 := 0x19d4#64
def VR_PC_bch_fail : BitVec 64 := 0x1a64#64
def VR_PC_bgs_extract_ranks : BitVec 64 := 0x1a6c#64
def VR_PC_ber_l0 : BitVec 64 := 0x1ab4#64
def VR_PC_ber_l1 : BitVec 64 := 0x1af4#64
def VR_PC_ber_m : BitVec 64 := 0x1b18#64
def VR_PC_decode_wots : BitVec 64 := 0x1b40#64
def VR_PC_dw_lim_ok : BitVec 64 := 0x1b84#64
def VR_PC_dw_red : BitVec 64 := 0x1b98#64
def VR_PC_dw_red_ns : BitVec 64 := 0x1ba4#64
def VR_PC_dw_red_done : BitVec 64 := 0x1bac#64
def VR_PC_dw_loop0 : BitVec 64 := 0x1be0#64
def VR_PC_dw_n0 : BitVec 64 := 0x1bfc#64
def VR_PC_dw_loop1 : BitVec 64 := 0x1c10#64
def VR_PC_dw_n1 : BitVec 64 := 0x1c2c#64
def VR_PC_dw_fail : BitVec 64 := 0x1c58#64
def VR_PC_run_chain : BitVec 64 := 0x1c60#64
def VR_PC_rc_loop : BitVec 64 := 0x1c94#64
def VR_PC_rc_red : BitVec 64 := 0x1cd8#64
def VR_PC_rc_done : BitVec 64 := 0x1cfc#64
def VR_PC_hout_red : BitVec 64 := 0x1d00#64
def VR_PC_write_sig_node : BitVec 64 := 0x1d3c#64
def VR_PC_read_sig_node : BitVec 64 := 0x1d58#64
def VR_PC_ht_ver_tree : BitVec 64 := 0x1d74#64
def VR_PC_hvt_chain : BitVec 64 := 0x1d90#64
def VR_PC_hvt_rsn_ok : BitVec 64 := 0x1dac#64
def VR_PC_hvt_cp : BitVec 64 := 0x1e40#64
def VR_PC_hvt_z : BitVec 64 := 0x1e6c#64
def VR_PC_hvt_z_done : BitVec 64 := 0x1e78#64
def VR_PC_hvt_auth : BitVec 64 := 0x1e9c#64
def VR_PC_hvt_do_h : BitVec 64 := 0x1ecc#64
def VR_PC_hvt_odd : BitVec 64 := 0x1ef4#64
def VR_PC_hvt_h_ecall : BitVec 64 := 0x1f0c#64
def VR_PC_hvt_done : BitVec 64 := 0x1f6c#64
def VR_PC_store_child : BitVec 64 := 0x1f80#64
def VR_PC_sc_odd : BitVec 64 := 0x1fa8#64
def VR_PC_get_bits : BitVec 64 := 0x1fc4#64
def VR_PC_divmod_limbs : BitVec 64 := 0x2000#64
def VR_PC_dml_loop : BitVec 64 := 0x2010#64
def VR_PC_unpack_sig : BitVec 64 := 0x203c#64
def VR_PC_us_cp_l : BitVec 64 := 0x2068#64
def VR_PC_us_ctr : BitVec 64 := 0x209c#64
def VR_PC_us_s1_c4 : BitVec 64 := 0x20d0#64
def VR_PC_us_s1_d4 : BitVec 64 := 0x20e4#64
def VR_PC_us_wh_c5 : BitVec 64 := 0x2118#64
def VR_PC_us_wh_d5 : BitVec 64 := 0x212c#64
def VR_PC_us_zchk : BitVec 64 := 0x216c#64
def VR_PC_us_raw : BitVec 64 := 0x2198#64
def VR_PC_us_raw_r : BitVec 64 := 0x21f4#64
def VR_PC_us_raw_write : BitVec 64 := 0x220c#64
def VR_PC_us_fail : BitVec 64 := 0x2224#64
def VR_PC_us_ret : BitVec 64 := 0x2228#64

def VR_IDX_start : Nat := 0
def VR_LEN_start : Nat := 353
def VR_CODE_start : List (BitVec 32) := (verifyCode.drop 0).take 353
set_option maxRecDepth 100000 in
theorem codeAt_VR_start : CodeAt verifyImage VR_PC_start VR_CODE_start :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_start.toNat - 0x1000) / 4)).take VR_CODE_start.length = VR_CODE_start
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_init_tables : Nat := 353
def VR_LEN_init_tables : Nat := 204
def VR_CODE_init_tables : List (BitVec 32) := (verifyCode.drop 353).take 204
set_option maxRecDepth 100000 in
theorem codeAt_VR_init_tables : CodeAt verifyImage VR_PC_init_tables VR_CODE_init_tables :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_init_tables.toNat - 0x1000) / 4)).take VR_CODE_init_tables.length = VR_CODE_init_tables
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_build_dp : Nat := 557
def VR_LEN_bgs_build_dp : Nat := 41
def VR_CODE_bgs_build_dp : List (BitVec 32) := (verifyCode.drop 557).take 41
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_build_dp : CodeAt verifyImage VR_PC_bgs_build_dp VR_CODE_bgs_build_dp :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_build_dp.toNat - 0x1000) / 4)).take VR_CODE_bgs_build_dp.length = VR_CODE_bgs_build_dp
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_unrank : Nat := 598
def VR_LEN_bgs_unrank : Nat := 31
def VR_CODE_bgs_unrank : List (BitVec 32) := (verifyCode.drop 598).take 31
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_unrank : CodeAt verifyImage VR_PC_bgs_unrank VR_CODE_bgs_unrank :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_unrank.toNat - 0x1000) / 4)).take VR_CODE_bgs_unrank.length = VR_CODE_bgs_unrank
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_check_hmsg : Nat := 629
def VR_LEN_bgs_check_hmsg : Nat := 38
def VR_CODE_bgs_check_hmsg : List (BitVec 32) := (verifyCode.drop 629).take 38
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_check_hmsg : CodeAt verifyImage VR_PC_bgs_check_hmsg VR_CODE_bgs_check_hmsg :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_check_hmsg.toNat - 0x1000) / 4)).take VR_CODE_bgs_check_hmsg.length = VR_CODE_bgs_check_hmsg
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_bgs_extract_ranks : Nat := 667
def VR_LEN_bgs_extract_ranks : Nat := 53
def VR_CODE_bgs_extract_ranks : List (BitVec 32) := (verifyCode.drop 667).take 53
set_option maxRecDepth 100000 in
theorem codeAt_VR_bgs_extract_ranks : CodeAt verifyImage VR_PC_bgs_extract_ranks VR_CODE_bgs_extract_ranks :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_bgs_extract_ranks.toNat - 0x1000) / 4)).take VR_CODE_bgs_extract_ranks.length = VR_CODE_bgs_extract_ranks
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_decode_wots : Nat := 720
def VR_LEN_decode_wots : Nat := 72
def VR_CODE_decode_wots : List (BitVec 32) := (verifyCode.drop 720).take 72
set_option maxRecDepth 100000 in
theorem codeAt_VR_decode_wots : CodeAt verifyImage VR_PC_decode_wots VR_CODE_decode_wots :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_decode_wots.toNat - 0x1000) / 4)).take VR_CODE_decode_wots.length = VR_CODE_decode_wots
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_run_chain : Nat := 792
def VR_LEN_run_chain : Nat := 40
def VR_CODE_run_chain : List (BitVec 32) := (verifyCode.drop 792).take 40
set_option maxRecDepth 100000 in
theorem codeAt_VR_run_chain : CodeAt verifyImage VR_PC_run_chain VR_CODE_run_chain :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_run_chain.toNat - 0x1000) / 4)).take VR_CODE_run_chain.length = VR_CODE_run_chain
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_hout_red : Nat := 832
def VR_LEN_hout_red : Nat := 15
def VR_CODE_hout_red : List (BitVec 32) := (verifyCode.drop 832).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_hout_red : CodeAt verifyImage VR_PC_hout_red VR_CODE_hout_red :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_hout_red.toNat - 0x1000) / 4)).take VR_CODE_hout_red.length = VR_CODE_hout_red
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_write_sig_node : Nat := 847
def VR_LEN_write_sig_node : Nat := 7
def VR_CODE_write_sig_node : List (BitVec 32) := (verifyCode.drop 847).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_write_sig_node : CodeAt verifyImage VR_PC_write_sig_node VR_CODE_write_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_write_sig_node.toNat - 0x1000) / 4)).take VR_CODE_write_sig_node.length = VR_CODE_write_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_read_sig_node : Nat := 854
def VR_LEN_read_sig_node : Nat := 7
def VR_CODE_read_sig_node : List (BitVec 32) := (verifyCode.drop 854).take 7
set_option maxRecDepth 100000 in
theorem codeAt_VR_read_sig_node : CodeAt verifyImage VR_PC_read_sig_node VR_CODE_read_sig_node :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_read_sig_node.toNat - 0x1000) / 4)).take VR_CODE_read_sig_node.length = VR_CODE_read_sig_node
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_ht_ver_tree : Nat := 861
def VR_LEN_ht_ver_tree : Nat := 131
def VR_CODE_ht_ver_tree : List (BitVec 32) := (verifyCode.drop 861).take 131
set_option maxRecDepth 100000 in
theorem codeAt_VR_ht_ver_tree : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_ht_ver_tree.toNat - 0x1000) / 4)).take VR_CODE_ht_ver_tree.length = VR_CODE_ht_ver_tree
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_store_child : Nat := 992
def VR_LEN_store_child : Nat := 17
def VR_CODE_store_child : List (BitVec 32) := (verifyCode.drop 992).take 17
set_option maxRecDepth 100000 in
theorem codeAt_VR_store_child : CodeAt verifyImage VR_PC_store_child VR_CODE_store_child :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_store_child.toNat - 0x1000) / 4)).take VR_CODE_store_child.length = VR_CODE_store_child
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_get_bits : Nat := 1009
def VR_LEN_get_bits : Nat := 15
def VR_CODE_get_bits : List (BitVec 32) := (verifyCode.drop 1009).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_get_bits : CodeAt verifyImage VR_PC_get_bits VR_CODE_get_bits :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_get_bits.toNat - 0x1000) / 4)).take VR_CODE_get_bits.length = VR_CODE_get_bits
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_divmod_limbs : Nat := 1024
def VR_LEN_divmod_limbs : Nat := 15
def VR_CODE_divmod_limbs : List (BitVec 32) := (verifyCode.drop 1024).take 15
set_option maxRecDepth 100000 in
theorem codeAt_VR_divmod_limbs : CodeAt verifyImage VR_PC_divmod_limbs VR_CODE_divmod_limbs :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_divmod_limbs.toNat - 0x1000) / 4)).take VR_CODE_divmod_limbs.length = VR_CODE_divmod_limbs
      from rfl) ▸ List.take_prefix _ _⟩

def VR_IDX_unpack_sig : Nat := 1039
def VR_LEN_unpack_sig : Nat := 126
def VR_CODE_unpack_sig : List (BitVec 32) := (verifyCode.drop 1039).take 126
set_option maxRecDepth 100000 in
theorem codeAt_VR_unpack_sig : CodeAt verifyImage VR_PC_unpack_sig VR_CODE_unpack_sig :=
  ⟨by decide, by decide, by decide,
    (show (verifyImage.code.drop ((VR_PC_unpack_sig.toNat - 0x1000) / 4)).take VR_CODE_unpack_sig.length = VR_CODE_unpack_sig
      from rfl) ▸ List.take_prefix _ _⟩

def VR_BB_start_0 : Nat × Nat := (0, 1)  -- call @ +0
def VR_BB_start_1 : Nat × Nat := (1, 1)  -- call @ +1
def VR_BB_start_2 : Nat × Nat := (2, 1)  -- call @ +2
def VR_BB_start_3 : Nat × Nat := (3, 1)  -- branch-terminated @ +3
def VR_BB_start_4 : Nat × Nat := (4, 1)  -- straight @ +4
def VR_BB_start_5 : Nat × Nat := (5, 1)  -- call @ +5
def VR_BB_start_6 : Nat × Nat := (6, 20)  -- straight @ +6
def VR_BB_start_7 : Nat × Nat := (26, 1)  -- ecall @ +26
def VR_BB_start_8 : Nat × Nat := (27, 1)  -- call @ +27
def VR_BB_start_9 : Nat × Nat := (28, 1)  -- branch-terminated @ +28
def VR_BB_start_10 : Nat × Nat := (29, 1)  -- call @ +29
def VR_BB_start_11 : Nat × Nat := (30, 7)  -- straight @ +30
def VR_BB_start_12 : Nat × Nat := (37, 5)  -- straight @ +37
def VR_BB_start_13 : Nat × Nat := (42, 1)  -- call @ +42
def VR_BB_start_14 : Nat × Nat := (43, 1)  -- branch-terminated @ +43
def VR_BB_start_15 : Nat × Nat := (44, 2)  -- branch-terminated @ +44
def VR_BB_start_16 : Nat × Nat := (46, 10)  -- straight @ +46
def VR_BB_start_17 : Nat × Nat := (56, 1)  -- j @ +56
def VR_BB_start_18 : Nat × Nat := (57, 5)  -- straight @ +57
def VR_BB_start_19 : Nat × Nat := (62, 1)  -- j @ +62
def VR_BB_start_20 : Nat × Nat := (63, 1)  -- straight @ +63
def VR_BB_start_21 : Nat × Nat := (64, 8)  -- straight @ +64
def VR_BB_start_22 : Nat × Nat := (72, 1)  -- call @ +72
def VR_BB_start_23 : Nat × Nat := (73, 17)  -- straight @ +73
def VR_BB_start_24 : Nat × Nat := (90, 1)  -- call @ +90
def VR_BB_start_25 : Nat × Nat := (91, 2)  -- branch-terminated @ +91
def VR_BB_start_26 : Nat × Nat := (93, 23)  -- straight @ +93
def VR_BB_start_27 : Nat × Nat := (116, 1)  -- ecall @ +116
def VR_BB_start_28 : Nat × Nat := (117, 1)  -- straight @ +117
def VR_BB_start_29 : Nat × Nat := (118, 1)  -- call @ +118
def VR_BB_start_30 : Nat × Nat := (119, 2)  -- straight @ +119
def VR_BB_start_31 : Nat × Nat := (121, 16)  -- straight @ +121
def VR_BB_start_32 : Nat × Nat := (137, 1)  -- call @ +137
def VR_BB_start_33 : Nat × Nat := (138, 4)  -- straight @ +138
def VR_BB_start_34 : Nat × Nat := (142, 1)  -- call @ +142
def VR_BB_start_35 : Nat × Nat := (143, 19)  -- straight @ +143
def VR_BB_start_36 : Nat × Nat := (162, 1)  -- call @ +162
def VR_BB_start_37 : Nat × Nat := (163, 3)  -- branch-terminated @ +163
def VR_BB_start_38 : Nat × Nat := (166, 6)  -- straight @ +166
def VR_BB_start_39 : Nat × Nat := (172, 1)  -- j @ +172
def VR_BB_start_40 : Nat × Nat := (173, 6)  -- straight @ +173
def VR_BB_start_41 : Nat × Nat := (179, 19)  -- straight @ +179
def VR_BB_start_42 : Nat × Nat := (198, 1)  -- ecall @ +198
def VR_BB_start_43 : Nat × Nat := (199, 2)  -- straight @ +199
def VR_BB_start_44 : Nat × Nat := (201, 1)  -- call @ +201
def VR_BB_start_45 : Nat × Nat := (202, 3)  -- branch-terminated @ +202
def VR_BB_start_46 : Nat × Nat := (205, 6)  -- branch-terminated @ +205
def VR_BB_start_47 : Nat × Nat := (211, 2)  -- straight @ +211
def VR_BB_start_48 : Nat × Nat := (213, 1)  -- straight @ +213
def VR_BB_start_49 : Nat × Nat := (214, 1)  -- call @ +214
def VR_BB_start_50 : Nat × Nat := (215, 2)  -- branch-terminated @ +215
def VR_BB_start_51 : Nat × Nat := (217, 4)  -- straight @ +217
def VR_BB_start_52 : Nat × Nat := (221, 1)  -- call @ +221
def VR_BB_start_53 : Nat × Nat := (222, 1)  -- j @ +222
def VR_BB_start_54 : Nat × Nat := (223, 3)  -- branch-terminated @ +223
def VR_BB_start_55 : Nat × Nat := (226, 6)  -- straight @ +226
def VR_BB_start_56 : Nat × Nat := (232, 1)  -- j @ +232
def VR_BB_start_57 : Nat × Nat := (233, 6)  -- straight @ +233
def VR_BB_start_58 : Nat × Nat := (239, 17)  -- straight @ +239
def VR_BB_start_59 : Nat × Nat := (256, 1)  -- ecall @ +256
def VR_BB_start_60 : Nat × Nat := (257, 1)  -- straight @ +257
def VR_BB_start_61 : Nat × Nat := (258, 1)  -- call @ +258
def VR_BB_start_62 : Nat × Nat := (259, 4)  -- straight @ +259
def VR_BB_start_63 : Nat × Nat := (263, 1)  -- j @ +263
def VR_BB_start_64 : Nat × Nat := (264, 1)  -- straight @ +264
def VR_BB_start_65 : Nat × Nat := (265, 49)  -- straight @ +265
def VR_BB_start_66 : Nat × Nat := (314, 1)  -- ecall @ +314
def VR_BB_start_67 : Nat × Nat := (315, 1)  -- straight @ +315
def VR_BB_start_68 : Nat × Nat := (316, 1)  -- call @ +316
def VR_BB_start_69 : Nat × Nat := (317, 1)  -- branch-terminated @ +317
def VR_BB_start_70 : Nat × Nat := (318, 6)  -- straight @ +318
def VR_BB_start_71 : Nat × Nat := (324, 1)  -- call @ +324
def VR_BB_start_72 : Nat × Nat := (325, 4)  -- branch-terminated @ +325
def VR_BB_start_73 : Nat × Nat := (329, 5)  -- branch-terminated @ +329
def VR_BB_start_74 : Nat × Nat := (334, 3)  -- branch-terminated @ +334
def VR_BB_start_75 : Nat × Nat := (337, 2)  -- straight @ +337
def VR_BB_start_76 : Nat × Nat := (339, 1)  -- ecall @ +339
def VR_BB_start_77 : Nat × Nat := (340, 10)  -- branch-terminated @ +340
def VR_BB_start_78 : Nat × Nat := (350, 2)  -- straight @ +350
def VR_BB_start_79 : Nat × Nat := (352, 1)  -- ecall @ +352
def VR_BB_init_tables_0 : Nat × Nat := (353, 203)  -- straight @ +0
def VR_BB_init_tables_1 : Nat × Nat := (556, 1)  -- ret @ +203
def VR_BB_bgs_build_dp_0 : Nat × Nat := (557, 3)  -- straight @ +0
def VR_BB_bgs_build_dp_1 : Nat × Nat := (560, 4)  -- branch-terminated @ +3
def VR_BB_bgs_build_dp_2 : Nat × Nat := (564, 7)  -- straight @ +7
def VR_BB_bgs_build_dp_3 : Nat × Nat := (571, 4)  -- straight @ +14
def VR_BB_bgs_build_dp_4 : Nat × Nat := (575, 2)  -- straight @ +18
def VR_BB_bgs_build_dp_5 : Nat × Nat := (577, 10)  -- branch-terminated @ +20
def VR_BB_bgs_build_dp_6 : Nat × Nat := (587, 1)  -- branch-terminated @ +30
def VR_BB_bgs_build_dp_7 : Nat × Nat := (588, 7)  -- branch-terminated @ +31
def VR_BB_bgs_build_dp_8 : Nat × Nat := (595, 2)  -- branch-terminated @ +38
def VR_BB_bgs_build_dp_9 : Nat × Nat := (597, 1)  -- ret @ +40
def VR_BB_bgs_unrank_0 : Nat × Nat := (598, 9)  -- straight @ +0
def VR_BB_bgs_unrank_1 : Nat × Nat := (607, 3)  -- straight @ +9
def VR_BB_bgs_unrank_2 : Nat × Nat := (610, 9)  -- branch-terminated @ +12
def VR_BB_bgs_unrank_3 : Nat × Nat := (619, 2)  -- straight @ +21
def VR_BB_bgs_unrank_4 : Nat × Nat := (621, 1)  -- j @ +23
def VR_BB_bgs_unrank_5 : Nat × Nat := (622, 5)  -- branch-terminated @ +24
def VR_BB_bgs_unrank_6 : Nat × Nat := (627, 1)  -- straight @ +29
def VR_BB_bgs_unrank_7 : Nat × Nat := (628, 1)  -- ret @ +30
def VR_BB_bgs_check_hmsg_0 : Nat × Nat := (629, 12)  -- branch-terminated @ +0
def VR_BB_bgs_check_hmsg_1 : Nat × Nat := (641, 4)  -- branch-terminated @ +12
def VR_BB_bgs_check_hmsg_2 : Nat × Nat := (645, 10)  -- branch-terminated @ +16
def VR_BB_bgs_check_hmsg_3 : Nat × Nat := (655, 8)  -- branch-terminated @ +26
def VR_BB_bgs_check_hmsg_4 : Nat × Nat := (663, 1)  -- straight @ +34
def VR_BB_bgs_check_hmsg_5 : Nat × Nat := (664, 1)  -- ret @ +35
def VR_BB_bgs_check_hmsg_6 : Nat × Nat := (665, 1)  -- straight @ +36
def VR_BB_bgs_check_hmsg_7 : Nat × Nat := (666, 1)  -- ret @ +37
def VR_BB_bgs_extract_ranks_0 : Nat × Nat := (667, 18)  -- straight @ +0
def VR_BB_bgs_extract_ranks_1 : Nat × Nat := (685, 7)  -- branch-terminated @ +18
def VR_BB_bgs_extract_ranks_2 : Nat × Nat := (692, 9)  -- straight @ +25
def VR_BB_bgs_extract_ranks_3 : Nat × Nat := (701, 7)  -- branch-terminated @ +34
def VR_BB_bgs_extract_ranks_4 : Nat × Nat := (708, 2)  -- straight @ +41
def VR_BB_bgs_extract_ranks_5 : Nat × Nat := (710, 9)  -- branch-terminated @ +43
def VR_BB_bgs_extract_ranks_6 : Nat × Nat := (719, 1)  -- ret @ +52
def VR_BB_decode_wots_0 : Nat × Nat := (720, 9)  -- branch-terminated @ +0
def VR_BB_decode_wots_1 : Nat × Nat := (729, 5)  -- branch-terminated @ +9
def VR_BB_decode_wots_2 : Nat × Nat := (734, 1)  -- branch-terminated @ +14
def VR_BB_decode_wots_3 : Nat × Nat := (735, 2)  -- branch-terminated @ +15
def VR_BB_decode_wots_4 : Nat × Nat := (737, 5)  -- branch-terminated @ +17
def VR_BB_decode_wots_5 : Nat × Nat := (742, 2)  -- branch-terminated @ +22
def VR_BB_decode_wots_6 : Nat × Nat := (744, 1)  -- straight @ +24
def VR_BB_decode_wots_7 : Nat × Nat := (745, 2)  -- branch-terminated @ +25
def VR_BB_decode_wots_8 : Nat × Nat := (747, 13)  -- straight @ +27
def VR_BB_decode_wots_9 : Nat × Nat := (760, 5)  -- branch-terminated @ +40
def VR_BB_decode_wots_10 : Nat × Nat := (765, 2)  -- straight @ +45
def VR_BB_decode_wots_11 : Nat × Nat := (767, 3)  -- branch-terminated @ +47
def VR_BB_decode_wots_12 : Nat × Nat := (770, 2)  -- straight @ +50
def VR_BB_decode_wots_13 : Nat × Nat := (772, 5)  -- branch-terminated @ +52
def VR_BB_decode_wots_14 : Nat × Nat := (777, 2)  -- straight @ +57
def VR_BB_decode_wots_15 : Nat × Nat := (779, 3)  -- branch-terminated @ +59
def VR_BB_decode_wots_16 : Nat × Nat := (782, 1)  -- branch-terminated @ +62
def VR_BB_decode_wots_17 : Nat × Nat := (783, 2)  -- branch-terminated @ +63
def VR_BB_decode_wots_18 : Nat × Nat := (785, 4)  -- straight @ +65
def VR_BB_decode_wots_19 : Nat × Nat := (789, 1)  -- ret @ +69
def VR_BB_decode_wots_20 : Nat × Nat := (790, 1)  -- straight @ +70
def VR_BB_decode_wots_21 : Nat × Nat := (791, 1)  -- ret @ +71
def VR_BB_run_chain_0 : Nat × Nat := (792, 1)  -- branch-terminated @ +0
def VR_BB_run_chain_1 : Nat × Nat := (793, 12)  -- straight @ +1
def VR_BB_run_chain_2 : Nat × Nat := (805, 10)  -- straight @ +13
def VR_BB_run_chain_3 : Nat × Nat := (815, 1)  -- ecall @ +23
def VR_BB_run_chain_4 : Nat × Nat := (816, 5)  -- branch-terminated @ +24
def VR_BB_run_chain_5 : Nat × Nat := (821, 1)  -- straight @ +29
def VR_BB_run_chain_6 : Nat × Nat := (822, 9)  -- branch-terminated @ +30
def VR_BB_run_chain_7 : Nat × Nat := (831, 1)  -- ret @ +39
def VR_BB_hout_red_0 : Nat × Nat := (832, 14)  -- straight @ +0
def VR_BB_hout_red_1 : Nat × Nat := (846, 1)  -- ret @ +14
def VR_BB_write_sig_node_0 : Nat × Nat := (847, 6)  -- straight @ +0
def VR_BB_write_sig_node_1 : Nat × Nat := (853, 1)  -- ret @ +6
def VR_BB_read_sig_node_0 : Nat × Nat := (854, 6)  -- straight @ +0
def VR_BB_read_sig_node_1 : Nat × Nat := (860, 1)  -- ret @ +6
def VR_BB_ht_ver_tree_0 : Nat × Nat := (861, 7)  -- straight @ +0
def VR_BB_ht_ver_tree_1 : Nat × Nat := (868, 4)  -- branch-terminated @ +7
def VR_BB_ht_ver_tree_2 : Nat × Nat := (872, 3)  -- straight @ +11
def VR_BB_ht_ver_tree_3 : Nat × Nat := (875, 1)  -- call @ +14
def VR_BB_ht_ver_tree_4 : Nat × Nat := (876, 11)  -- straight @ +15
def VR_BB_ht_ver_tree_5 : Nat × Nat := (887, 1)  -- call @ +26
def VR_BB_ht_ver_tree_6 : Nat × Nat := (888, 10)  -- branch-terminated @ +27
def VR_BB_ht_ver_tree_7 : Nat × Nat := (898, 14)  -- straight @ +37
def VR_BB_ht_ver_tree_8 : Nat × Nat := (912, 6)  -- branch-terminated @ +51
def VR_BB_ht_ver_tree_9 : Nat × Nat := (918, 5)  -- branch-terminated @ +57
def VR_BB_ht_ver_tree_10 : Nat × Nat := (923, 3)  -- branch-terminated @ +62
def VR_BB_ht_ver_tree_11 : Nat × Nat := (926, 4)  -- straight @ +65
def VR_BB_ht_ver_tree_12 : Nat × Nat := (930, 1)  -- ecall @ +69
def VR_BB_ht_ver_tree_13 : Nat × Nat := (931, 1)  -- straight @ +70
def VR_BB_ht_ver_tree_14 : Nat × Nat := (932, 1)  -- call @ +71
def VR_BB_ht_ver_tree_15 : Nat × Nat := (933, 2)  -- straight @ +72
def VR_BB_ht_ver_tree_16 : Nat × Nat := (935, 4)  -- straight @ +74
def VR_BB_ht_ver_tree_17 : Nat × Nat := (939, 1)  -- call @ +78
def VR_BB_ht_ver_tree_18 : Nat × Nat := (940, 2)  -- branch-terminated @ +79
def VR_BB_ht_ver_tree_19 : Nat × Nat := (942, 2)  -- branch-terminated @ +81
def VR_BB_ht_ver_tree_20 : Nat × Nat := (944, 1)  -- straight @ +83
def VR_BB_ht_ver_tree_21 : Nat × Nat := (945, 1)  -- call @ +84
def VR_BB_ht_ver_tree_22 : Nat × Nat := (946, 1)  -- j @ +85
def VR_BB_ht_ver_tree_23 : Nat × Nat := (947, 3)  -- branch-terminated @ +86
def VR_BB_ht_ver_tree_24 : Nat × Nat := (950, 6)  -- straight @ +89
def VR_BB_ht_ver_tree_25 : Nat × Nat := (956, 1)  -- j @ +95
def VR_BB_ht_ver_tree_26 : Nat × Nat := (957, 6)  -- straight @ +96
def VR_BB_ht_ver_tree_27 : Nat × Nat := (963, 19)  -- straight @ +102
def VR_BB_ht_ver_tree_28 : Nat × Nat := (982, 1)  -- ecall @ +121
def VR_BB_ht_ver_tree_29 : Nat × Nat := (983, 1)  -- straight @ +122
def VR_BB_ht_ver_tree_30 : Nat × Nat := (984, 1)  -- call @ +123
def VR_BB_ht_ver_tree_31 : Nat × Nat := (985, 2)  -- branch-terminated @ +124
def VR_BB_ht_ver_tree_32 : Nat × Nat := (987, 4)  -- straight @ +126
def VR_BB_ht_ver_tree_33 : Nat × Nat := (991, 1)  -- ret @ +130
def VR_BB_store_child_0 : Nat × Nat := (992, 3)  -- branch-terminated @ +0
def VR_BB_store_child_1 : Nat × Nat := (995, 6)  -- straight @ +3
def VR_BB_store_child_2 : Nat × Nat := (1001, 1)  -- ret @ +9
def VR_BB_store_child_3 : Nat × Nat := (1002, 6)  -- straight @ +10
def VR_BB_store_child_4 : Nat × Nat := (1008, 1)  -- ret @ +16
def VR_BB_get_bits_0 : Nat × Nat := (1009, 14)  -- straight @ +0
def VR_BB_get_bits_1 : Nat × Nat := (1023, 1)  -- ret @ +14
def VR_BB_divmod_limbs_0 : Nat × Nat := (1024, 4)  -- straight @ +0
def VR_BB_divmod_limbs_1 : Nat × Nat := (1028, 9)  -- branch-terminated @ +4
def VR_BB_divmod_limbs_2 : Nat × Nat := (1037, 1)  -- straight @ +13
def VR_BB_divmod_limbs_3 : Nat × Nat := (1038, 1)  -- ret @ +14
def VR_BB_unpack_sig_0 : Nat × Nat := (1039, 5)  -- straight @ +0
def VR_BB_unpack_sig_1 : Nat × Nat := (1044, 1)  -- call @ +5
def VR_BB_unpack_sig_2 : Nat × Nat := (1045, 1)  -- branch-terminated @ +6
def VR_BB_unpack_sig_3 : Nat × Nat := (1046, 4)  -- straight @ +7
def VR_BB_unpack_sig_4 : Nat × Nat := (1050, 6)  -- branch-terminated @ +11
def VR_BB_unpack_sig_5 : Nat × Nat := (1056, 2)  -- straight @ +17
def VR_BB_unpack_sig_6 : Nat × Nat := (1058, 1)  -- call @ +19
def VR_BB_unpack_sig_7 : Nat × Nat := (1059, 4)  -- straight @ +20
def VR_BB_unpack_sig_8 : Nat × Nat := (1063, 1)  -- straight @ +24
def VR_BB_unpack_sig_9 : Nat × Nat := (1064, 1)  -- call @ +25
def VR_BB_unpack_sig_10 : Nat × Nat := (1065, 8)  -- branch-terminated @ +26
def VR_BB_unpack_sig_11 : Nat × Nat := (1073, 3)  -- straight @ +34
def VR_BB_unpack_sig_12 : Nat × Nat := (1076, 2)  -- straight @ +37
def VR_BB_unpack_sig_13 : Nat × Nat := (1078, 1)  -- call @ +39
def VR_BB_unpack_sig_14 : Nat × Nat := (1079, 2)  -- straight @ +40
def VR_BB_unpack_sig_15 : Nat × Nat := (1081, 6)  -- branch-terminated @ +42
def VR_BB_unpack_sig_16 : Nat × Nat := (1087, 2)  -- branch-terminated @ +48
def VR_BB_unpack_sig_17 : Nat × Nat := (1089, 1)  -- straight @ +50
def VR_BB_unpack_sig_18 : Nat × Nat := (1090, 1)  -- call @ +51
def VR_BB_unpack_sig_19 : Nat × Nat := (1091, 3)  -- straight @ +52
def VR_BB_unpack_sig_20 : Nat × Nat := (1094, 2)  -- straight @ +55
def VR_BB_unpack_sig_21 : Nat × Nat := (1096, 1)  -- call @ +57
def VR_BB_unpack_sig_22 : Nat × Nat := (1097, 2)  -- straight @ +58
def VR_BB_unpack_sig_23 : Nat × Nat := (1099, 6)  -- branch-terminated @ +60
def VR_BB_unpack_sig_24 : Nat × Nat := (1105, 2)  -- branch-terminated @ +66
def VR_BB_unpack_sig_25 : Nat × Nat := (1107, 1)  -- straight @ +68
def VR_BB_unpack_sig_26 : Nat × Nat := (1108, 1)  -- call @ +69
def VR_BB_unpack_sig_27 : Nat × Nat := (1109, 6)  -- straight @ +70
def VR_BB_unpack_sig_28 : Nat × Nat := (1115, 5)  -- branch-terminated @ +76
def VR_BB_unpack_sig_29 : Nat × Nat := (1120, 1)  -- branch-terminated @ +81
def VR_BB_unpack_sig_30 : Nat × Nat := (1121, 5)  -- straight @ +82
def VR_BB_unpack_sig_31 : Nat × Nat := (1126, 2)  -- straight @ +87
def VR_BB_unpack_sig_32 : Nat × Nat := (1128, 1)  -- call @ +89
def VR_BB_unpack_sig_33 : Nat × Nat := (1129, 3)  -- branch-terminated @ +90
def VR_BB_unpack_sig_34 : Nat × Nat := (1132, 6)  -- straight @ +93
def VR_BB_unpack_sig_35 : Nat × Nat := (1138, 1)  -- call @ +99
def VR_BB_unpack_sig_36 : Nat × Nat := (1139, 9)  -- straight @ +100
def VR_BB_unpack_sig_37 : Nat × Nat := (1148, 1)  -- j @ +109
def VR_BB_unpack_sig_38 : Nat × Nat := (1149, 2)  -- straight @ +110
def VR_BB_unpack_sig_39 : Nat × Nat := (1151, 1)  -- call @ +112
def VR_BB_unpack_sig_40 : Nat × Nat := (1152, 3)  -- straight @ +113
def VR_BB_unpack_sig_41 : Nat × Nat := (1155, 1)  -- straight @ +116
def VR_BB_unpack_sig_42 : Nat × Nat := (1156, 1)  -- call @ +117
def VR_BB_unpack_sig_43 : Nat × Nat := (1157, 2)  -- branch-terminated @ +118
def VR_BB_unpack_sig_44 : Nat × Nat := (1159, 1)  -- straight @ +120
def VR_BB_unpack_sig_45 : Nat × Nat := (1160, 1)  -- j @ +121
def VR_BB_unpack_sig_46 : Nat × Nat := (1161, 1)  -- straight @ +122
def VR_BB_unpack_sig_47 : Nat × Nat := (1162, 2)  -- straight @ +123
def VR_BB_unpack_sig_48 : Nat × Nat := (1164, 1)  -- ret @ +125

def VR_CALL_start_init_tables : Nat := 0
def VR_CALLPC_start_init_tables : BitVec 64 := 0x1000#64
def VR_CALL_start_bgs_build_dp : Nat := 1
def VR_CALLPC_start_bgs_build_dp : BitVec 64 := 0x1004#64
def VR_CALL_start_unpack_sig : Nat := 2
def VR_CALLPC_start_unpack_sig : BitVec 64 := 0x1008#64
def VR_CALL_start_read_sig_node_1 : Nat := 5
def VR_CALLPC_start_read_sig_node_1 : BitVec 64 := 0x1014#64
def VR_CALL_start_bgs_check_hmsg : Nat := 27
def VR_CALLPC_start_bgs_check_hmsg : BitVec 64 := 0x106c#64
def VR_CALL_start_bgs_extract_ranks : Nat := 29
def VR_CALLPC_start_bgs_extract_ranks : BitVec 64 := 0x1074#64
def VR_CALL_start_bgs_unrank : Nat := 42
def VR_CALLPC_start_bgs_unrank : BitVec 64 := 0x10a8#64
def VR_CALL_start_read_sig_node_2 : Nat := 72
def VR_CALLPC_start_read_sig_node_2 : BitVec 64 := 0x1120#64
def VR_CALL_start_run_chain_1 : Nat := 90
def VR_CALLPC_start_run_chain_1 : BitVec 64 := 0x1168#64
def VR_CALL_start_hout_red_1 : Nat := 118
def VR_CALLPC_start_hout_red_1 : BitVec 64 := 0x11d8#64
def VR_CALL_start_run_chain_2 : Nat := 137
def VR_CALLPC_start_run_chain_2 : BitVec 64 := 0x1224#64
def VR_CALL_start_read_sig_node_3 : Nat := 142
def VR_CALLPC_start_read_sig_node_3 : BitVec 64 := 0x1238#64
def VR_CALL_start_run_chain_3 : Nat := 162
def VR_CALLPC_start_run_chain_3 : BitVec 64 := 0x1288#64
def VR_CALL_start_hout_red_2 : Nat := 201
def VR_CALLPC_start_hout_red_2 : BitVec 64 := 0x1324#64
def VR_CALL_start_read_sig_node_4 : Nat := 214
def VR_CALLPC_start_read_sig_node_4 : BitVec 64 := 0x1358#64
def VR_CALL_start_store_child : Nat := 221
def VR_CALLPC_start_store_child : BitVec 64 := 0x1374#64
def VR_CALL_start_hout_red_3 : Nat := 258
def VR_CALLPC_start_hout_red_3 : BitVec 64 := 0x1408#64
def VR_CALL_start_decode_wots : Nat := 316
def VR_CALLPC_start_decode_wots : BitVec 64 := 0x14f0#64
def VR_CALL_start_ht_ver_tree : Nat := 324
def VR_CALLPC_start_ht_ver_tree : BitVec 64 := 0x1510#64
def VR_CALL_ht_ver_tree_read_sig_node_1 : Nat := 875
def VR_CALLPC_ht_ver_tree_read_sig_node_1 : BitVec 64 := 0x1dac#64
def VR_CALL_ht_ver_tree_run_chain : Nat := 887
def VR_CALLPC_ht_ver_tree_run_chain : BitVec 64 := 0x1ddc#64
def VR_CALL_ht_ver_tree_hout_red_1 : Nat := 932
def VR_CALLPC_ht_ver_tree_hout_red_1 : BitVec 64 := 0x1e90#64
def VR_CALL_ht_ver_tree_read_sig_node_2 : Nat := 939
def VR_CALLPC_ht_ver_tree_read_sig_node_2 : BitVec 64 := 0x1eac#64
def VR_CALL_ht_ver_tree_store_child : Nat := 945
def VR_CALLPC_ht_ver_tree_store_child : BitVec 64 := 0x1ec4#64
def VR_CALL_ht_ver_tree_hout_red_2 : Nat := 984
def VR_CALLPC_ht_ver_tree_hout_red_2 : BitVec 64 := 0x1f60#64
def VR_CALL_unpack_sig_get_bits_1 : Nat := 1044
def VR_CALLPC_unpack_sig_get_bits_1 : BitVec 64 := 0x2050#64
def VR_CALL_unpack_sig_get_bits_2 : Nat := 1058
def VR_CALLPC_unpack_sig_get_bits_2 : BitVec 64 := 0x2088#64
def VR_CALL_unpack_sig_divmod_limbs_1 : Nat := 1064
def VR_CALLPC_unpack_sig_divmod_limbs_1 : BitVec 64 := 0x20a0#64
def VR_CALL_unpack_sig_divmod_limbs_2 : Nat := 1078
def VR_CALLPC_unpack_sig_divmod_limbs_2 : BitVec 64 := 0x20d8#64
def VR_CALL_unpack_sig_divmod_limbs_3 : Nat := 1090
def VR_CALLPC_unpack_sig_divmod_limbs_3 : BitVec 64 := 0x2108#64
def VR_CALL_unpack_sig_divmod_limbs_4 : Nat := 1096
def VR_CALLPC_unpack_sig_divmod_limbs_4 : BitVec 64 := 0x2120#64
def VR_CALL_unpack_sig_divmod_limbs_5 : Nat := 1108
def VR_CALLPC_unpack_sig_divmod_limbs_5 : BitVec 64 := 0x2150#64
def VR_CALL_unpack_sig_get_bits_3 : Nat := 1128
def VR_CALLPC_unpack_sig_get_bits_3 : BitVec 64 := 0x21a0#64
def VR_CALL_unpack_sig_get_bits_4 : Nat := 1138
def VR_CALLPC_unpack_sig_get_bits_4 : BitVec 64 := 0x21c8#64
def VR_CALL_unpack_sig_get_bits_5 : Nat := 1151
def VR_CALLPC_unpack_sig_get_bits_5 : BitVec 64 := 0x21fc#64
def VR_CALL_unpack_sig_write_sig_node : Nat := 1156
def VR_CALLPC_unpack_sig_write_sig_node : BitVec 64 := 0x2210#64

theorem VR_PC_start_eq_images : VR_PC_start = Images.VR_PC_start := rfl
theorem VR_PC_ver_bgs_layer_eq_images : VR_PC_ver_bgs_layer = Images.VR_PC_ver_bgs_layer := rfl
theorem VR_PC_bo_l1_eq_images : VR_PC_bo_l1 = Images.VR_PC_bo_l1 := rfl
theorem VR_PC_bo_top_eq_images : VR_PC_bo_top = Images.VR_PC_bo_top := rfl
theorem VR_PC_bo_leaf_eq_images : VR_PC_bo_leaf = Images.VR_PC_bo_leaf := rfl
theorem VR_PC_ver_bgs_climb_init_eq_images : VR_PC_ver_bgs_climb_init = Images.VR_PC_ver_bgs_climb_init := rfl
theorem VR_PC_ver_bgs_climb_eq_images : VR_PC_ver_bgs_climb = Images.VR_PC_ver_bgs_climb := rfl
theorem VR_PC_vbc_odd_eq_images : VR_PC_vbc_odd = Images.VR_PC_vbc_odd := rfl
theorem VR_PC_vbc_node_ecall_eq_images : VR_PC_vbc_node_ecall = Images.VR_PC_vbc_node_ecall := rfl
theorem VR_PC_ver_u_loop_eq_images : VR_PC_ver_u_loop = Images.VR_PC_ver_u_loop := rfl
theorem VR_PC_vu_do_h_eq_images : VR_PC_vu_do_h = Images.VR_PC_vu_do_h := rfl
theorem VR_PC_vu_odd_eq_images : VR_PC_vu_odd = Images.VR_PC_vu_odd := rfl
theorem VR_PC_vu_ecall_eq_images : VR_PC_vu_ecall = Images.VR_PC_vu_ecall := rfl
theorem VR_PC_ver_ht_init_eq_images : VR_PC_ver_ht_init = Images.VR_PC_ver_ht_init := rfl
theorem VR_PC_ver_ht_loop_eq_images : VR_PC_ver_ht_loop = Images.VR_PC_ver_ht_loop := rfl
theorem VR_PC_ver_ht_retry_eq_images : VR_PC_ver_ht_retry = Images.VR_PC_ver_ht_retry := rfl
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
theorem VR_PC_decode_wots_eq_images : VR_PC_decode_wots = Images.VR_PC_decode_wots := rfl
theorem VR_PC_dw_lim_ok_eq_images : VR_PC_dw_lim_ok = Images.VR_PC_dw_lim_ok := rfl
theorem VR_PC_dw_red_eq_images : VR_PC_dw_red = Images.VR_PC_dw_red := rfl
theorem VR_PC_dw_red_ns_eq_images : VR_PC_dw_red_ns = Images.VR_PC_dw_red_ns := rfl
theorem VR_PC_dw_red_done_eq_images : VR_PC_dw_red_done = Images.VR_PC_dw_red_done := rfl
theorem VR_PC_dw_loop0_eq_images : VR_PC_dw_loop0 = Images.VR_PC_dw_loop0 := rfl
theorem VR_PC_dw_n0_eq_images : VR_PC_dw_n0 = Images.VR_PC_dw_n0 := rfl
theorem VR_PC_dw_loop1_eq_images : VR_PC_dw_loop1 = Images.VR_PC_dw_loop1 := rfl
theorem VR_PC_dw_n1_eq_images : VR_PC_dw_n1 = Images.VR_PC_dw_n1 := rfl
theorem VR_PC_dw_fail_eq_images : VR_PC_dw_fail = Images.VR_PC_dw_fail := rfl
theorem VR_PC_run_chain_eq_images : VR_PC_run_chain = Images.VR_PC_run_chain := rfl
theorem VR_PC_rc_loop_eq_images : VR_PC_rc_loop = Images.VR_PC_rc_loop := rfl
theorem VR_PC_rc_red_eq_images : VR_PC_rc_red = Images.VR_PC_rc_red := rfl
theorem VR_PC_rc_done_eq_images : VR_PC_rc_done = Images.VR_PC_rc_done := rfl
theorem VR_PC_hout_red_eq_images : VR_PC_hout_red = Images.VR_PC_hout_red := rfl
theorem VR_PC_write_sig_node_eq_images : VR_PC_write_sig_node = Images.VR_PC_write_sig_node := rfl
theorem VR_PC_read_sig_node_eq_images : VR_PC_read_sig_node = Images.VR_PC_read_sig_node := rfl
theorem VR_PC_ht_ver_tree_eq_images : VR_PC_ht_ver_tree = Images.VR_PC_ht_ver_tree := rfl
theorem VR_PC_hvt_chain_eq_images : VR_PC_hvt_chain = Images.VR_PC_hvt_chain := rfl
theorem VR_PC_hvt_rsn_ok_eq_images : VR_PC_hvt_rsn_ok = Images.VR_PC_hvt_rsn_ok := rfl
theorem VR_PC_hvt_cp_eq_images : VR_PC_hvt_cp = Images.VR_PC_hvt_cp := rfl
theorem VR_PC_hvt_z_eq_images : VR_PC_hvt_z = Images.VR_PC_hvt_z := rfl
theorem VR_PC_hvt_z_done_eq_images : VR_PC_hvt_z_done = Images.VR_PC_hvt_z_done := rfl
theorem VR_PC_hvt_auth_eq_images : VR_PC_hvt_auth = Images.VR_PC_hvt_auth := rfl
theorem VR_PC_hvt_do_h_eq_images : VR_PC_hvt_do_h = Images.VR_PC_hvt_do_h := rfl
theorem VR_PC_hvt_odd_eq_images : VR_PC_hvt_odd = Images.VR_PC_hvt_odd := rfl
theorem VR_PC_hvt_h_ecall_eq_images : VR_PC_hvt_h_ecall = Images.VR_PC_hvt_h_ecall := rfl
theorem VR_PC_hvt_done_eq_images : VR_PC_hvt_done = Images.VR_PC_hvt_done := rfl
theorem VR_PC_store_child_eq_images : VR_PC_store_child = Images.VR_PC_store_child := rfl
theorem VR_PC_sc_odd_eq_images : VR_PC_sc_odd = Images.VR_PC_sc_odd := rfl
theorem VR_PC_get_bits_eq_images : VR_PC_get_bits = Images.VR_PC_get_bits := rfl
theorem VR_PC_divmod_limbs_eq_images : VR_PC_divmod_limbs = Images.VR_PC_divmod_limbs := rfl
theorem VR_PC_dml_loop_eq_images : VR_PC_dml_loop = Images.VR_PC_dml_loop := rfl
theorem VR_PC_unpack_sig_eq_images : VR_PC_unpack_sig = Images.VR_PC_unpack_sig := rfl
theorem VR_PC_us_cp_l_eq_images : VR_PC_us_cp_l = Images.VR_PC_us_cp_l := rfl
theorem VR_PC_us_ctr_eq_images : VR_PC_us_ctr = Images.VR_PC_us_ctr := rfl
theorem VR_PC_us_s1_c4_eq_images : VR_PC_us_s1_c4 = Images.VR_PC_us_s1_c4 := rfl
theorem VR_PC_us_s1_d4_eq_images : VR_PC_us_s1_d4 = Images.VR_PC_us_s1_d4 := rfl
theorem VR_PC_us_wh_c5_eq_images : VR_PC_us_wh_c5 = Images.VR_PC_us_wh_c5 := rfl
theorem VR_PC_us_wh_d5_eq_images : VR_PC_us_wh_d5 = Images.VR_PC_us_wh_d5 := rfl
theorem VR_PC_us_zchk_eq_images : VR_PC_us_zchk = Images.VR_PC_us_zchk := rfl
theorem VR_PC_us_raw_eq_images : VR_PC_us_raw = Images.VR_PC_us_raw := rfl
theorem VR_PC_us_raw_r_eq_images : VR_PC_us_raw_r = Images.VR_PC_us_raw_r := rfl
theorem VR_PC_us_raw_write_eq_images : VR_PC_us_raw_write = Images.VR_PC_us_raw_write := rfl
theorem VR_PC_us_fail_eq_images : VR_PC_us_fail = Images.VR_PC_us_fail := rfl
theorem VR_PC_us_ret_eq_images : VR_PC_us_ret = Images.VR_PC_us_ret := rfl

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
