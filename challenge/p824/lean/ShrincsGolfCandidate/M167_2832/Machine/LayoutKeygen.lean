-- Derived from the file of the same name in submission 62ad48fd (Apache 2.0) for the 2,831-byte entry; the submission note, section 4, says what changed.
import ShrincsGolfCandidate.M167_2832.Machine.Images
import ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

abbrev DATA_BASE        : BitVec 64 := 0xfffbf0#64
abbrev ADDR_HBUF        : BitVec 64 := 0x1000#64
abbrev ADDR_HOUT        : BitVec 64 := 0x1040#64
abbrev ADDR_R97         : BitVec 64 := 0x1060#64
abbrev ADDR_CTRS        : BitVec 64 := 0x1070#64
abbrev ADDR_CARRY_REM   : BitVec 64 := 0x1090#64
abbrev ADDR_POS         : BitVec 64 := 0x10e0#64
abbrev ADDR_UINIT       : BitVec 64 := 0x1110#64
abbrev ADDR_LEAVES      : BitVec 64 := 0x1120#64
abbrev ADDR_OWNERS      : BitVec 64 := 0x1180#64
abbrev ADDR_BGS_RK      : BitVec 64 := 0x11e0#64
abbrev ADDR_BGS_DIGS    : BitVec 64 := 0x1240#64
abbrev ADDR_WOTS_DIGS   : BitVec 64 := 0x1260#64
abbrev ADDR_MID128      : BitVec 64 := 0x1320#64
abbrev ADDR_AUTH_TOP    : BitVec 64 := 0x1340#64
abbrev ADDR_AUTH0       : BitVec 64 := 0x1360#64
abbrev ADDR_TOP_TARGET  : BitVec 64 := 0x1380#64
abbrev ADDR_SIGN_STATE  : BitVec 64 := 0x13c0#64
abbrev ADDR_WBUF        : BitVec 64 := 0x1600#64
abbrev ADDR_SMALL_LIMBS : BitVec 64 := 0x1800#64
abbrev ADDR_SMALL_DIGS  : BitVec 64 := 0x1a00#64
abbrev ADDR_NARR        : BitVec 64 := 0x2000#64
abbrev ADDR_DP0_A       : BitVec 64 := 0x10000#64
abbrev ADDR_DP0_B       : BitVec 64 := 0x28000#64
abbrev ADDR_CUM_A       : BitVec 64 := 0x40000#64
abbrev ADDR_L3_HEAP     : BitVec 64 := 0x50000#64
abbrev ADDR_BGS_ROWA    : BitVec 64 := 0x58000#64
abbrev ADDR_BGS_ROWB    : BitVec 64 := 0x5a000#64
abbrev ADDR_BGS_TOP     : BitVec 64 := 0x5c000#64
abbrev ADDR_BGS_CUR     : BitVec 64 := 0x5c200#64
abbrev ADDR_BGS_EDGE    : BitVec 64 := 0x5c400#64
abbrev ADDR_SG_AUTH     : BitVec 64 := 0x5c600#64
abbrev ADDR_SG_CHAINS   : BitVec 64 := 0x5c800#64
abbrev ADDR_BAD_L3      : BitVec 64 := 0x60000#64
abbrev ADDR_BAD_L2      : BitVec 64 := 0x61000#64
abbrev RO_HT_META       : BitVec 64 := 0x0#64
abbrev RO_HMSG_CONSTS   : BitVec 64 := 0x200#64
abbrev RO_BGS_META      : BitVec 64 := 0x240#64
abbrev RO_SW_BASE       : BitVec 64 := 0x260#64
abbrev RO_SMALL_HEAD    : BitVec 64 := 0x3c0#64

/-! ### KG labels and function `CodeAt` slices -/
abbrev KG_PC_kg_start : BitVec 64 := 0x1000#64
abbrev KG_PC_hout_node_c1 : BitVec 64 := 0x102c#64
abbrev KG_PC_hout_nodem : BitVec 64 := 0x105c#64
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x1090#64
abbrev KG_PC_run_chain : BitVec 64 := 0x10e0#64
abbrev KG_PC_rc_init_w0 : BitVec 64 := 0x1128#64
abbrev KG_PC_rc_loop : BitVec 64 := 0x1138#64
abbrev KG_PC_rc_done : BitVec 64 := 0x1190#64
abbrev KG_PC_ht_leaf : BitVec 64 := 0x1194#64
abbrev KG_PC_htl_zbuf : BitVec 64 := 0x1204#64
abbrev KG_PC_htl_pair_loop : BitVec 64 := 0x1210#64
abbrev KG_PC_htl_c0_nosave : BitVec 64 := 0x130c#64
abbrev KG_PC_htl_c0_store : BitVec 64 := 0x1320#64
abbrev KG_PC_htl_c1_nosave : BitVec 64 := 0x13d8#64
abbrev KG_PC_htl_c1_store : BitVec 64 := 0x13ec#64
abbrev KG_PC_htl_pair_next : BitVec 64 := 0x140c#64
abbrev KG_PC_ht_pad_leaf : BitVec 64 := 0x1494#64
abbrev KG_PC_htpl_zbuf : BitVec 64 := 0x1510#64
abbrev KG_PC_build_l3_heap : BitVec 64 := 0x157c#64
abbrev KG_PC_bl3_leaf_loop : BitVec 64 := 0x15b0#64
abbrev KG_PC_bl3_pad : BitVec 64 := 0x15d4#64
abbrev KG_PC_bl3_store_leaf : BitVec 64 := 0x15e4#64
abbrev KG_PC_bl3_lvl_loop : BitVec 64 := 0x160c#64
abbrev KG_PC_bl3_idx_loop : BitVec 64 := 0x1610#64
abbrev KG_PC_bl3_done : BitVec 64 := 0x16c4#64

def CODE_kg_start : List (BitVec 32) := [
<<<<<<< ours
  0x00100513#32, 0x6b00006f#32, 0x000012b7#32, 0x0402b303#32, 0x0482b383#32, 0x02603023#32, 0x02703423#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32
||||||| base
  0x00100513#32, 0x544000ef#32, 0x000012b7#32, 0x0402b303#32, 0x0482b383#32, 0x02603023#32, 0x02703423#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32
=======
  0x00100513#32, 0x578000ef#32, 0x000012b7#32, 0x04028293#32, 0x0002b303#32, 0x0082b383#32, 0x02603023#32, 0x02703423#32,
  0x00100293#32, 0x00000513#32, 0x00000073#32
>>>>>>> theirs
]
theorem codeAt_KG_kg_start : CodeAt keygenImage 0x1000#64 CODE_kg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 11 = CODE_kg_start := by decide +kernel
  exact h ▸ List.take_prefix 11 (keygenImage.code.drop 0)
def CODE_hout_node_c1 : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x02d37333#32, 0x00759593#32, 0x0075d593#32,
  0x03931393#32, 0x0075e5b3#32, 0x00735613#32, 0x00008067#32
]
theorem codeAt_KG_hout_node_c1 : CodeAt keygenImage 0x102c#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 11).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (keygenImage.code.drop 11)
def CODE_hout_nodem : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x08800393#32, 0x02737333#32, 0x00859593#32,
  0x0085d593#32, 0x03831313#32, 0x0065e5b3#32, 0x00000613#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodem : CodeAt keygenImage 0x105c#64 CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 23).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (keygenImage.code.drop 23)
def CODE_hash_merge_m : List (BitVec 32) := [
  0x00001337#32, 0x00189393#32, 0x00e3e3b3#32, 0x02839393#32, 0x007563b3#32, 0x00733023#32, 0x00b33423#32, 0x00c33823#32,
  0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage 0x1090#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 36).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (keygenImage.code.drop 36)
def CODE_run_chain : List (BitVec 32) := [
  0x0a080863#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001537#32, 0x00e53423#32, 0x02053023#32, 0x02053423#32,
  0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08800713#32, 0x00079663#32,
  0x00088463#32, 0x09200713#32, 0x02179313#32, 0x0066e6b3#32, 0x00100893#32, 0x02189893#32, 0x028f1393#32, 0x0076e333#32,
  0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32,
  0x08800713#32, 0x007e9e93#32, 0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32,
  0xfa081ce3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32
]
theorem codeAt_KG_run_chain : CodeAt keygenImage 0x10e0#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 56).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (keygenImage.code.drop 56)
def CODE_ht_leaf : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32,
  0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x001a0b13#32, 0x001b5b13#32, 0x00000b93#32, 0x00000c13#32,
  0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x000012b7#32,
  0x00100313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x01cb9393#32, 0x00736333#32, 0x0062b023#32,
  0x0092b423#32, 0x01003383#32, 0x01803e03#32, 0x0072b823#32, 0x01c2bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32,
  0x0202bc23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x01063c83#32,
  0x01863d03#32, 0x001b9d93#32, 0x00063503#32, 0x00863583#32, 0x00000613#32, 0x00c41693#32, 0x01091293#32, 0x0056e6b3#32,
  0x01cd9293#32, 0x0056e6b3#32, 0x06098863#32, 0x06d13423#32, 0x000012b7#32, 0x26028293#32, 0x003d9313#32, 0x006282b3#32,
  0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32, 0x00000793#32, 0x00100893#32, 0xe11ff0ef#32,
  0x0005d2b7#32, 0x80028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x06813683#32,
  0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00100893#32, 0xdddff0ef#32, 0x0180006f#32, 0x00048713#32, 0x00000793#32,
  0x000a8813#32, 0x00100893#32, 0xdc5ff0ef#32, 0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32,
  0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0x0d4df463#32, 0x000c8513#32, 0x000d0593#32, 0x00000613#32,
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098863#32, 0x06d13423#32, 0x000012b7#32,
  0x26028293#32, 0x003d9313#32, 0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32,
  0x00000793#32, 0x00100893#32, 0xd45ff0ef#32, 0x0005d2b7#32, 0x80028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00100893#32, 0xd11ff0ef#32,
  0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00100893#32, 0xcf9ff0ef#32, 0x004d9293#32, 0x00001337#32,
  0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001b8b93#32, 0xe16be0e3#32,
  0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32,
  0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0xc09ff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32
]
theorem codeAt_KG_ht_leaf : CodeAt keygenImage 0x1194#64 CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 101).take 192 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 192 (keygenImage.code.drop 101)
def CODE_ht_pad_leaf : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x000012b7#32, 0x00100313#32, 0x00c51393#32, 0x00736333#32, 0x01061393#32, 0x00736333#32,
  0x0062b023#32, 0x00b2b423#32, 0x01003e03#32, 0x01803e83#32, 0x01c2b823#32, 0x01d2bc23#32, 0x0202b023#32, 0x0202b423#32,
  0x0202b823#32, 0x0202bc23#32, 0x00050693#32, 0x00058713#32, 0x00060793#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x000012b7#32, 0x63028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32,
  0x00828293#32, 0xfe62ece3#32, 0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c69393#32, 0x00736333#32, 0x01079393#32,
  0x00736333#32, 0x00653023#32, 0x00e53423#32, 0x00063383#32, 0x00863e03#32, 0x01063e83#32, 0x01863f03#32, 0x00753823#32,
  0x01c53c23#32, 0x03d53023#32, 0x03e53423#32, 0x00000293#32, 0x18000593#32, 0x00000073#32, 0xaf1ff0ef#32, 0x00013083#32,
  0x01010113#32, 0x00008067#32
]
theorem codeAt_KG_ht_pad_leaf : CodeAt keygenImage 0x1494#64 CODE_ht_pad_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 293).take 58 = CODE_ht_pad_leaf := by decide +kernel
  exact h ▸ List.take_prefix 58 (keygenImage.code.drop 293)
def CODE_build_l3_heap : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00050413#32, 0x00000493#32, 0x20000913#32, 0x1a000993#32, 0x00050a37#32, 0x0334f263#32, 0x00300513#32, 0x00000593#32,
  0x00048613#32, 0x00000693#32, 0x01600713#32, 0x02a00793#32, 0xbc9ff0ef#32, 0x0140006f#32, 0x00300513#32, 0x00000593#32,
  0x00048613#32, 0xeb5ff0ef#32, 0x20048293#32, 0x00529293#32, 0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00148493#32, 0xfb24e8e3#32, 0x00000493#32, 0x10000913#32, 0x00000993#32, 0x01390ab3#32, 0x006a9293#32, 0x005a02b3#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00003537#32, 0x20050513#32,
  0x01099313#32, 0x00656533#32, 0x01c49313#32, 0x00656533#32, 0x00000593#32, 0xa41ff0ef#32, 0xa09ff0ef#32, 0x005a9293#32,
  0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00198993#32, 0xfb29e0e3#32, 0x00195913#32, 0x00148493#32,
  0x00800293#32, 0xf854e6e3#32, 0x04040063#32, 0x040a3603#32, 0x048a3683#32, 0x050a3703#32, 0x060a3783#32, 0x068a3803#32,
  0x070a3883#32, 0x00000513#32, 0x00c51513#32, 0x08050513#32, 0x00c51513#32, 0x00350513#32, 0x00c51513#32, 0x20050513#32,
  0x00000593#32, 0x9d1ff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_KG_build_l3_heap : CodeAt keygenImage 0x157c#64 CODE_build_l3_heap := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 351).take 91 = CODE_build_l3_heap := by decide +kernel
  exact h ▸ List.take_prefix 91 (keygenImage.code.drop 351)

/-! ### Pilot keygen tail (`build_search`, `search`, `trial`, `exhausted`, `commit`, `selected`) -/
abbrev KG_PC_tail : BitVec 64 := 0x16b4#64
def CODE_kg_tail : List (BitVec 32) := ShrincsGolfCandidate.M167_2831.Machine.PilotImages.keygenTail
theorem codeAt_KG_kg_tail : CodeAt keygenImage 0x16b4#64 CODE_kg_tail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 429).take 51 = CODE_kg_tail := by decide +kernel
  exact h ▸ List.take_prefix 51 (keygenImage.code.drop 429)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
