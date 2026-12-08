import ShrincsGolfCandidate.M167_2832.Machine.Rv
import ShrincsGolfCandidate.M167_2822.Machine.SVImages

/-! Instruction slices used by the sign entry proof. All offsets are measured in words from
    0x1000. Checking the supplied image here does not depend on the other images' bindings. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVSignCode
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev rowImage := ShrincsGolfCandidate.M167_2822.Machine.SVImages.signImage

def startCode : List (BitVec 32) := [
  0x00000513#32, 0x4b40206f#32, 0x00050437#32, 0x010004b7#32, 0xdf048493#32, 0x0304b903#32,
  0x000019b7#32, 0x38098993#32, 0x04043503#32, 0x04843583#32, 0x00090613#32, 0x1cd000ef#32,
  0x00c9b023#32, 0x00a9b823#32, 0x00b9bc23#32, 0x06043503#32, 0x06843583#32, 0x00090613#32,
  0x1b1000ef#32, 0x00c9b423#32, 0x02a9b023#32, 0x02b9b423#32, 0x00010537#32, 0x00b00593#32,
  0x02b00613#32, 0x1a200693#32, 0x4ad000ef#32, 0x00028537#32, 0x00b00593#32, 0x03500613#32,
  0x1d700693#32, 0x499000ef#32, 0x571000ef#32, 0x00001537#32, 0x00200293#32, 0x00553023#32,
  0x00003303#32, 0x00803383#32, 0x00653423#32, 0x00753823#32, 0x03003303#32, 0x00653c23#32,
  0x03803303#32, 0x02653023#32, 0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32,
  0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x00063403#32, 0x00863483#32, 0x02049493#32, 0x0204d493#32, 0x00000913#32, 0x040009b7#32,
  0x00000a13#32, 0x00001ab7#32, 0x380a8a93#32, 0x000abb03#32, 0x008abb83#32, 0x00001537#32,
  0x00300293#32, 0x00553023#32, 0x03003303#32, 0x00653c23#32, 0x03803303#32, 0x02653023#32,
  0x04003303#32, 0x02653423#32, 0x04803303#32, 0x02653823#32, 0x02053c23#32, 0x01240333#32,
  0x008333b3#32, 0x007483b3#32, 0x02039393#32, 0x0203d393#32, 0x00001537#32, 0x00653423#32,
  0x00753823#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x159000ef#32, 0x14050463#32, 0x00865293#32, 0x00029663#32, 0x13759e63#32, 0x0080006f#32,
  0x13659a63#32, 0x00665313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32,
  0x00ce5e33#32, 0x001e7e13#32, 0x100e1a63#32, 0x00961e93#32, 0x00deeeb3#32, 0x006ed313#32,
  0x00331313#32, 0x000613b7#32, 0x00638333#32, 0x00033e03#32, 0x01de5e33#32, 0x001e7e13#32,
  0x0e0e1663#32, 0x00060c13#32, 0x00068c93#32, 0x01240333#32, 0x008333b3#32, 0x007483b3#32,
  0x02039393#32, 0x0203d393#32, 0x000012b7#32, 0x06028293#32, 0x0062b023#32, 0x0072b423#32,
  0x008c5293#32, 0x00029863#32, 0x020ab303#32, 0x028ab383#32, 0x00c0006f#32, 0x010ab303#32,
  0x018ab383#32, 0x000012b7#32, 0x09028293#32, 0x0062b023#32, 0x0072b423#32, 0x00058513#32,
  0x139000ef#32, 0x51c010ef#32, 0x2d5010ef#32, 0x08054a63#32, 0x00300293#32, 0x02551663#32,
  0x006c5313#32, 0x00331313#32, 0x000603b7#32, 0x00638333#32, 0x00033e03#32, 0x00100e93#32,
  0x018e9eb3#32, 0x01de6e33#32, 0x01c33023#32, 0x0380006f#32, 0x00200293#32, 0x02551863#32,
  0x009c1e93#32, 0x019eeeb3#32, 0x006ed313#32, 0x00331313#32, 0x000613b7#32, 0x00638333#32,
  0x00033e03#32, 0x00100f13#32, 0x01df1f33#32, 0x01ee6e33#32, 0x01c33023#32, 0x001a0a13#32,
  0x01300293#32, 0x0142ec63#32, 0x00190913#32, 0xe5396ce3#32, 0x00c0006f#32, 0x00190913#32,
  0xe7396ee3#32, 0x00100293#32, 0x00100513#32, 0x00000073#32, 0x3c80206f#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32]

theorem codeAt_startCode : CodeAt rowImage 0x1000#64 startCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 0).take 182 = startCode := by decide +kernel
  exact h ▸ List.take_prefix 182 (rowImage.code.drop 0)

theorem data_length : rowImage.data.length = 1040 := by decide +kernel

def cumCode : List (BitVec 32) := [
  0x00040537#32, 0x00053023#32, 0x00053423#32, 0x00000593#32, 0x00000613#32, 0x000266b7#32,
  0x20068693#32, 0x00024737#32, 0x0b870713#32, 0x000277b7#32, 0xf1078793#32, 0x00025837#32,
  0xdc880813#32, 0x1a300893#32, 0x00b00f93#32, 0x0006b283#32, 0x0007b303#32, 0x00083383#32,
  0x03f383b3#32, 0x00730e33#32, 0x03c28eb3#32, 0x03c2bf33#32, 0x01d585b3#32, 0x01d5beb3#32,
  0x01e60633#32, 0x01d60633#32, 0x00b53823#32, 0x00c53c23#32, 0x00073283#32, 0x03f282b3#32,
  0x02628eb3#32, 0x0262bf33#32, 0x01d585b3#32, 0x01d5beb3#32, 0x01e60633#32, 0x01d60633#32,
  0x02b53023#32, 0x02c53423#32, 0x02050513#32, 0x00868693#32, 0x00870713#32, 0xff878793#32,
  0xff880813#32, 0xfff88893#32, 0xf80896e3#32, 0x00008067#32]

theorem codeAt_cumCode : CodeAt rowImage 0x1df0#64 cumCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 892).take 46 = cumCode := by decide +kernel
  exact h ▸ List.take_prefix 46 (rowImage.code.drop 892)

def entryJump : List (BitVec 32) := [
  0x4b40206f#32
]

theorem codeAt_entryJump : CodeAt rowImage 0x1004#64 entryJump := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 1).take 1 = entryJump := by decide +kernel
  exact h ▸ List.take_prefix 1 (rowImage.code.drop 1)

def setup418 : List (BitVec 32) := [
  0x1a200693#32
]

theorem codeAt_setup418 : CodeAt rowImage 0x1064#64 setup418 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 25).take 1 = setup418 := by decide +kernel
  exact h ▸ List.take_prefix 1 (rowImage.code.drop 25)

def finishJump : List (BitVec 32) := [
  0x3c80206f#32
]

theorem codeAt_finishJump : CodeAt rowImage 0x12c8#64 finishJump := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 178).take 1 = finishJump := by decide +kernel
  exact h ▸ List.take_prefix 1 (rowImage.code.drop 178)

def topCode : List (BitVec 32) := [
  0xb70fe0ef#32, 0x00050e37#32, 0x00000713#32, 0x00000893#32, 0x040e3503#32, 0x048e3583#32,
  0x09c000ef#32, 0x00028f93#32, 0x060e3503#32, 0x068e3583#32, 0x08c000ef#32, 0x09f28263#32,
  0x1e0e3f03#32, 0x00100e93#32, 0x60033537#32, 0x20050513#32, 0x00000593#32, 0x1c0e3603#32,
  0x1c8e3683#32, 0x01df47b3#32, 0x1e8e3803#32, 0xe31fd0ef#32, 0xdf9fd0ef#32, 0x00050793#32,
  0x00058813#32, 0x70013537#32, 0x20050513#32, 0x00000593#32, 0x0c0e3603#32, 0x0c8e3683#32,
  0xe0dfd0ef#32, 0xdd5fd0ef#32, 0x034000ef#32, 0x01f28a63#32, 0x001e8e93#32, 0x00fed293#32,
  0xfa0284e3#32, 0xd71fd06f#32, 0x01df4f33#32, 0x1fee3023#32, 0x0efe3023#32, 0x0f0e3423#32,
  0x06ae3023#32, 0x06be3423#32, 0xaa1fd06f#32, 0x0a100393#32, 0x027572b3#32, 0x0275f333#32,
  0x07900693#32, 0x02d30333#32, 0x006282b3#32, 0x0272f2b3#32, 0x00008067#32
]

theorem codeAt_topCode : CodeAt rowImage 0x34b8#64 topCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 2350).take 53 = topCode := by decide +kernel
  exact h ▸ List.take_prefix 53 (rowImage.code.drop 2350)

def dispatchCode : List (BitVec 32) := [
  0x00150293#32, 0x00028463#32, 0xc25fd06f#32
]

theorem codeAt_dispatchCode : CodeAt rowImage 0x3690#64 dispatchCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 2468).take 3 = dispatchCode := by decide +kernel
  exact h ▸ List.take_prefix 3 (rowImage.code.drop 2468)

def packCode : List (BitVec 32) := [
  0x00001f37#32, 0x090f3503#32, 0x098f3583#32, 0x0a100613#32, 0xb4cfe0ef#32, 0x03855293#32,
  0x00859593#32, 0x0055e5b3#32, 0x00851513#32, 0x08af3823#32, 0x08bf3c23#32, 0xa3dff0ef#32
]

theorem codeAt_packCode : CodeAt rowImage 0x369c#64 packCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 2471).take 12 = packCode := by decide +kernel
  exact h ▸ List.take_prefix 12 (rowImage.code.drop 2471)

def spliceCode : List (BitVec 32) := [
  0x000012b7#32, 0x8de28293#32, 0x08628313#32, 0x0012c383#32, 0x00728023#32, 0x00128293#32,
  0xfe629ae3#32, 0x0ef28313#32, 0x0022c383#32, 0x00728023#32, 0x00128293#32, 0xfe629ae3#32,
  0x10328313#32, 0x0032c383#32, 0x00728023#32, 0x00128293#32, 0xfe629ae3#32, 0xbbdfd06f#32
]

theorem codeAt_spliceCode : CodeAt rowImage 0x36cc#64 spliceCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (rowImage.code.drop 2483).take 18 = spliceCode := by decide +kernel
  exact h ▸ List.take_prefix 18 (rowImage.code.drop 2483)

end ShrincsGolfCandidate.M167_2832.Machine.SVSignCode
