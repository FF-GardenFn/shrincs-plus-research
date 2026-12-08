-- New file of the 2,831-byte entry (Apache 2.0); see the submission note.
import ShrincsGolfCandidate.M167_2832.Machine.ImagesData
import ShrincsGolfCandidate.M167_2832.Machine.ImagesSign

/-! Generated from the pinned accepted words and the assembly of the changed and appended routines.
    Data and code only. The accepted submission remains separately importable. -/
namespace ShrincsGolfCandidate.M167_2831.Machine.PilotImages
open ShrincsGolf ShrincsGolf.Riscv

abbrev KG_PC_build_search : BitVec 64 := 0x16b4#64
abbrev KG_PC_search : BitVec 64 := 0x16bc#64
abbrev KG_PC_trial : BitVec 64 := 0x16dc#64
abbrev KG_PC_exhausted : BitVec 64 := 0x1738#64
abbrev KG_PC_commit : BitVec 64 := 0x1740#64
abbrev KG_PC_selected : BitVec 64 := 0x1758#64

def keygenTail : List (BitVec 32) := [
  0x00000513#32, 0xe91ff0ef#32, 0x00050e37#32, 0x00000713#32, 0x00000893#32, 0x040e4f83#32,
  0x060e4283#32, 0x09f28463#32, 0x1e0e3f03#32, 0x00100e93#32, 0x60033537#32, 0x20050513#32,
  0x00000593#32, 0x1c0e3603#32, 0x1c8e3683#32, 0x01df47b3#32, 0x1e8e3803#32, 0x965ff0ef#32,
  0x92dff0ef#32, 0x00050793#32, 0x00058813#32, 0x70013537#32, 0x20050513#32, 0x00000593#32,
  0x0c0e3603#32, 0x0c8e3683#32, 0x941ff0ef#32, 0x909ff0ef#32, 0x0ff57293#32, 0x01f28c63#32,
  0x001e8e93#32, 0x00fed293#32, 0xfa0284e3#32, 0x00100513#32, 0x8e9ff06f#32, 0x01df4f33#32,
  0x1fee3023#32, 0x0efe3023#32, 0x0f0e3423#32, 0x06ae3023#32, 0x06be3423#32, 0x40002537#32,
  0x90050513#32, 0x00151513#32, 0x00000593#32, 0x040e3603#32, 0x048e3683#32, 0x060e3783#32,
  0x068e3803#32, 0x8e5ff0ef#32, 0x88dff06f#32
]

def keygenCode : List (BitVec 32) := Id.run do
  let code := ShrincsGolfCandidate.M167_2832.Machine.Images.keygenCode
  let code := code.set 1 0x6b00006f#32  -- PC 0x1004
  return code ++ keygenTail

abbrev SG_PC_build_search : BitVec 64 := 0x34b8#64
abbrev SG_PC_search : BitVec 64 := 0x34bc#64
abbrev SG_PC_trial : BitVec 64 := 0x34dc#64
abbrev SG_PC_exhausted : BitVec 64 := 0x3538#64
abbrev SG_PC_commit : BitVec 64 := 0x353c#64
abbrev SG_PC_selected : BitVec 64 := 0x3554#64
abbrev SG_PC_pack_compact : BitVec 64 := 0x3558#64
abbrev SG_PC_compact : BitVec 64 := 0x355c#64
abbrev SG_PC_compact_byte : BitVec 64 := 0x3568#64

def signTail : List (BitVec 32) := [
  0xb70fe0ef#32, 0x00050e37#32, 0x00000713#32, 0x00000893#32, 0x040e4f83#32, 0x060e4283#32,
  0x09f28263#32, 0x1e0e3f03#32, 0x00100e93#32, 0x60033537#32, 0x20050513#32, 0x00000593#32,
  0x1c0e3603#32, 0x1c8e3683#32, 0x01df47b3#32, 0x1e8e3803#32, 0xe45fd0ef#32, 0xe0dfd0ef#32,
  0x00050793#32, 0x00058813#32, 0x70013537#32, 0x20050513#32, 0x00000593#32, 0x0c0e3603#32,
  0x0c8e3683#32, 0xe21fd0ef#32, 0xde9fd0ef#32, 0x0ff57293#32, 0x01f28a63#32, 0x001e8e93#32,
  0x00fed293#32, 0xfa0284e3#32, 0xd85fd06f#32, 0x01df4f33#32, 0x1fee3023#32, 0x0efe3023#32,
  0x0f0e3423#32, 0x06ae3023#32, 0x06be3423#32, 0xab5fd06f#32, 0xbadff0ef#32, 0x000012b7#32,
  0xa5528293#32, 0x10a28313#32, 0x0012c383#32, 0x00728023#32, 0x00128293#32, 0xfe629ae3#32,
  0xd55fd06f#32
]

def signCode : List (BitVec 32) := Id.run do
  let code := ShrincsGolfCandidate.M167_2832.Machine.Images.signCode
  let code := code.set 1 0x4b40206f#32  -- PC 0x1004
  let code := code.set 178 0x2900206f#32  -- PC 0x12c8
  return code ++ signTail

abbrev VF_PC_restore_product : BitVec 64 := 0x107c#64
abbrev VF_PC_vf_store_top : BitVec 64 := 0x10c0#64
abbrev VF_PC_expand : BitVec 64 := 0x28b0#64
abbrev VF_PC_expand_byte : BitVec 64 := 0x28bc#64
abbrev VF_PC_restore_byte : BitVec 64 := 0x28d4#64

def verifyTail : List (BitVec 32) := [
  0x000012b7#32, 0xb5f28293#32, 0xef628313#32, 0xfff2c383#32, 0x00728023#32, 0xfff28293#32,
  0xfe629ae3#32, 0x00028023#32, 0xbfcff06f#32, 0xdc82b583#32, 0x40ba0eb3#32, 0x06300f13#32,
  0x03ee8eb3#32, 0x0ffefe93#32, 0xf94fe06f#32
]

def verifyCode : List (BitVec 32) := Id.run do
  let code := ShrincsGolfCandidate.M167_2832.Machine.Images.verifyCode
  let code := code.set 0 0x0b1010ef#32  -- PC 0x1000
  let code := code.set 30 0x0580006f#32  -- PC 0x1078
  let code := code.set 31 0xd502b303#32  -- PC 0x107c
  let code := code.set 32 0x01d36333#32  -- PC 0x1080
  let code := code.set 33 0xd582b383#32  -- PC 0x1084
  let code := code.set 41 0x00be8eb3#32  -- PC 0x10a4
  let code := code.set 42 0x00bebfb3#32  -- PC 0x10a8
  let code := code.set 46 0x006fe463#32  -- PC 0x10b8
  let code := code.set 47 0x7b40106f#32  -- PC 0x10bc
  let code := code.set 48 0x0002b823#32  -- PC 0x10c0
  let code := code.set 51 0x6bc0106f#32  -- PC 0x10cc
  let code := code.set 1498 0x16c0006f#32  -- PC 0x2768
  return code ++ verifyTail

def keygenImage : Image := ⟨keygenCode, []⟩
def signImage : Image := ⟨signCode, ShrincsGolfCandidate.M167_2832.Machine.Images.rodataBytes⟩
def verifyImage : Image := ⟨verifyCode, ShrincsGolfCandidate.M167_2832.Machine.Images.rodataBytes⟩

def images : Program → Image
  | .keygen => keygenImage
  | .sign => signImage
  | .verify => verifyImage

def layout : Layout := { secretKey := 0, publicKey := 32, message := 48, signature := 80 }
def submission : Submission := ⟨⟨2831⟩, layout, images⟩

end ShrincsGolfCandidate.M167_2831.Machine.PilotImages
