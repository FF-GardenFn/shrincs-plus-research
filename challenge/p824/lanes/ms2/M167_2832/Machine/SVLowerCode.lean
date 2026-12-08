import ShrincsGolfCandidate.M167_2822.Machine.SVImages
import ShrincsGolfCandidate.M167_2832.Machine.Base

/-! Lower-signing slices of the assembled 2822 image.  PCs are byte addresses. -/
namespace ShrincsGolfCandidate.M167_2832.Machine.SVLowerCode

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2822.Machine

set_option maxRecDepth 32000

def unrankWords : List (BitVec 32) := SVImages.CODE_SG_unrank_wots_mitm

theorem codeAt_unrank : CodeAt SVImages.signImage 0x1ea8#64 unrankWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 938).take 242 = unrankWords := by decide +kernel
  exact he ▸ List.take_prefix 242 (SVImages.signImage.code.drop 938)

def subtreeWords : List (BitVec 32) := SVImages.CODE_SG_ht_subtree

theorem codeAt_subtree : CodeAt SVImages.signImage 0x2a10#64 subtreeWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 1668).take 88 = subtreeWords := by decide +kernel
  exact he ▸ List.take_prefix 88 (SVImages.signImage.code.drop 1668)

def signWords : List (BitVec 32) := SVImages.CODE_SG_ht_sign

theorem codeAt_sign : CodeAt SVImages.signImage 0x2d04#64 signWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 1857).take 256 = signWords := by decide +kernel
  exact he ▸ List.take_prefix 256 (SVImages.signImage.code.drop 1857)

def retainHookWords : List (BitVec 32) := [
  0x2350006f#32]

theorem codeAt_retainHook : CodeAt SVImages.signImage 0x2b58#64 retainHookWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 1750).take 1 = retainHookWords := by decide +kernel
  exact he ▸ List.take_prefix 1 (SVImages.signImage.code.drop 1750)

def lowerHookWords : List (BitVec 32) := [
  0x64c0006f#32]

theorem codeAt_lowerHook : CodeAt SVImages.signImage 0x2f50#64 lowerHookWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 2004).take 1 = lowerHookWords := by decide +kernel
  exact he ▸ List.take_prefix 1 (SVImages.signImage.code.drop 2004)

def retainWords : List (BitVec 32) := [
  0x02f13823#32, 0x03013c23#32, 0x00013083#32, 0xdc4ff06f#32]

theorem codeAt_retain : CodeAt SVImages.signImage 0x358c#64 retainWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 2403).take 4 = retainWords := by decide +kernel
  exact he ▸ List.take_prefix 4 (SVImages.signImage.code.drop 2403)

def lowerWords : List (BitVec 32) := [
  0x00200293#32, 0x0e5a7463#32, 0x06814f83#32, 0x0ff57293#32, 0x0df28e63#32, 0x00100e93#32,
  0x00000713#32, 0x00000893#32, 0xf0010e13#32, 0x00500f13#32, 0x030e3783#32, 0x01d7c7b3#32,
  0x038e3803#32, 0x00fe3023#32, 0x010e3423#32, 0x020e3603#32, 0x028e3683#32, 0x20000513#32,
  0x01e55533#32, 0xfff50513#32, 0x01051513#32, 0x01cf1293#32, 0x00556533#32, 0x00ca1293#32,
  0x00556533#32, 0x20056513#32, 0x000a8593#32, 0xd35fd0ef#32, 0xcfdfd0ef#32, 0x00050793#32,
  0x00058813#32, 0x040e0e13#32, 0x001f0f13#32, 0xfa2e18e3#32, 0x0ff57293#32, 0x01f28c63#32,
  0x001e8e93#32, 0x00fed293#32, 0xf80284e3#32, 0xffe00513#32, 0xa8dff06f#32, 0x052b6463#32,
  0x00800293#32, 0x30000313#32, 0xfc010393#32, 0x006b6c63#32, 0xfff28293#32, 0xfc038393#32,
  0x40030313#32, 0x00135313#32, 0xfedff06f#32, 0x0005c337#32, 0x60030313#32, 0x00529293#32,
  0x00530333#32, 0x0003b283#32, 0x00533023#32, 0x0083b283#32, 0x00533423#32, 0x08a13023#32,
  0x8c9ff06f#32]

theorem codeAt_lower : CodeAt SVImages.signImage 0x359c#64 lowerWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have he : (SVImages.signImage.code.drop 2407).take 61 = lowerWords := by decide +kernel
  exact he ▸ List.take_prefix 61 (SVImages.signImage.code.drop 2407)

/-- The individual basic blocks used by symbolic execution. -/
theorem codeAt_retainStores : CodeAt SVImages.signImage 0x358c#64 [0x02f13823#32, 0x03013c23#32] :=
  CodeAt.sub codeAt_retain 0 2 (by decide)

theorem codeAt_replayRa : CodeAt SVImages.signImage 0x3594#64 [0x00013083#32] :=
  CodeAt.sub codeAt_retain 2 1 (by decide)

theorem codeAt_subtreeResume : CodeAt SVImages.signImage 0x2b5c#64 [0x00813403#32, 0x01013483#32, 0x01813903#32, 0x04010113#32] :=
  CodeAt.sub codeAt_subtree 83 4 (by decide)

theorem codeAt_signResume : CodeAt SVImages.signImage 0x2f54#64 [
    0x08b13423#32, 0x08c13823#32, 0x00549293#32, 0x0005c337#32, 0x60030313#32, 0x005302b3#32,
    0x012b7a63#32] :=
  CodeAt.sub codeAt_sign 148 7 (by decide)

theorem codeAt_dispatch : CodeAt SVImages.signImage 0x359c#64 [0x00200293#32, 0x0e5a7463#32] :=
  CodeAt.sub codeAt_lower 0 2 (by decide)

theorem codeAt_zeroTest : CodeAt SVImages.signImage 0x35a4#64 [0x06814f83#32, 0x0ff57293#32, 0x0df28e63#32] :=
  CodeAt.sub codeAt_lower 2 3 (by decide)

theorem codeAt_init : CodeAt SVImages.signImage 0x35b0#64 [0x00100e93#32, 0x00000713#32, 0x00000893#32] :=
  CodeAt.sub codeAt_lower 5 3 (by decide)

theorem codeAt_beginTrial : CodeAt SVImages.signImage 0x35bc#64 [0xf0010e13#32, 0x00500f13#32, 0x030e3783#32, 0x01d7c7b3#32, 0x038e3803#32] :=
  CodeAt.sub codeAt_lower 8 5 (by decide)

theorem codeAt_prepare : CodeAt SVImages.signImage 0x35d0#64 [
    0x00fe3023#32, 0x010e3423#32, 0x020e3603#32, 0x028e3683#32, 0x20000513#32, 0x01e55533#32,
    0xfff50513#32, 0x01051513#32, 0x01cf1293#32, 0x00556533#32, 0x00ca1293#32, 0x00556533#32,
    0x20056513#32, 0x000a8593#32] :=
  CodeAt.sub codeAt_lower 13 14 (by decide)

theorem codeAt_advance : CodeAt SVImages.signImage 0x3610#64 [0x00050793#32, 0x00058813#32, 0x040e0e13#32, 0x001f0f13#32, 0xfa2e18e3#32] :=
  CodeAt.sub codeAt_lower 29 5 (by decide)

theorem codeAt_checkY : CodeAt SVImages.signImage 0x3624#64 [0x0ff57293#32, 0x01f28c63#32] :=
  CodeAt.sub codeAt_lower 34 2 (by decide)

theorem codeAt_bump : CodeAt SVImages.signImage 0x362c#64 [0x001e8e93#32, 0x00fed293#32, 0xf80284e3#32] :=
  CodeAt.sub codeAt_lower 36 3 (by decide)

theorem codeAt_abort : CodeAt SVImages.signImage 0x3638#64 [0xffe00513#32, 0xa8dff06f#32] :=
  CodeAt.sub codeAt_lower 39 2 (by decide)

theorem codeAt_hit : CodeAt SVImages.signImage 0x3640#64 [0x052b6463#32] :=
  CodeAt.sub codeAt_lower 41 1 (by decide)

theorem codeAt_heightInit : CodeAt SVImages.signImage 0x3644#64 [0x00800293#32, 0x30000313#32, 0xfc010393#32] :=
  CodeAt.sub codeAt_lower 42 3 (by decide)

theorem codeAt_heightTest : CodeAt SVImages.signImage 0x3650#64 [0x006b6c63#32] :=
  CodeAt.sub codeAt_lower 45 1 (by decide)

theorem codeAt_heightNext : CodeAt SVImages.signImage 0x3654#64 [0xfff28293#32, 0xfc038393#32, 0x40030313#32, 0x00135313#32, 0xfedff06f#32] :=
  CodeAt.sub codeAt_lower 46 5 (by decide)

theorem codeAt_patchLo : CodeAt SVImages.signImage 0x3668#64 [
    0x0005c337#32, 0x60030313#32, 0x00529293#32, 0x00530333#32, 0x0003b283#32, 0x00533023#32] :=
  CodeAt.sub codeAt_lower 51 6 (by decide)

theorem codeAt_patchHi : CodeAt SVImages.signImage 0x3680#64 [0x0083b283#32, 0x00533423#32] :=
  CodeAt.sub codeAt_lower 57 2 (by decide)

theorem codeAt_rejoin : CodeAt SVImages.signImage 0x3688#64 [0x08a13023#32, 0x8c9ff06f#32] :=
  CodeAt.sub codeAt_lower 59 2 (by decide)

theorem codeAt_mergeJal : CodeAt SVImages.signImage 0x3608#64 [0xd35fd0ef#32] :=
  CodeAt.sub codeAt_lower 27 1 (by decide)

theorem codeAt_projectJal : CodeAt SVImages.signImage 0x360c#64 [0xcfdfd0ef#32] :=
  CodeAt.sub codeAt_lower 28 1 (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.SVLowerCode
