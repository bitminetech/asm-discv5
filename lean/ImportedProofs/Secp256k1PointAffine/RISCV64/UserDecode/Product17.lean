import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .multiply
private abbrev decoder := (familyAt 0).decoder .multiply
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode340 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 340 := by
  have native : chunks[340]! = #[38, 159] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9f26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 159])

private theorem decode341 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 341 := by
  have native : chunks[341]! = #[154, 130] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x829a#16) in m under profile as callerInstruction
    agrees (decoder #[154, 130])

private theorem decode342 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 342 := by
  have native : chunks[342]! = #[30, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x831e#16) in m under profile as callerInstruction
    agrees (decoder #[30, 131])

private theorem decode343 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 343 := by
  have native : chunks[343]! = #[242, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x83f2#16) in m under profile as callerInstruction
    agrees (decoder #[242, 131])

private theorem decode344 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 344 := by
  have native : chunks[344]! = #[118, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e76#16) in m under profile as callerInstruction
    agrees (decoder #[118, 142])

private theorem decode345 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 345 := by
  have native : chunks[345]! = #[250, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8efa#16) in m under profile as callerInstruction
    agrees (decoder #[250, 142])

private theorem decode346 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 346 := by
  have native : chunks[346]! = #[129, 68] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4481#16) in m under profile as callerInstruction
    agrees (decoder #[129, 68])

private theorem decode347 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 347 := by
  have native : chunks[347]! = #[128, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6280#16) in m under profile as callerInstruction
    agrees (decoder #[128, 98])

private theorem decode348 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 348 := by
  have native : chunks[348]! = #[51, 185, 130, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x82b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 130, 0])

private theorem decode349 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 349 := by
  have native : chunks[349]! = #[51, 135, 130, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40828733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 135, 130, 64])

private theorem decode350 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 350 := by
  have native : chunks[350]! = #[179, 57, 151, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9739b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 151, 0])

private theorem decode351 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 351 := by
  have native : chunks[351]! = #[5, 143] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8f05#16) in m under profile as callerInstruction
    agrees (decoder #[5, 143])

private theorem decode352 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 352 := by
  have native : chunks[352]! = #[179, 100, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13964b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 100, 57, 1])

private theorem decode353 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 353 := by
  have native : chunks[353]! = #[128, 102] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6680#16) in m under profile as callerInstruction
    agrees (decoder #[128, 102])

private theorem decode354 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 354 := by
  have native : chunks[354]! = #[51, 57, 131, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x833933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 131, 0])

private theorem decode355 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 355 := by
  have native : chunks[355]! = #[179, 7, 131, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x408307b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 7, 131, 64])

private theorem decode356 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 356 := by
  have native : chunks[356]! = #[179, 185, 151, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x97b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 151, 0])

private theorem decode357 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 357 := by
  have native : chunks[357]! = #[133, 143] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8f85#16) in m under profile as callerInstruction
    agrees (decoder #[133, 143])

private theorem decode358 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 358 := by
  have native : chunks[358]! = #[179, 100, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13964b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 100, 57, 1])

private theorem decode359 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 359 := by
  have native : chunks[359]! = #[128, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6a80#16) in m under profile as callerInstruction
    agrees (decoder #[128, 106])

def Product17Indexes : List Nat := [340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359]

theorem Product17Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product17Indexes) : Certificate m i := by
  simp only [Product17Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode340 m profile
  · exact decode341 m profile
  · exact decode342 m profile
  · exact decode343 m profile
  · exact decode344 m profile
  · exact decode345 m profile
  · exact decode346 m profile
  · exact decode347 m profile
  · exact decode348 m profile
  · exact decode349 m profile
  · exact decode350 m profile
  · exact decode351 m profile
  · exact decode352 m profile
  · exact decode353 m profile
  · exact decode354 m profile
  · exact decode355 m profile
  · exact decode356 m profile
  · exact decode357 m profile
  · exact decode358 m profile
  · exact decode359 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
