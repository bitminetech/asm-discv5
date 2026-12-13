import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode336 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 336 := by
  have native : instructions[336]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode337 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 337 := by
  have native : instructions[337]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode338 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 338 := by
  have native : instructions[338]! = #[131, 79, 233, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 233, 1])

private theorem decode339 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 339 := by
  have native : instructions[339]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode340 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 340 := by
  have native : instructions[340]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode341 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 341 := by
  have native : instructions[341]! = #[131, 79, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 249, 1])

private theorem decode342 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 342 := by
  have native : instructions[342]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode343 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 343 := by
  have native : instructions[343]! = #[3, 191, 12, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xcbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 12, 0])

private theorem decode344 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 344 := by
  have native : instructions[344]! = #[179, 62, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e73eb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 62, 231, 1])

private theorem decode345 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 345 := by
  have native : instructions[345]! = #[179, 2, 231, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e702b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 2, 231, 65])

private theorem decode346 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 346 := by
  have native : instructions[346]! = #[3, 191, 140, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8cbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 140, 0])

private theorem decode347 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 347 := by
  have native : instructions[347]! = #[179, 191, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e7bfb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 191, 231, 1])

private theorem decode348 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 348 := by
  have native : instructions[348]! = #[51, 131, 231, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e78333#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 131, 231, 65])

private theorem decode349 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 349 := by
  have native : instructions[349]! = #[51, 63, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d33f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 63, 211, 1])

private theorem decode350 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 350 := by
  have native : instructions[350]! = #[51, 3, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d30333#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 3, 211, 65])

private theorem decode351 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 351 := by
  have native : instructions[351]! = #[179, 238, 239, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1efeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 239, 1])

private theorem decode352 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 352 := by
  have native : instructions[352]! = #[3, 191, 12, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10cbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 12, 1])

private theorem decode353 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 353 := by
  have native : instructions[353]! = #[179, 63, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e83fb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 63, 232, 1])

private theorem decode354 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 354 := by
  have native : instructions[354]! = #[179, 3, 232, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e803b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 3, 232, 65])

private theorem decode355 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 355 := by
  have native : instructions[355]! = #[51, 191, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3bf33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 191, 211, 1])

private theorem decode356 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 356 := by
  have native : instructions[356]! = #[179, 131, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d383b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 131, 211, 65])

private theorem decode357 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 357 := by
  have native : instructions[357]! = #[179, 238, 239, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1efeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 239, 1])

private theorem decode358 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 358 := by
  have native : instructions[358]! = #[3, 191, 140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18cbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 140, 1])

private theorem decode359 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 359 := by
  have native : instructions[359]! = #[179, 191, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e8bfb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 191, 232, 1])

def Wrapper14Indexes : List Nat := [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359]

theorem Wrapper14Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper14Indexes) : Certificate m i := by
  simp only [Wrapper14Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode336 m profile
  · exact decode337 m profile
  · exact decode338 m profile
  · exact decode339 m profile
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

end Discv5.Imported.Secp256k1Verify.RISCV64
