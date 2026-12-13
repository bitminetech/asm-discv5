import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode360 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 360 := by
  have native : instructions[360]! = #[51, 142, 232, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e88e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 142, 232, 65])

private theorem decode361 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 361 := by
  have native : instructions[361]! = #[51, 63, 222, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1de3f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 63, 222, 1])

private theorem decode362 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 362 := by
  have native : instructions[362]! = #[51, 14, 222, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41de0e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 222, 65])

private theorem decode363 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 363 := by
  have native : instructions[363]! = #[179, 238, 239, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1efeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 239, 1])

private theorem decode364 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 364 := by
  have native : instructions[364]! = #[253, 30] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1efd#16) in m under profile as callerInstruction
    agrees (decodeChunk #[253, 30])

private theorem decode365 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 365 := by
  have native : instructions[365]! = #[51, 207, 226, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xe2cf33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 207, 226, 0])

private theorem decode366 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 366 := by
  have native : instructions[366]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode367 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 367 := by
  have native : instructions[367]! = #[51, 71, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e74733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 71, 231, 1])

private theorem decode368 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 368 := by
  have native : instructions[368]! = #[51, 79, 243, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf34f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 79, 243, 0])

private theorem decode369 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 369 := by
  have native : instructions[369]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode370 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 370 := by
  have native : instructions[370]! = #[179, 199, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e7c7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 199, 231, 1])

private theorem decode371 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 371 := by
  have native : instructions[371]! = #[51, 207, 3, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x103cf33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 207, 3, 1])

private theorem decode372 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 372 := by
  have native : instructions[372]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode373 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 373 := by
  have native : instructions[373]! = #[51, 72, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e84833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 72, 232, 1])

private theorem decode374 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 374 := by
  have native : instructions[374]! = #[51, 79, 30, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x11e4f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 79, 30, 1])

private theorem decode375 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 375 := by
  have native : instructions[375]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode376 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 376 := by
  have native : instructions[376]! = #[179, 200, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e8c8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 200, 232, 1])

private theorem decode377 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 377 := by
  have native : instructions[377]! = #[35, 48, 225, 38] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x26e13023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 225, 38])

private theorem decode378 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 378 := by
  have native : instructions[378]! = #[35, 52, 241, 38] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x26f13423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 241, 38])

private theorem decode379 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 379 := by
  have native : instructions[379]! = #[35, 56, 1, 39] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x27013823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 1, 39])

private theorem decode380 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 380 := by
  have native : instructions[380]! = #[35, 60, 17, 39] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x27113c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 17, 39])

private theorem decode381 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 381 := by
  have native : instructions[381]! = #[133, 66] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4285#16) in m under profile as callerInstruction
    agrees (decodeChunk #[133, 66])

private theorem decode382 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 382 := by
  have native : instructions[382]! = #[35, 48, 81, 48] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x30513023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 81, 48])

private theorem decode383 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 383 := by
  have native : instructions[383]! = #[35, 52, 1, 48] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x30013423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 1, 48])

def Wrapper15Indexes : List Nat := [360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]

theorem Wrapper15Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper15Indexes) : Certificate m i := by
  simp only [Wrapper15Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode360 m profile
  · exact decode361 m profile
  · exact decode362 m profile
  · exact decode363 m profile
  · exact decode364 m profile
  · exact decode365 m profile
  · exact decode366 m profile
  · exact decode367 m profile
  · exact decode368 m profile
  · exact decode369 m profile
  · exact decode370 m profile
  · exact decode371 m profile
  · exact decode372 m profile
  · exact decode373 m profile
  · exact decode374 m profile
  · exact decode375 m profile
  · exact decode376 m profile
  · exact decode377 m profile
  · exact decode378 m profile
  · exact decode379 m profile
  · exact decode380 m profile
  · exact decode381 m profile
  · exact decode382 m profile
  · exact decode383 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
