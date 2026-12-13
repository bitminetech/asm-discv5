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

private theorem decode360 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 360 := by
  have native : chunks[360]! = #[51, 185, 131, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x83b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 131, 0])

private theorem decode361 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 361 := by
  have native : chunks[361]! = #[51, 136, 131, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40838833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 136, 131, 64])

private theorem decode362 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 362 := by
  have native : chunks[362]! = #[179, 57, 152, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9839b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 152, 0])

private theorem decode363 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 363 := by
  have native : chunks[363]! = #[51, 8, 152, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40980833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 8, 152, 64])

private theorem decode364 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 364 := by
  have native : chunks[364]! = #[179, 100, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13964b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 100, 57, 1])

private theorem decode365 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 365 := by
  have native : chunks[365]! = #[128, 110] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6e80#16) in m under profile as callerInstruction
    agrees (decoder #[128, 110])

private theorem decode366 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 366 := by
  have native : chunks[366]! = #[51, 57, 142, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8e3933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 142, 0])

private theorem decode367 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 367 := by
  have native : chunks[367]! = #[179, 8, 142, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x408e08b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 8, 142, 64])

private theorem decode368 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 368 := by
  have native : chunks[368]! = #[179, 185, 152, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x98b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 152, 0])

private theorem decode369 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 369 := by
  have native : chunks[369]! = #[179, 136, 152, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x409888b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 136, 152, 64])

private theorem decode370 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 370 := by
  have native : chunks[370]! = #[179, 100, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13964b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 100, 57, 1])

private theorem decode371 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 371 := by
  have native : chunks[371]! = #[51, 185, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9eb933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 158, 0])

private theorem decode372 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 372 := by
  have native : chunks[372]! = #[125, 25] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x197d#16) in m under profile as callerInstruction
    agrees (decoder #[125, 25])

private theorem decode373 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 373 := by
  have native : chunks[373]! = #[179, 73, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5749b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 73, 87, 0])

private theorem decode374 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 374 := by
  have native : chunks[374]! = #[179, 249, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x129f9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 249, 41, 1])

private theorem decode375 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 375 := by
  have native : chunks[375]! = #[179, 194, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132c2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 194, 50, 1])

private theorem decode376 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 376 := by
  have native : chunks[376]! = #[179, 201, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x67c9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 201, 103, 0])

private theorem decode377 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 377 := by
  have native : chunks[377]! = #[179, 249, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x129f9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 249, 41, 1])

private theorem decode378 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 378 := by
  have native : chunks[378]! = #[51, 67, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1334333#32) in m under profile as callerInstruction
    agrees (decoder #[51, 67, 51, 1])

private theorem decode379 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 379 := by
  have native : chunks[379]! = #[179, 73, 120, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7849b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 73, 120, 0])

def Product18Indexes : List Nat := [360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379]

theorem Product18Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product18Indexes) : Certificate m i := by
  simp only [Product18Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
