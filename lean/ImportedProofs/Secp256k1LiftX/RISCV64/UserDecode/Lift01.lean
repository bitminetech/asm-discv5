import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .lift
private abbrev decoder := (images 0).decoder .lift
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 20 := by
  have native : chunks[20]! = #[147, 130, 233, 255] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xffe98293#32) in m under profile as callerInstruction
    agrees (decoder #[147, 130, 233, 255])

private theorem decode21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 21 := by
  have native : chunks[21]! = #[5, 67] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4305#16) in m under profile as callerInstruction
    agrees (decoder #[5, 67])

private theorem decode22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 22 := by
  have native : chunks[22]! = #[99, 106, 83, 38] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x26536a63#32) in m under profile as callerInstruction
    agrees (decoder #[99, 106, 83, 38])

private theorem decode23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 23 := by
  have native : chunks[23]! = #[131, 72, 25, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00194883#32) in m under profile as callerInstruction
    agrees (decoder #[131, 72, 25, 0])

private theorem decode24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 24 := by
  have native : chunks[24]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 8])

private theorem decode25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 25 := by
  have native : chunks[25]! = #[131, 79, 41, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00294f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 41, 0])

private theorem decode26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 26 := by
  have native : chunks[26]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 232, 248, 1])

private theorem decode27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 27 := by
  have native : chunks[27]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 8])

private theorem decode28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 28 := by
  have native : chunks[28]! = #[131, 79, 57, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00394f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 57, 0])

private theorem decode29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 29 := by
  have native : chunks[29]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 232, 248, 1])

private theorem decode30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 30 := by
  have native : chunks[30]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 8])

private theorem decode31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 31 := by
  have native : chunks[31]! = #[131, 79, 73, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00494f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 73, 0])

private theorem decode32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : chunks[32]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 232, 248, 1])

private theorem decode33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : chunks[33]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 8])

private theorem decode34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : chunks[34]! = #[131, 79, 89, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00594f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 89, 0])

private theorem decode35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : chunks[35]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 232, 248, 1])

private theorem decode36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 36 := by
  have native : chunks[36]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 8])

private theorem decode37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 37 := by
  have native : chunks[37]! = #[131, 79, 105, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00694f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 105, 0])

private theorem decode38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : chunks[38]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 232, 248, 1])

private theorem decode39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : chunks[39]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 8])

def Lift01Indexes : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

theorem Lift01Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift01Indexes) : Certificate m i := by
  simp only [Lift01Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode20 m profile
  · exact decode21 m profile
  · exact decode22 m profile
  · exact decode23 m profile
  · exact decode24 m profile
  · exact decode25 m profile
  · exact decode26 m profile
  · exact decode27 m profile
  · exact decode28 m profile
  · exact decode29 m profile
  · exact decode30 m profile
  · exact decode31 m profile
  · exact decode32 m profile
  · exact decode33 m profile
  · exact decode34 m profile
  · exact decode35 m profile
  · exact decode36 m profile
  · exact decode37 m profile
  · exact decode38 m profile
  · exact decode39 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
