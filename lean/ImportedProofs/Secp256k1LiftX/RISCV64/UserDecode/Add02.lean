import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .add
private abbrev decoder := (images 0).decoder .add
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : chunks[40]! = #[131, 190, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0186be83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 190, 134, 1])

private theorem decode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : chunks[41]! = #[179, 53, 222, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01de35b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 53, 222, 1])

private theorem decode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : chunks[42]! = #[179, 8, 222, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41de08b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 8, 222, 65])

private theorem decode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : chunks[43]! = #[51, 182, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f8b633#32) in m under profile as callerInstruction
    agrees (decoder #[51, 182, 248, 1])

private theorem decode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : chunks[44]! = #[179, 136, 248, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41f888b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 136, 248, 65])

private theorem decode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : chunks[45]! = #[179, 239, 197, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00c5efb3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 239, 197, 0])

private theorem decode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : chunks[46]! = #[179, 53, 255, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01ff35b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 53, 255, 1])

private theorem decode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : chunks[47]! = #[253, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x15fd#16) in m under profile as callerInstruction
    agrees (decoder #[253, 21])

private theorem decode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : chunks[48]! = #[51, 70, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00574633#32) in m under profile as callerInstruction
    agrees (decoder #[51, 70, 87, 0])

private theorem decode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : chunks[49]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as callerInstruction
    agrees (decoder #[109, 142])

private theorem decode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : chunks[50]! = #[179, 194, 194, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00c2c2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 194, 194, 0])

private theorem decode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : chunks[51]! = #[51, 198, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0067c633#32) in m under profile as callerInstruction
    agrees (decoder #[51, 198, 103, 0])

private theorem decode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : chunks[52]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as callerInstruction
    agrees (decoder #[109, 142])

private theorem decode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : chunks[53]! = #[51, 67, 195, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00c34333#32) in m under profile as callerInstruction
    agrees (decoder #[51, 67, 195, 0])

private theorem decode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : chunks[54]! = #[51, 70, 120, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00784633#32) in m under profile as callerInstruction
    agrees (decoder #[51, 70, 120, 0])

private theorem decode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : chunks[55]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as callerInstruction
    agrees (decoder #[109, 142])

private theorem decode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : chunks[56]! = #[179, 195, 195, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00c3c3b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 195, 195, 0])

private theorem decode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : chunks[57]! = #[51, 198, 200, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01c8c633#32) in m under profile as callerInstruction
    agrees (decoder #[51, 198, 200, 1])

private theorem decode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : chunks[58]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as callerInstruction
    agrees (decoder #[109, 142])

private theorem decode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : chunks[59]! = #[51, 78, 206, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00ce4e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 78, 206, 0])

def Add02Indexes : List Nat := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

theorem Add02Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Add02Indexes) : Certificate m i := by
  simp only [Add02Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode40 m profile
  · exact decode41 m profile
  · exact decode42 m profile
  · exact decode43 m profile
  · exact decode44 m profile
  · exact decode45 m profile
  · exact decode46 m profile
  · exact decode47 m profile
  · exact decode48 m profile
  · exact decode49 m profile
  · exact decode50 m profile
  · exact decode51 m profile
  · exact decode52 m profile
  · exact decode53 m profile
  · exact decode54 m profile
  · exact decode55 m profile
  · exact decode56 m profile
  · exact decode57 m profile
  · exact decode58 m profile
  · exact decode59 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
