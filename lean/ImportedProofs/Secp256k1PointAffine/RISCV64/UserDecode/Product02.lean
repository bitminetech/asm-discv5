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

private theorem decode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : chunks[40]! = #[179, 132, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f884b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 248, 3])

private theorem decode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : chunks[41]! = #[51, 185, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f8b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 248, 3])

private theorem decode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : chunks[42]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : chunks[43]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : chunks[44]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : chunks[45]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : chunks[46]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : chunks[47]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : chunks[48]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : chunks[49]! = #[51, 191, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13ebf33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 191, 62, 1])

private theorem decode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : chunks[50]! = #[128, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7280#16) in m under profile as callerInstruction
    agrees (decoder #[128, 114])

private theorem decode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : chunks[51]! = #[51, 132, 130, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2828433#32) in m under profile as callerInstruction
    agrees (decoder #[51, 132, 130, 2])

private theorem decode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : chunks[52]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : chunks[53]! = #[132, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6284#16) in m under profile as callerInstruction
    agrees (decoder #[132, 98])

private theorem decode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : chunks[54]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : chunks[55]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : chunks[56]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

private theorem decode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : chunks[57]! = #[179, 180, 146, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x92b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 146, 0])

private theorem decode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : chunks[58]! = #[206, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 146])

private theorem decode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : chunks[59]! = #[179, 185, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 50, 1])

def Product02Indexes : List Nat := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

theorem Product02Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product02Indexes) : Certificate m i := by
  simp only [Product02Indexes, List.mem_cons, List.not_mem_nil] at member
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

end Discv5.Imported.Secp256k1PointAffine.RISCV64
