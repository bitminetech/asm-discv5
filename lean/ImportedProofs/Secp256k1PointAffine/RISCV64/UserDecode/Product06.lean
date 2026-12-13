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

private theorem decode120 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 120 := by
  have native : chunks[120]! = #[179, 185, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 51, 1])

private theorem decode121 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 121 := by
  have native : chunks[121]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode122 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 122 := by
  have native : chunks[122]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode123 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 123 := by
  have native : chunks[123]! = #[179, 132, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f884b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 248, 3])

private theorem decode124 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 124 := by
  have native : chunks[124]! = #[51, 185, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f8b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 248, 3])

private theorem decode125 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 125 := by
  have native : chunks[125]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode126 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 126 := by
  have native : chunks[126]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode127 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 127 := by
  have native : chunks[127]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 128 := by
  have native : chunks[128]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 129 := by
  have native : chunks[129]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 130 := by
  have native : chunks[130]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 131 := by
  have native : chunks[131]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 132 := by
  have native : chunks[132]! = #[51, 191, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13ebf33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 191, 62, 1])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : chunks[133]! = #[128, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7280#16) in m under profile as callerInstruction
    agrees (decoder #[128, 114])

private theorem decode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 134 := by
  have native : chunks[134]! = #[51, 132, 130, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2828433#32) in m under profile as callerInstruction
    agrees (decoder #[51, 132, 130, 2])

private theorem decode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 135 := by
  have native : chunks[135]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 136 := by
  have native : chunks[136]! = #[132, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6284#16) in m under profile as callerInstruction
    agrees (decoder #[132, 98])

private theorem decode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 137 := by
  have native : chunks[137]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 138 := by
  have native : chunks[138]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 139 := by
  have native : chunks[139]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

def Product06Indexes : List Nat := [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]

theorem Product06Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product06Indexes) : Certificate m i := by
  simp only [Product06Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode120 m profile
  · exact decode121 m profile
  · exact decode122 m profile
  · exact decode123 m profile
  · exact decode124 m profile
  · exact decode125 m profile
  · exact decode126 m profile
  · exact decode127 m profile
  · exact decode128 m profile
  · exact decode129 m profile
  · exact decode130 m profile
  · exact decode131 m profile
  · exact decode132 m profile
  · exact decode133 m profile
  · exact decode134 m profile
  · exact decode135 m profile
  · exact decode136 m profile
  · exact decode137 m profile
  · exact decode138 m profile
  · exact decode139 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
