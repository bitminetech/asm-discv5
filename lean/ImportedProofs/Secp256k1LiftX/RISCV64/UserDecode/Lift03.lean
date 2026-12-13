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

private theorem decode60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : chunks[60]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 104, 248, 1])

private theorem decode61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : chunks[61]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
    agrees (decoder #[34, 8])

private theorem decode62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : chunks[62]! = #[131, 79, 249, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00f94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 249, 0])

private theorem decode63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : chunks[63]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 104, 248, 1])

private theorem decode64 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 64 := by
  have native : chunks[64]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
    agrees (decoder #[34, 8])

private theorem decode65 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 65 := by
  have native : chunks[65]! = #[131, 79, 9, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01094f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 9, 1])

private theorem decode66 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 66 := by
  have native : chunks[66]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
    agrees (decoder #[51, 104, 248, 1])

private theorem decode67 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 67 := by
  have native : chunks[67]! = #[131, 71, 25, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01194783#32) in m under profile as callerInstruction
    agrees (decoder #[131, 71, 25, 1])

private theorem decode68 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 68 := by
  have native : chunks[68]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode69 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 69 := by
  have native : chunks[69]! = #[131, 79, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01294f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 41, 1])

private theorem decode70 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 70 := by
  have native : chunks[70]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

private theorem decode71 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 71 := by
  have native : chunks[71]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode72 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 72 := by
  have native : chunks[72]! = #[131, 79, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01394f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 57, 1])

private theorem decode73 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 73 := by
  have native : chunks[73]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

private theorem decode74 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 74 := by
  have native : chunks[74]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode75 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 75 := by
  have native : chunks[75]! = #[131, 79, 73, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01494f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 73, 1])

private theorem decode76 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 76 := by
  have native : chunks[76]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

private theorem decode77 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 77 := by
  have native : chunks[77]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode78 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 78 := by
  have native : chunks[78]! = #[131, 79, 89, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01594f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 89, 1])

private theorem decode79 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 79 := by
  have native : chunks[79]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

def Lift03Indexes : List Nat := [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

theorem Lift03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift03Indexes) : Certificate m i := by
  simp only [Lift03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode60 m profile
  · exact decode61 m profile
  · exact decode62 m profile
  · exact decode63 m profile
  · exact decode64 m profile
  · exact decode65 m profile
  · exact decode66 m profile
  · exact decode67 m profile
  · exact decode68 m profile
  · exact decode69 m profile
  · exact decode70 m profile
  · exact decode71 m profile
  · exact decode72 m profile
  · exact decode73 m profile
  · exact decode74 m profile
  · exact decode75 m profile
  · exact decode76 m profile
  · exact decode77 m profile
  · exact decode78 m profile
  · exact decode79 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
