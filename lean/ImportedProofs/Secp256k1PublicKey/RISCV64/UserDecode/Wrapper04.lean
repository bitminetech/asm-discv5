import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode64 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 64 := by
  have native : instructions[64]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode65 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 65 := by
  have native : instructions[65]! = #[131, 207, 36, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x124cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 36, 1])

private theorem decode66 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 66 := by
  have native : instructions[66]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode67 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 67 := by
  have native : instructions[67]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode68 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 68 := by
  have native : instructions[68]! = #[131, 207, 52, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x134cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 52, 1])

private theorem decode69 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 69 := by
  have native : instructions[69]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode70 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 70 := by
  have native : instructions[70]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode71 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 71 := by
  have native : instructions[71]! = #[131, 207, 68, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x144cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 68, 1])

private theorem decode72 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 72 := by
  have native : instructions[72]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode73 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 73 := by
  have native : instructions[73]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode74 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 74 := by
  have native : instructions[74]! = #[131, 207, 84, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x154cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 84, 1])

private theorem decode75 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 75 := by
  have native : instructions[75]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode76 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 76 := by
  have native : instructions[76]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode77 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 77 := by
  have native : instructions[77]! = #[131, 207, 100, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x164cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 100, 1])

private theorem decode78 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 78 := by
  have native : instructions[78]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode79 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 79 := by
  have native : instructions[79]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

def Wrapper04Indexes : List Nat := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

theorem Wrapper04Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper04Indexes) : Certificate m i := by
  simp only [Wrapper04Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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

end Discv5.Imported.Secp256k1PublicKey.RISCV64
