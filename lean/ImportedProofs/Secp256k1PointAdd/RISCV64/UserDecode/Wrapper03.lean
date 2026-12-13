import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : instructions[48]! = #[150, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf896#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 248])

private theorem decode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : instructions[49]! = #[131, 50, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 1])

private theorem decode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : instructions[50]! = #[150, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 252])

private theorem decode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : instructions[51]! = #[131, 50, 6, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 2])

private theorem decode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : instructions[52]! = #[22, 225] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe116#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 225])

private theorem decode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : instructions[53]! = #[131, 50, 134, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 2])

private theorem decode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : instructions[54]! = #[22, 229] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe516#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 229])

private theorem decode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : instructions[55]! = #[131, 50, 6, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 3])

private theorem decode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : instructions[56]! = #[22, 233] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe916#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 233])

private theorem decode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : instructions[57]! = #[131, 50, 134, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 3])

private theorem decode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : instructions[58]! = #[22, 237] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xed16#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 237])

private theorem decode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : instructions[59]! = #[131, 50, 6, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x4063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 4])

private theorem decode60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : instructions[60]! = #[22, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf116#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 241])

private theorem decode61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : instructions[61]! = #[131, 50, 134, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x4863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 4])

private theorem decode62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : instructions[62]! = #[22, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf516#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 245])

private theorem decode63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : instructions[63]! = #[131, 50, 6, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 5])

def Wrapper03Indexes : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem Wrapper03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper03Indexes) : Certificate m i := by
  simp only [Wrapper03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode60 m profile
  · exact decode61 m profile
  · exact decode62 m profile
  · exact decode63 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
