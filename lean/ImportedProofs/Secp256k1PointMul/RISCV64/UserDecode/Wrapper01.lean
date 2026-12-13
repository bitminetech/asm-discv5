import ImportedProofs.Secp256k1PointMul.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 16 := by
  have native : instructions[16]! = #[151, 29, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d97#32) in m under profile as callerInstruction
    agrees (decodeChunk #[151, 29, 0, 0])

private theorem decode17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 17 := by
  have native : instructions[17]! = #[147, 141, 141, 215] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xd78d8d93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 141, 141, 215])

private theorem decode18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 18 := by
  have native : instructions[18]! = #[131, 50, 6, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x63283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 0])

private theorem decode19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 19 := by
  have native : instructions[19]! = #[150, 225] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe196#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 225])

private theorem decode20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 20 := by
  have native : instructions[20]! = #[131, 50, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 0])

private theorem decode21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 21 := by
  have native : instructions[21]! = #[150, 229] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe596#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 229])

private theorem decode22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 22 := by
  have native : instructions[22]! = #[131, 50, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 1])

private theorem decode23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 23 := by
  have native : instructions[23]! = #[150, 233] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe996#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 233])

private theorem decode24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 24 := by
  have native : instructions[24]! = #[131, 50, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 1])

private theorem decode25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 25 := by
  have native : instructions[25]! = #[150, 237] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xed96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 237])

private theorem decode26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 26 := by
  have native : instructions[26]! = #[131, 50, 6, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 2])

private theorem decode27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 27 := by
  have native : instructions[27]! = #[150, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf196#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 241])

private theorem decode28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 28 := by
  have native : instructions[28]! = #[131, 50, 134, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2863283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 134, 2])

private theorem decode29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 29 := by
  have native : instructions[29]! = #[150, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf596#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 245])

private theorem decode30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 30 := by
  have native : instructions[30]! = #[131, 50, 6, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3063283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 6, 3])

private theorem decode31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 31 := by
  have native : instructions[31]! = #[150, 249] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf996#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 249])

def Wrapper01Indexes : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem Wrapper01Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper01Indexes) : Certificate m i := by
  simp only [Wrapper01Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode16 m profile
  · exact decode17 m profile
  · exact decode18 m profile
  · exact decode19 m profile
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
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointMul.RISCV64
