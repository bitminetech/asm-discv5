import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : instructions[0]! = #[109, 113] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x716d#16) in m under profile as callerInstruction
    agrees (decodeChunk #[109, 113])

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : instructions[1]! = #[6, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf106#16) in m under profile as callerInstruction
    agrees (decodeChunk #[6, 241])

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : instructions[2]! = #[34, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf522#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 245])

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : instructions[3]! = #[38, 249] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf926#16) in m under profile as callerInstruction
    agrees (decodeChunk #[38, 249])

private theorem decode4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : instructions[4]! = #[74, 253] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfd4a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[74, 253])

private theorem decode5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : instructions[5]! = #[206, 225] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe1ce#16) in m under profile as callerInstruction
    agrees (decodeChunk #[206, 225])

private theorem decode6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : instructions[6]! = #[210, 229] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe5d2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[210, 229])

private theorem decode7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : instructions[7]! = #[214, 233] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe9d6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 233])

private theorem decode8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : instructions[8]! = #[218, 237] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xedda#16) in m under profile as callerInstruction
    agrees (decodeChunk #[218, 237])

private theorem decode9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : instructions[9]! = #[222, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf1de#16) in m under profile as callerInstruction
    agrees (decodeChunk #[222, 241])

private theorem decode10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : instructions[10]! = #[226, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf5e2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[226, 245])

private theorem decode11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : instructions[11]! = #[230, 249] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf9e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 249])

private theorem decode12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : instructions[12]! = #[234, 253] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfdea#16) in m under profile as callerInstruction
    agrees (decodeChunk #[234, 253])

private theorem decode13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : instructions[13]! = #[110, 226] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe26e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[110, 226])

private theorem decode14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 14 := by
  have native : instructions[14]! = #[170, 132] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x84aa#16) in m under profile as callerInstruction
    agrees (decodeChunk #[170, 132])

private theorem decode15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 15 := by
  have native : instructions[15]! = #[46, 137] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x892e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[46, 137])

def Wrapper00Indexes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem Wrapper00Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper00Indexes) : Certificate m i := by
  simp only [Wrapper00Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode0 m profile
  · exact decode1 m profile
  · exact decode2 m profile
  · exact decode3 m profile
  · exact decode4 m profile
  · exact decode5 m profile
  · exact decode6 m profile
  · exact decode7 m profile
  · exact decode8 m profile
  · exact decode9 m profile
  · exact decode10 m profile
  · exact decode11 m profile
  · exact decode12 m profile
  · exact decode13 m profile
  · exact decode14 m profile
  · exact decode15 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Decompress.RISCV64
