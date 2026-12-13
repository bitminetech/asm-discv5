import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : instructions[0]! = #[19, 1, 1, 221] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xdd010113#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 1, 1, 221])

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : instructions[1]! = #[134, 227] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe386#16) in m under profile as callerInstruction
    agrees (decodeChunk #[134, 227])

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : instructions[2]! = #[162, 231] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 231])

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : instructions[3]! = #[166, 235] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xeba6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[166, 235])

private theorem decode4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : instructions[4]! = #[202, 239] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xefca#16) in m under profile as callerInstruction
    agrees (decodeChunk #[202, 239])

private theorem decode5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : instructions[5]! = #[206, 243] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf3ce#16) in m under profile as callerInstruction
    agrees (decodeChunk #[206, 243])

private theorem decode6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : instructions[6]! = #[210, 247] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf7d2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[210, 247])

private theorem decode7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : instructions[7]! = #[214, 251] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfbd6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 251])

private theorem decode8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : instructions[8]! = #[218, 255] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xffda#16) in m under profile as callerInstruction
    agrees (decodeChunk #[218, 255])

private theorem decode9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : instructions[9]! = #[35, 48, 113, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21713023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 113, 33])

private theorem decode10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : instructions[10]! = #[35, 52, 129, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21813423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 129, 33])

private theorem decode11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : instructions[11]! = #[35, 56, 145, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21913823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 145, 33])

private theorem decode12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : instructions[12]! = #[35, 60, 161, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21a13c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 161, 33])

private theorem decode13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : instructions[13]! = #[35, 48, 177, 35] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x23b13023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 177, 35])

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
  have native : instructions[15]! = #[151, 29, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d97#32) in m under profile as callerInstruction
    agrees (decodeChunk #[151, 29, 0, 0])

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

end Discv5.Imported.Secp256k1PointAdd.RISCV64
