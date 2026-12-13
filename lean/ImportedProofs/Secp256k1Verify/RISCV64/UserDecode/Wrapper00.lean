import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : instructions[0]! = #[19, 1, 1, 197] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc5010113#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 1, 1, 197])

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : instructions[1]! = #[35, 48, 17, 52] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x34113023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 17, 52])

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : instructions[2]! = #[35, 52, 129, 52] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x34813423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 129, 52])

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : instructions[3]! = #[35, 56, 145, 52] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x34913823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 145, 52])

private theorem decode4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : instructions[4]! = #[35, 60, 33, 53] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x35213c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 33, 53])

private theorem decode5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : instructions[5]! = #[35, 48, 49, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37313023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 49, 55])

private theorem decode6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : instructions[6]! = #[35, 52, 65, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37413423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 65, 55])

private theorem decode7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : instructions[7]! = #[35, 56, 81, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37513823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 81, 55])

private theorem decode8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : instructions[8]! = #[35, 60, 97, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37613c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 97, 55])

private theorem decode9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : instructions[9]! = #[35, 48, 113, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39713023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 113, 57])

private theorem decode10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : instructions[10]! = #[35, 52, 129, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39813423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 129, 57])

private theorem decode11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : instructions[11]! = #[35, 56, 145, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39913823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 145, 57])

private theorem decode12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : instructions[12]! = #[35, 60, 161, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39a13c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 161, 57])

private theorem decode13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : instructions[13]! = #[35, 48, 177, 59] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3bb13023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 177, 59])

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

private theorem decode16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 16 := by
  have native : instructions[16]! = #[178, 137] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x89b2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[178, 137])

private theorem decode17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 17 := by
  have native : instructions[17]! = #[54, 138] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a36#16) in m under profile as callerInstruction
    agrees (decodeChunk #[54, 138])

private theorem decode18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 18 := by
  have native : instructions[18]! = #[151, 28, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c97#32) in m under profile as callerInstruction
    agrees (decodeChunk #[151, 28, 0, 0])

private theorem decode19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 19 := by
  have native : instructions[19]! = #[147, 140, 12, 126] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7e0c8c93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 140, 12, 126])

private theorem decode20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 20 := by
  have native : instructions[20]! = #[10, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[10, 133])

private theorem decode21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 21 := by
  have native : instructions[21]! = #[166, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x85a6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[166, 133])

private theorem decode22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 22 := by
  have native : instructions[22]! = #[239, 0, 64, 112] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x704000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 64, 112])

private theorem decode23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 23 := by
  have native : instructions[23]! = #[99, 18, 5, 108] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6c051263#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 18, 5, 108])

def Wrapper00Indexes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

theorem Wrapper00Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper00Indexes) : Certificate m i := by
  simp only [Wrapper00Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode16 m profile
  · exact decode17 m profile
  · exact decode18 m profile
  · exact decode19 m profile
  · exact decode20 m profile
  · exact decode21 m profile
  · exact decode22 m profile
  · exact decode23 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
