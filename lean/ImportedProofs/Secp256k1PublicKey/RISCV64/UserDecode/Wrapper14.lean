import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode224 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 224 := by
  have native : instructions[224]! = #[35, 12, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 12, 249, 1])

private theorem decode225 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 225 := by
  have native : instructions[225]! = #[147, 95, 135, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 3])

private theorem decode226 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 226 := by
  have native : instructions[226]! = #[163, 12, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90ca3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 12, 249, 1])

private theorem decode227 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 227 := by
  have native : instructions[227]! = #[147, 95, 7, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3075f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 7, 3])

private theorem decode228 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 228 := by
  have native : instructions[228]! = #[35, 13, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90d23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 13, 249, 1])

private theorem decode229 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 229 := by
  have native : instructions[229]! = #[147, 95, 135, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 2])

private theorem decode230 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 230 := by
  have native : instructions[230]! = #[163, 13, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90da3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 13, 249, 1])

private theorem decode231 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 231 := by
  have native : instructions[231]! = #[147, 95, 7, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2075f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 7, 2])

private theorem decode232 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 232 := by
  have native : instructions[232]! = #[35, 14, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90e23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 14, 249, 1])

private theorem decode233 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 233 := by
  have native : instructions[233]! = #[147, 95, 135, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 1])

private theorem decode234 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 234 := by
  have native : instructions[234]! = #[163, 14, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90ea3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 14, 249, 1])

private theorem decode235 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 235 := by
  have native : instructions[235]! = #[147, 95, 7, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1075f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 7, 1])

private theorem decode236 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 236 := by
  have native : instructions[236]! = #[35, 15, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90f23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 15, 249, 1])

private theorem decode237 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 237 := by
  have native : instructions[237]! = #[147, 95, 135, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 0])

private theorem decode238 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 238 := by
  have native : instructions[238]! = #[163, 15, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90fa3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 15, 249, 1])

private theorem decode239 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 239 := by
  have native : instructions[239]! = #[147, 95, 7, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x75f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 7, 0])

def Wrapper14Indexes : List Nat := [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]

theorem Wrapper14Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper14Indexes) : Certificate m i := by
  simp only [Wrapper14Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode224 m profile
  · exact decode225 m profile
  · exact decode226 m profile
  · exact decode227 m profile
  · exact decode228 m profile
  · exact decode229 m profile
  · exact decode230 m profile
  · exact decode231 m profile
  · exact decode232 m profile
  · exact decode233 m profile
  · exact decode234 m profile
  · exact decode235 m profile
  · exact decode236 m profile
  · exact decode237 m profile
  · exact decode238 m profile
  · exact decode239 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PublicKey.RISCV64
