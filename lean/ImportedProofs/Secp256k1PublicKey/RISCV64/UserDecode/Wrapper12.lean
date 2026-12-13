import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode192 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 192 := by
  have native : instructions[192]! = #[35, 4, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 4, 249, 1])

private theorem decode193 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 193 := by
  have native : instructions[193]! = #[147, 95, 136, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 3])

private theorem decode194 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 194 := by
  have native : instructions[194]! = #[163, 4, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f904a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 4, 249, 1])

private theorem decode195 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 195 := by
  have native : instructions[195]! = #[147, 95, 8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 3])

private theorem decode196 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 196 := by
  have native : instructions[196]! = #[35, 5, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90523#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 5, 249, 1])

private theorem decode197 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 197 := by
  have native : instructions[197]! = #[147, 95, 136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 2])

private theorem decode198 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 198 := by
  have native : instructions[198]! = #[163, 5, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f905a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 5, 249, 1])

private theorem decode199 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 199 := by
  have native : instructions[199]! = #[147, 95, 8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 2])

private theorem decode200 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 200 := by
  have native : instructions[200]! = #[35, 6, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90623#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 6, 249, 1])

private theorem decode201 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 201 := by
  have native : instructions[201]! = #[147, 95, 136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 1])

private theorem decode202 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 202 := by
  have native : instructions[202]! = #[163, 6, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f906a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 6, 249, 1])

private theorem decode203 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 203 := by
  have native : instructions[203]! = #[147, 95, 8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 1])

private theorem decode204 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 204 := by
  have native : instructions[204]! = #[35, 7, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90723#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 7, 249, 1])

private theorem decode205 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 205 := by
  have native : instructions[205]! = #[147, 95, 136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 0])

private theorem decode206 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 206 := by
  have native : instructions[206]! = #[163, 7, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f907a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 7, 249, 1])

private theorem decode207 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 207 := by
  have native : instructions[207]! = #[147, 95, 8, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x85f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 0])

def Wrapper12Indexes : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]

theorem Wrapper12Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper12Indexes) : Certificate m i := by
  simp only [Wrapper12Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode192 m profile
  · exact decode193 m profile
  · exact decode194 m profile
  · exact decode195 m profile
  · exact decode196 m profile
  · exact decode197 m profile
  · exact decode198 m profile
  · exact decode199 m profile
  · exact decode200 m profile
  · exact decode201 m profile
  · exact decode202 m profile
  · exact decode203 m profile
  · exact decode204 m profile
  · exact decode205 m profile
  · exact decode206 m profile
  · exact decode207 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PublicKey.RISCV64
