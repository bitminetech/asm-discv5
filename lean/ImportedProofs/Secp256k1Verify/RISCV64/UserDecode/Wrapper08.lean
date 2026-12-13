import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode192 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 192 := by
  have native : instructions[192]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode193 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 193 := by
  have native : instructions[193]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode194 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 194 := by
  have native : instructions[194]! = #[131, 207, 73, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x349cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 73, 3])

private theorem decode195 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 195 := by
  have native : instructions[195]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode196 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 196 := by
  have native : instructions[196]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode197 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 197 := by
  have native : instructions[197]! = #[131, 207, 89, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x359cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 89, 3])

private theorem decode198 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 198 := by
  have native : instructions[198]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode199 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 199 := by
  have native : instructions[199]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode200 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 200 := by
  have native : instructions[200]! = #[131, 207, 105, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x369cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 105, 3])

private theorem decode201 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 201 := by
  have native : instructions[201]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode202 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 202 := by
  have native : instructions[202]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode203 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 203 := by
  have native : instructions[203]! = #[131, 207, 121, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x379cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 121, 3])

private theorem decode204 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 204 := by
  have native : instructions[204]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode205 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 205 := by
  have native : instructions[205]! = #[3, 199, 137, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x389c703#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 199, 137, 3])

private theorem decode206 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 206 := by
  have native : instructions[206]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode207 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 207 := by
  have native : instructions[207]! = #[131, 207, 153, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x399cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 153, 3])

private theorem decode208 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 208 := by
  have native : instructions[208]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode209 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 209 := by
  have native : instructions[209]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode210 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 210 := by
  have native : instructions[210]! = #[131, 207, 169, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3a9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 169, 3])

private theorem decode211 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 211 := by
  have native : instructions[211]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode212 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 212 := by
  have native : instructions[212]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode213 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 213 := by
  have native : instructions[213]! = #[131, 207, 185, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3b9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 185, 3])

private theorem decode214 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 214 := by
  have native : instructions[214]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode215 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 215 := by
  have native : instructions[215]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

def Wrapper08Indexes : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215]

theorem Wrapper08Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper08Indexes) : Certificate m i := by
  simp only [Wrapper08Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode208 m profile
  · exact decode209 m profile
  · exact decode210 m profile
  · exact decode211 m profile
  · exact decode212 m profile
  · exact decode213 m profile
  · exact decode214 m profile
  · exact decode215 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
