import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode312 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 312 := by
  have native : instructions[312]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode313 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 313 := by
  have native : instructions[313]! = #[131, 79, 89, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1594f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 89, 1])

private theorem decode314 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 314 := by
  have native : instructions[314]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode315 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 315 := by
  have native : instructions[315]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode316 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 316 := by
  have native : instructions[316]! = #[131, 79, 105, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1694f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 105, 1])

private theorem decode317 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 317 := by
  have native : instructions[317]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode318 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 318 := by
  have native : instructions[318]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode319 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 319 := by
  have native : instructions[319]! = #[131, 79, 121, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1794f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 121, 1])

private theorem decode320 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 320 := by
  have native : instructions[320]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode321 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 321 := by
  have native : instructions[321]! = #[3, 71, 137, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1894703#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 71, 137, 1])

private theorem decode322 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 322 := by
  have native : instructions[322]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode323 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 323 := by
  have native : instructions[323]! = #[131, 79, 153, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1994f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 153, 1])

private theorem decode324 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 324 := by
  have native : instructions[324]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode325 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 325 := by
  have native : instructions[325]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode326 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 326 := by
  have native : instructions[326]! = #[131, 79, 169, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1a94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 169, 1])

private theorem decode327 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 327 := by
  have native : instructions[327]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode328 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 328 := by
  have native : instructions[328]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode329 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 329 := by
  have native : instructions[329]! = #[131, 79, 185, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1b94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 185, 1])

private theorem decode330 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 330 := by
  have native : instructions[330]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode331 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 331 := by
  have native : instructions[331]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode332 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 332 := by
  have native : instructions[332]! = #[131, 79, 201, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 201, 1])

private theorem decode333 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 333 := by
  have native : instructions[333]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode334 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 334 := by
  have native : instructions[334]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode335 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 335 := by
  have native : instructions[335]! = #[131, 79, 217, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 217, 1])

def Wrapper13Indexes : List Nat := [312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335]

theorem Wrapper13Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper13Indexes) : Certificate m i := by
  simp only [Wrapper13Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode312 m profile
  · exact decode313 m profile
  · exact decode314 m profile
  · exact decode315 m profile
  · exact decode316 m profile
  · exact decode317 m profile
  · exact decode318 m profile
  · exact decode319 m profile
  · exact decode320 m profile
  · exact decode321 m profile
  · exact decode322 m profile
  · exact decode323 m profile
  · exact decode324 m profile
  · exact decode325 m profile
  · exact decode326 m profile
  · exact decode327 m profile
  · exact decode328 m profile
  · exact decode329 m profile
  · exact decode330 m profile
  · exact decode331 m profile
  · exact decode332 m profile
  · exact decode333 m profile
  · exact decode334 m profile
  · exact decode335 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
