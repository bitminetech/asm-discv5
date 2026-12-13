import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 24 := by
  have native : instructions[24]! = #[129, 74] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4a81#16) in m under profile as callerInstruction
    agrees (decodeChunk #[129, 74])

private theorem decode25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 25 := by
  have native : instructions[25]! = #[131, 200, 9, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9c883#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 200, 9, 0])

private theorem decode26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 26 := by
  have native : instructions[26]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 27 := by
  have native : instructions[27]! = #[131, 207, 25, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x19cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 25, 0])

private theorem decode28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 28 := by
  have native : instructions[28]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 29 := by
  have native : instructions[29]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 30 := by
  have native : instructions[30]! = #[131, 207, 41, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 41, 0])

private theorem decode31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 31 := by
  have native : instructions[31]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : instructions[32]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : instructions[33]! = #[131, 207, 57, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 57, 0])

private theorem decode34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : instructions[34]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : instructions[35]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 36 := by
  have native : instructions[36]! = #[131, 207, 73, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x49cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 73, 0])

private theorem decode37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 37 := by
  have native : instructions[37]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : instructions[38]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : instructions[39]! = #[131, 207, 89, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x59cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 89, 0])

private theorem decode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : instructions[40]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : instructions[41]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : instructions[42]! = #[131, 207, 105, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x69cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 105, 0])

private theorem decode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : instructions[43]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : instructions[44]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : instructions[45]! = #[131, 207, 121, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x79cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 121, 0])

private theorem decode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : instructions[46]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : instructions[47]! = #[3, 200, 137, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x89c803#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 200, 137, 0])

def Wrapper01Indexes : List Nat := [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem Wrapper01Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper01Indexes) : Certificate m i := by
  simp only [Wrapper01Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode24 m profile
  · exact decode25 m profile
  · exact decode26 m profile
  · exact decode27 m profile
  · exact decode28 m profile
  · exact decode29 m profile
  · exact decode30 m profile
  · exact decode31 m profile
  · exact decode32 m profile
  · exact decode33 m profile
  · exact decode34 m profile
  · exact decode35 m profile
  · exact decode36 m profile
  · exact decode37 m profile
  · exact decode38 m profile
  · exact decode39 m profile
  · exact decode40 m profile
  · exact decode41 m profile
  · exact decode42 m profile
  · exact decode43 m profile
  · exact decode44 m profile
  · exact decode45 m profile
  · exact decode46 m profile
  · exact decode47 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
