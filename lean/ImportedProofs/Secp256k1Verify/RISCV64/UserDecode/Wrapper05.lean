import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode120 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 120 := by
  have native : instructions[120]! = #[179, 179, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x67b3b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 179, 103, 0])

private theorem decode121 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 121 := by
  have native : instructions[121]! = #[51, 142, 103, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40678e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 142, 103, 64])

private theorem decode122 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 122 := by
  have native : instructions[122]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode123 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 123 := by
  have native : instructions[123]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode124 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 124 := by
  have native : instructions[124]! = #[3, 179, 12, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10cb303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 179, 12, 1])

private theorem decode125 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 125 := by
  have native : instructions[125]! = #[179, 51, 104, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6833b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 51, 104, 0])

private theorem decode126 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 126 := by
  have native : instructions[126]! = #[51, 14, 104, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40680e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 104, 64])

private theorem decode127 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 127 := by
  have native : instructions[127]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 128 := by
  have native : instructions[128]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 129 := by
  have native : instructions[129]! = #[3, 179, 140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18cb303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 179, 140, 1])

private theorem decode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 130 := by
  have native : instructions[130]! = #[179, 179, 104, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x68b3b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 179, 104, 0])

private theorem decode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 131 := by
  have native : instructions[131]! = #[51, 142, 104, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40688e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 142, 104, 64])

private theorem decode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 132 := by
  have native : instructions[132]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : instructions[133]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 134 := by
  have native : instructions[134]! = #[99, 142, 2, 82] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x52028e63#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 142, 2, 82])

private theorem decode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 135 := by
  have native : instructions[135]! = #[35, 48, 225, 34] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x22e13023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 225, 34])

private theorem decode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 136 := by
  have native : instructions[136]! = #[35, 52, 241, 34] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x22f13423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 241, 34])

private theorem decode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 137 := by
  have native : instructions[137]! = #[35, 56, 1, 35] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x23013823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 1, 35])

private theorem decode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 138 := by
  have native : instructions[138]! = #[35, 60, 17, 35] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x23113c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 17, 35])

private theorem decode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 139 := by
  have native : instructions[139]! = #[131, 200, 9, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x209c883#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 200, 9, 2])

private theorem decode140 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 140 := by
  have native : instructions[140]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 141 := by
  have native : instructions[141]! = #[131, 207, 25, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x219cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 25, 2])

private theorem decode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 142 := by
  have native : instructions[142]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 143 := by
  have native : instructions[143]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

def Wrapper05Indexes : List Nat := [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]

theorem Wrapper05Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper05Indexes) : Certificate m i := by
  simp only [Wrapper05Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode120 m profile
  · exact decode121 m profile
  · exact decode122 m profile
  · exact decode123 m profile
  · exact decode124 m profile
  · exact decode125 m profile
  · exact decode126 m profile
  · exact decode127 m profile
  · exact decode128 m profile
  · exact decode129 m profile
  · exact decode130 m profile
  · exact decode131 m profile
  · exact decode132 m profile
  · exact decode133 m profile
  · exact decode134 m profile
  · exact decode135 m profile
  · exact decode136 m profile
  · exact decode137 m profile
  · exact decode138 m profile
  · exact decode139 m profile
  · exact decode140 m profile
  · exact decode141 m profile
  · exact decode142 m profile
  · exact decode143 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
