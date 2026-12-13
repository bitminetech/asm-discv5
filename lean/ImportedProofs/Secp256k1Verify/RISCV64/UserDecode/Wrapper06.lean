import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 144 := by
  have native : instructions[144]! = #[131, 207, 41, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x229cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 41, 2])

private theorem decode145 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 145 := by
  have native : instructions[145]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode146 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 146 := by
  have native : instructions[146]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode147 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 147 := by
  have native : instructions[147]! = #[131, 207, 57, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x239cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 57, 2])

private theorem decode148 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 148 := by
  have native : instructions[148]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode149 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 149 := by
  have native : instructions[149]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode150 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 150 := by
  have native : instructions[150]! = #[131, 207, 73, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x249cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 73, 2])

private theorem decode151 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 151 := by
  have native : instructions[151]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode152 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 152 := by
  have native : instructions[152]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode153 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 153 := by
  have native : instructions[153]! = #[131, 207, 89, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x259cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 89, 2])

private theorem decode154 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 154 := by
  have native : instructions[154]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode155 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 155 := by
  have native : instructions[155]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode156 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 156 := by
  have native : instructions[156]! = #[131, 207, 105, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x269cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 105, 2])

private theorem decode157 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 157 := by
  have native : instructions[157]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode158 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 158 := by
  have native : instructions[158]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode159 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 159 := by
  have native : instructions[159]! = #[131, 207, 121, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x279cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 121, 2])

private theorem decode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 160 := by
  have native : instructions[160]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 161 := by
  have native : instructions[161]! = #[3, 200, 137, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x289c803#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 200, 137, 2])

private theorem decode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 162 := by
  have native : instructions[162]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 163 := by
  have native : instructions[163]! = #[131, 207, 153, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x299cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 153, 2])

private theorem decode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 164 := by
  have native : instructions[164]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 165 := by
  have native : instructions[165]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 166 := by
  have native : instructions[166]! = #[131, 207, 169, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2a9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 169, 2])

private theorem decode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 167 := by
  have native : instructions[167]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

def Wrapper06Indexes : List Nat := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167]

theorem Wrapper06Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper06Indexes) : Certificate m i := by
  simp only [Wrapper06Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode144 m profile
  · exact decode145 m profile
  · exact decode146 m profile
  · exact decode147 m profile
  · exact decode148 m profile
  · exact decode149 m profile
  · exact decode150 m profile
  · exact decode151 m profile
  · exact decode152 m profile
  · exact decode153 m profile
  · exact decode154 m profile
  · exact decode155 m profile
  · exact decode156 m profile
  · exact decode157 m profile
  · exact decode158 m profile
  · exact decode159 m profile
  · exact decode160 m profile
  · exact decode161 m profile
  · exact decode162 m profile
  · exact decode163 m profile
  · exact decode164 m profile
  · exact decode165 m profile
  · exact decode166 m profile
  · exact decode167 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
