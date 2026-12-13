import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 168 := by
  have native : instructions[168]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 169 := by
  have native : instructions[169]! = #[131, 207, 185, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2b9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 185, 2])

private theorem decode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 170 := by
  have native : instructions[170]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 171 := by
  have native : instructions[171]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 172 := by
  have native : instructions[172]! = #[131, 207, 201, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2c9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 201, 2])

private theorem decode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 173 := by
  have native : instructions[173]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 174 := by
  have native : instructions[174]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode175 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 175 := by
  have native : instructions[175]! = #[131, 207, 217, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2d9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 217, 2])

private theorem decode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 176 := by
  have native : instructions[176]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 177 := by
  have native : instructions[177]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 178 := by
  have native : instructions[178]! = #[131, 207, 233, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2e9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 233, 2])

private theorem decode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 179 := by
  have native : instructions[179]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode180 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 180 := by
  have native : instructions[180]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode181 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 181 := by
  have native : instructions[181]! = #[131, 207, 249, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2f9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 249, 2])

private theorem decode182 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 182 := by
  have native : instructions[182]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode183 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 183 := by
  have native : instructions[183]! = #[131, 199, 9, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x309c783#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 199, 9, 3])

private theorem decode184 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 184 := by
  have native : instructions[184]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode185 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 185 := by
  have native : instructions[185]! = #[131, 207, 25, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x319cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 25, 3])

private theorem decode186 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 186 := by
  have native : instructions[186]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode187 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 187 := by
  have native : instructions[187]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode188 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 188 := by
  have native : instructions[188]! = #[131, 207, 41, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x329cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 41, 3])

private theorem decode189 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 189 := by
  have native : instructions[189]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode190 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 190 := by
  have native : instructions[190]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode191 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 191 := by
  have native : instructions[191]! = #[131, 207, 57, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x339cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 57, 3])

def Wrapper07Indexes : List Nat := [168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]

theorem Wrapper07Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper07Indexes) : Certificate m i := by
  simp only [Wrapper07Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode168 m profile
  · exact decode169 m profile
  · exact decode170 m profile
  · exact decode171 m profile
  · exact decode172 m profile
  · exact decode173 m profile
  · exact decode174 m profile
  · exact decode175 m profile
  · exact decode176 m profile
  · exact decode177 m profile
  · exact decode178 m profile
  · exact decode179 m profile
  · exact decode180 m profile
  · exact decode181 m profile
  · exact decode182 m profile
  · exact decode183 m profile
  · exact decode184 m profile
  · exact decode185 m profile
  · exact decode186 m profile
  · exact decode187 m profile
  · exact decode188 m profile
  · exact decode189 m profile
  · exact decode190 m profile
  · exact decode191 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
