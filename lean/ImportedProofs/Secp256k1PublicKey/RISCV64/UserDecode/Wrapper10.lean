import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 160 := by
  have native : instructions[160]! = #[131, 50, 3, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x4033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 4])

private theorem decode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 161 := by
  have native : instructions[161]! = #[150, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 252])

private theorem decode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 162 := by
  have native : instructions[162]! = #[8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x108#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 1])

private theorem decode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 163 := by
  have native : instructions[163]! = #[138, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[138, 133])

private theorem decode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 164 := by
  have native : instructions[164]! = #[16, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1010#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 16])

private theorem decode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 165 := by
  have native : instructions[165]! = #[239, 16, 208, 87] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x57d010ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 16, 208, 87])

private theorem decode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 166 := by
  have native : instructions[166]! = #[136, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 17])

private theorem decode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 167 := by
  have native : instructions[167]! = #[12, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x10c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 1])

private theorem decode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 168 := by
  have native : instructions[168]! = #[239, 32, 64, 54] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x364020ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 32, 64, 54])

private theorem decode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 169 := by
  have native : instructions[169]! = #[146, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6292#16) in m under profile as callerInstruction
    agrees (decodeChunk #[146, 98])

private theorem decode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 170 := by
  have native : instructions[170]! = #[147, 242, 18, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x12f293#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 242, 18, 0])

private theorem decode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 171 := by
  have native : instructions[171]! = #[147, 226, 34, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x22e293#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 226, 34, 0])

private theorem decode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 172 := by
  have native : instructions[172]! = #[35, 0, 89, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x590023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 0, 89, 0])

private theorem decode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 173 := by
  have native : instructions[173]! = #[14, 119] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x770e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[14, 119])

private theorem decode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 174 := by
  have native : instructions[174]! = #[174, 119] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x77ae#16) in m under profile as callerInstruction
    agrees (decodeChunk #[174, 119])

private theorem decode175 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 175 := by
  have native : instructions[175]! = #[78, 120] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x784e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[78, 120])

def Wrapper10Indexes : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]

theorem Wrapper10Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper10Indexes) : Certificate m i := by
  simp only [Wrapper10Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode160 m profile
  · exact decode161 m profile
  · exact decode162 m profile
  · exact decode163 m profile
  · exact decode164 m profile
  · exact decode165 m profile
  · exact decode166 m profile
  · exact decode167 m profile
  · exact decode168 m profile
  · exact decode169 m profile
  · exact decode170 m profile
  · exact decode171 m profile
  · exact decode172 m profile
  · exact decode173 m profile
  · exact decode174 m profile
  · exact decode175 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PublicKey.RISCV64
