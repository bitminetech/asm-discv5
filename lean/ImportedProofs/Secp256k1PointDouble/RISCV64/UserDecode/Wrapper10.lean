import ImportedProofs.Secp256k1PointDouble.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 160 := by
  have native : instructions[160]! = #[114, 121] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7972#16) in m under profile as callerInstruction
    agrees (decodeChunk #[114, 121])

private theorem decode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 161 := by
  have native : instructions[161]! = #[150, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6996#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 105])

private theorem decode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 162 := by
  have native : instructions[162]! = #[54, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6a36#16) in m under profile as callerInstruction
    agrees (decodeChunk #[54, 106])

private theorem decode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 163 := by
  have native : instructions[163]! = #[214, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6ad6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 106])

private theorem decode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 164 := by
  have native : instructions[164]! = #[118, 107] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6b76#16) in m under profile as callerInstruction
    agrees (decodeChunk #[118, 107])

private theorem decode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 165 := by
  have native : instructions[165]! = #[150, 123] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7b96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 123])

private theorem decode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 166 := by
  have native : instructions[166]! = #[54, 124] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7c36#16) in m under profile as callerInstruction
    agrees (decodeChunk #[54, 124])

private theorem decode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 167 := by
  have native : instructions[167]! = #[214, 124] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7cd6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 124])

private theorem decode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 168 := by
  have native : instructions[168]! = #[118, 125] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7d76#16) in m under profile as callerInstruction
    agrees (decodeChunk #[118, 125])

private theorem decode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 169 := by
  have native : instructions[169]! = #[154, 109] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6d9a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[154, 109])

private theorem decode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 170 := by
  have native : instructions[170]! = #[89, 97] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6159#16) in m under profile as callerInstruction
    agrees (decodeChunk #[89, 97])

private theorem decode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 171 := by
  have native : instructions[171]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decodeChunk #[130, 128])

def Wrapper10Indexes : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171]

theorem Wrapper10Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper10Indexes) : Certificate m i := by
  simp only [Wrapper10Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
