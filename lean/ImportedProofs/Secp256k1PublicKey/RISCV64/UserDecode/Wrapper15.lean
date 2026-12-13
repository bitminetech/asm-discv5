import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode240 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 240 := by
  have native : instructions[240]! = #[35, 0, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 0, 249, 3])

private theorem decode241 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 241 := by
  have native : instructions[241]! = #[1, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
    agrees (decodeChunk #[1, 69])

private theorem decode242 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 242 := by
  have native : instructions[242]! = #[146, 112] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7092#16) in m under profile as callerInstruction
    agrees (decodeChunk #[146, 112])

private theorem decode243 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 243 := by
  have native : instructions[243]! = #[50, 116] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7432#16) in m under profile as callerInstruction
    agrees (decodeChunk #[50, 116])

private theorem decode244 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 244 := by
  have native : instructions[244]! = #[210, 116] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x74d2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[210, 116])

private theorem decode245 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 245 := by
  have native : instructions[245]! = #[114, 121] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7972#16) in m under profile as callerInstruction
    agrees (decodeChunk #[114, 121])

private theorem decode246 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 246 := by
  have native : instructions[246]! = #[150, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6996#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 105])

private theorem decode247 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 247 := by
  have native : instructions[247]! = #[54, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6a36#16) in m under profile as callerInstruction
    agrees (decodeChunk #[54, 106])

private theorem decode248 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 248 := by
  have native : instructions[248]! = #[214, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6ad6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 106])

private theorem decode249 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 249 := by
  have native : instructions[249]! = #[118, 107] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6b76#16) in m under profile as callerInstruction
    agrees (decodeChunk #[118, 107])

private theorem decode250 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 250 := by
  have native : instructions[250]! = #[150, 123] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7b96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 123])

private theorem decode251 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 251 := by
  have native : instructions[251]! = #[54, 124] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7c36#16) in m under profile as callerInstruction
    agrees (decodeChunk #[54, 124])

private theorem decode252 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 252 := by
  have native : instructions[252]! = #[214, 124] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7cd6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 124])

private theorem decode253 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 253 := by
  have native : instructions[253]! = #[118, 125] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7d76#16) in m under profile as callerInstruction
    agrees (decodeChunk #[118, 125])

private theorem decode254 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 254 := by
  have native : instructions[254]! = #[154, 109] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6d9a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[154, 109])

private theorem decode255 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 255 := by
  have native : instructions[255]! = #[89, 97] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6159#16) in m under profile as callerInstruction
    agrees (decodeChunk #[89, 97])

def Wrapper15Indexes : List Nat := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]

theorem Wrapper15Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper15Indexes) : Certificate m i := by
  simp only [Wrapper15Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode240 m profile
  · exact decode241 m profile
  · exact decode242 m profile
  · exact decode243 m profile
  · exact decode244 m profile
  · exact decode245 m profile
  · exact decode246 m profile
  · exact decode247 m profile
  · exact decode248 m profile
  · exact decode249 m profile
  · exact decode250 m profile
  · exact decode251 m profile
  · exact decode252 m profile
  · exact decode253 m profile
  · exact decode254 m profile
  · exact decode255 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PublicKey.RISCV64
