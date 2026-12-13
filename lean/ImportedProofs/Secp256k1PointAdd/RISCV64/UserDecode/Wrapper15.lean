import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode240 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 240 := by
  have native : instructions[240]! = #[154, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x629a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[154, 98])

private theorem decode241 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 241 := by
  have native : instructions[241]! = #[35, 176, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x254b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 84, 2])

private theorem decode242 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 242 := by
  have native : instructions[242]! = #[186, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62ba#16) in m under profile as callerInstruction
    agrees (decodeChunk #[186, 98])

private theorem decode243 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 243 := by
  have native : instructions[243]! = #[35, 180, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x254b423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 180, 84, 2])

private theorem decode244 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 244 := by
  have native : instructions[244]! = #[218, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62da#16) in m under profile as callerInstruction
    agrees (decodeChunk #[218, 98])

private theorem decode245 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 245 := by
  have native : instructions[245]! = #[35, 184, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x254b823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 184, 84, 2])

private theorem decode246 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 246 := by
  have native : instructions[246]! = #[250, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62fa#16) in m under profile as callerInstruction
    agrees (decodeChunk #[250, 98])

private theorem decode247 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 247 := by
  have native : instructions[247]! = #[35, 188, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x254bc23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 188, 84, 2])

private theorem decode248 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 248 := by
  have native : instructions[248]! = #[154, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x729a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[154, 114])

private theorem decode249 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 249 := by
  have native : instructions[249]! = #[35, 176, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x454b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 84, 4])

private theorem decode250 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 250 := by
  have native : instructions[250]! = #[186, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72ba#16) in m under profile as callerInstruction
    agrees (decodeChunk #[186, 114])

private theorem decode251 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 251 := by
  have native : instructions[251]! = #[35, 180, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x454b423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 180, 84, 4])

private theorem decode252 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 252 := by
  have native : instructions[252]! = #[218, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72da#16) in m under profile as callerInstruction
    agrees (decodeChunk #[218, 114])

private theorem decode253 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 253 := by
  have native : instructions[253]! = #[35, 184, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x454b823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 184, 84, 4])

private theorem decode254 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 254 := by
  have native : instructions[254]! = #[250, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72fa#16) in m under profile as callerInstruction
    agrees (decodeChunk #[250, 114])

private theorem decode255 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 255 := by
  have native : instructions[255]! = #[35, 188, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x454bc23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 188, 84, 4])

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

end Discv5.Imported.Secp256k1PointAdd.RISCV64
