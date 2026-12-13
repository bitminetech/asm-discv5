import Models.ModularSubImage
import Models.RISCV64SailDecodeAES
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.P256.ModSub.RISCV64 (instructions)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt aesInstruction decodeChunk instructions

private theorem FieldSub02At32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : instructions[32]! = #[118, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9376#16) in m under profile as aesInstruction
    agrees (decodeChunk #[118, 147])

private theorem FieldSub02At33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : instructions[33]! = #[51, 55, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d33733#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 55, 211, 1])

private theorem FieldSub02At34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : instructions[34]! = #[126, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x937e#16) in m under profile as aesInstruction
    agrees (decodeChunk #[126, 147])

private theorem FieldSub02At35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : instructions[35]! = #[179, 55, 243, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f337b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 55, 243, 1])

private theorem FieldSub02At36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 36 := by
  have native : instructions[36]! = #[179, 111, 247, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf76fb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 111, 247, 0])

private theorem FieldSub02At37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 37 := by
  have native : instructions[37]! = #[131, 190, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x106be83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 190, 6, 1])

private theorem FieldSub02At38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : instructions[38]! = #[179, 254, 238, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1eefeb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 254, 238, 1])

private theorem FieldSub02At39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : instructions[39]! = #[246, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93f6#16) in m under profile as aesInstruction
    agrees (decodeChunk #[246, 147])

private theorem FieldSub02At40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : instructions[40]! = #[51, 183, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3b733#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 183, 211, 1])

private theorem FieldSub02At41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : instructions[41]! = #[254, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93fe#16) in m under profile as aesInstruction
    agrees (decodeChunk #[254, 147])

private theorem FieldSub02At42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : instructions[42]! = #[179, 183, 243, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f3b7b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 183, 243, 1])

private theorem FieldSub02At43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : instructions[43]! = #[179, 111, 247, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf76fb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 111, 247, 0])

private theorem FieldSub02At44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : instructions[44]! = #[131, 190, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x186be83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 190, 134, 1])

private theorem FieldSub02At45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : instructions[45]! = #[179, 254, 238, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1eefeb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 254, 238, 1])

private theorem FieldSub02At46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : instructions[46]! = #[118, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e76#16) in m under profile as aesInstruction
    agrees (decodeChunk #[118, 158])

private theorem FieldSub02At47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : instructions[47]! = #[126, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e7e#16) in m under profile as aesInstruction
    agrees (decodeChunk #[126, 158])

def FieldSub02Indexes : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem FieldSub02Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldSub02Indexes) : Certificate m i := by
  simp only [FieldSub02Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldSub02At32 m profile
  · exact FieldSub02At33 m profile
  · exact FieldSub02At34 m profile
  · exact FieldSub02At35 m profile
  · exact FieldSub02At36 m profile
  · exact FieldSub02At37 m profile
  · exact FieldSub02At38 m profile
  · exact FieldSub02At39 m profile
  · exact FieldSub02At40 m profile
  · exact FieldSub02At41 m profile
  · exact FieldSub02At42 m profile
  · exact FieldSub02At43 m profile
  · exact FieldSub02At44 m profile
  · exact FieldSub02At45 m profile
  · exact FieldSub02At46 m profile
  · exact FieldSub02At47 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
