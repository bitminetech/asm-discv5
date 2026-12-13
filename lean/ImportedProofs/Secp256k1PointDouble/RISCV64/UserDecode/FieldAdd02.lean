import Models.ModularAddImage
import Models.RISCV64SailDecodeAES
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.P256.ModAdd.RISCV64 (instructions)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt aesInstruction decodeChunk instructions

private theorem FieldAdd02At32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : instructions[32]! = #[179, 135, 247, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41f787b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 135, 247, 65])

private theorem FieldAdd02At33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : instructions[33]! = #[179, 239, 197, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc5efb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 239, 197, 0])

private theorem FieldAdd02At34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : instructions[34]! = #[131, 190, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x106be83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 190, 6, 1])

private theorem FieldAdd02At35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : instructions[35]! = #[179, 181, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3b5b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 181, 211, 1])

private theorem FieldAdd02At36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 36 := by
  have native : instructions[36]! = #[51, 136, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d38833#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 136, 211, 65])

private theorem FieldAdd02At37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 37 := by
  have native : instructions[37]! = #[51, 54, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f83633#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 54, 248, 1])

private theorem FieldAdd02At38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : instructions[38]! = #[51, 8, 248, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41f80833#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 8, 248, 65])

private theorem FieldAdd02At39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : instructions[39]! = #[179, 239, 197, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc5efb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 239, 197, 0])

private theorem FieldAdd02At40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : instructions[40]! = #[131, 190, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x186be83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 190, 134, 1])

private theorem FieldAdd02At41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : instructions[41]! = #[179, 53, 222, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1de35b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 53, 222, 1])

private theorem FieldAdd02At42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : instructions[42]! = #[179, 8, 222, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41de08b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 8, 222, 65])

private theorem FieldAdd02At43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : instructions[43]! = #[51, 182, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8b633#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 182, 248, 1])

private theorem FieldAdd02At44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : instructions[44]! = #[179, 136, 248, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41f888b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 136, 248, 65])

private theorem FieldAdd02At45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : instructions[45]! = #[179, 239, 197, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc5efb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 239, 197, 0])

private theorem FieldAdd02At46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : instructions[46]! = #[179, 53, 255, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1ff35b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 53, 255, 1])

private theorem FieldAdd02At47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : instructions[47]! = #[253, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x15fd#16) in m under profile as aesInstruction
    agrees (decodeChunk #[253, 21])

def FieldAdd02Indexes : List Nat := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

theorem FieldAdd02Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldAdd02Indexes) : Certificate m i := by
  simp only [FieldAdd02Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldAdd02At32 m profile
  · exact FieldAdd02At33 m profile
  · exact FieldAdd02At34 m profile
  · exact FieldAdd02At35 m profile
  · exact FieldAdd02At36 m profile
  · exact FieldAdd02At37 m profile
  · exact FieldAdd02At38 m profile
  · exact FieldAdd02At39 m profile
  · exact FieldAdd02At40 m profile
  · exact FieldAdd02At41 m profile
  · exact FieldAdd02At42 m profile
  · exact FieldAdd02At43 m profile
  · exact FieldAdd02At44 m profile
  · exact FieldAdd02At45 m profile
  · exact FieldAdd02At46 m profile
  · exact FieldAdd02At47 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
