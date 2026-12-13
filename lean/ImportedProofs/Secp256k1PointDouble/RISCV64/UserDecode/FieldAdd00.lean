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

private theorem FieldAdd00At0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : instructions[0]! = #[131, 178, 5, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5b283#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 178, 5, 0])

private theorem FieldAdd00At1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : instructions[1]! = #[131, 62, 6, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x63e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 6, 0])

private theorem FieldAdd00At2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : instructions[2]! = #[246, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92f6#16) in m under profile as aesInstruction
    agrees (decodeChunk #[246, 146])

private theorem FieldAdd00At3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : instructions[3]! = #[51, 191, 210, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d2bf33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 191, 210, 1])

private theorem FieldAdd00At4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : instructions[4]! = #[3, 179, 133, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x85b303#32) in m under profile as aesInstruction
    agrees (decodeChunk #[3, 179, 133, 0])

private theorem FieldAdd00At5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : instructions[5]! = #[131, 62, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x863e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 134, 0])

private theorem FieldAdd00At6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : instructions[6]! = #[118, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9376#16) in m under profile as aesInstruction
    agrees (decodeChunk #[118, 147])

private theorem FieldAdd00At7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : instructions[7]! = #[179, 63, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d33fb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 63, 211, 1])

private theorem FieldAdd00At8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : instructions[8]! = #[122, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x937a#16) in m under profile as aesInstruction
    agrees (decodeChunk #[122, 147])

private theorem FieldAdd00At9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : instructions[9]! = #[51, 63, 227, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e33f33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 63, 227, 1])

private theorem FieldAdd00At10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : instructions[10]! = #[51, 111, 255, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1ff6f33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 111, 255, 1])

private theorem FieldAdd00At11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : instructions[11]! = #[131, 179, 5, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x105b383#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 179, 5, 1])

private theorem FieldAdd00At12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : instructions[12]! = #[131, 62, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1063e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 6, 1])

private theorem FieldAdd00At13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : instructions[13]! = #[246, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93f6#16) in m under profile as aesInstruction
    agrees (decodeChunk #[246, 147])

private theorem FieldAdd00At14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 14 := by
  have native : instructions[14]! = #[179, 191, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3bfb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 191, 211, 1])

private theorem FieldAdd00At15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 15 := by
  have native : instructions[15]! = #[250, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93fa#16) in m under profile as aesInstruction
    agrees (decodeChunk #[250, 147])

def FieldAdd00Indexes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem FieldAdd00Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldAdd00Indexes) : Certificate m i := by
  simp only [FieldAdd00Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldAdd00At0 m profile
  · exact FieldAdd00At1 m profile
  · exact FieldAdd00At2 m profile
  · exact FieldAdd00At3 m profile
  · exact FieldAdd00At4 m profile
  · exact FieldAdd00At5 m profile
  · exact FieldAdd00At6 m profile
  · exact FieldAdd00At7 m profile
  · exact FieldAdd00At8 m profile
  · exact FieldAdd00At9 m profile
  · exact FieldAdd00At10 m profile
  · exact FieldAdd00At11 m profile
  · exact FieldAdd00At12 m profile
  · exact FieldAdd00At13 m profile
  · exact FieldAdd00At14 m profile
  · exact FieldAdd00At15 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
