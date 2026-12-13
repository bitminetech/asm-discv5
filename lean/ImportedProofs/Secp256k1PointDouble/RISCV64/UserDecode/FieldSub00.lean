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

private theorem FieldSub00At0 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 0 := by
  have native : instructions[0]! = #[131, 178, 5, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5b283#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 178, 5, 0])

private theorem FieldSub00At1 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 1 := by
  have native : instructions[1]! = #[131, 62, 6, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x63e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 6, 0])

private theorem FieldSub00At2 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 2 := by
  have native : instructions[2]! = #[51, 191, 210, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d2bf33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 191, 210, 1])

private theorem FieldSub00At3 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 3 := by
  have native : instructions[3]! = #[179, 130, 210, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d282b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 130, 210, 65])

private theorem FieldSub00At4 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 4 := by
  have native : instructions[4]! = #[3, 179, 133, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x85b303#32) in m under profile as aesInstruction
    agrees (decodeChunk #[3, 179, 133, 0])

private theorem FieldSub00At5 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 5 := by
  have native : instructions[5]! = #[131, 62, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x863e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 134, 0])

private theorem FieldSub00At6 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 6 := by
  have native : instructions[6]! = #[179, 63, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d33fb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 63, 211, 1])

private theorem FieldSub00At7 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 7 := by
  have native : instructions[7]! = #[51, 3, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d30333#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 3, 211, 65])

private theorem FieldSub00At8 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 8 := by
  have native : instructions[8]! = #[51, 55, 227, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e33733#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 55, 227, 1])

private theorem FieldSub00At9 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 9 := by
  have native : instructions[9]! = #[51, 3, 227, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e30333#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 3, 227, 65])

private theorem FieldSub00At10 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 10 := by
  have native : instructions[10]! = #[51, 239, 239, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xefef33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 239, 239, 0])

private theorem FieldSub00At11 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 11 := by
  have native : instructions[11]! = #[131, 179, 5, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x105b383#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 179, 5, 1])

private theorem FieldSub00At12 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 12 := by
  have native : instructions[12]! = #[131, 62, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1063e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 6, 1])

private theorem FieldSub00At13 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 13 := by
  have native : instructions[13]! = #[179, 191, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3bfb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 191, 211, 1])

private theorem FieldSub00At14 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 14 := by
  have native : instructions[14]! = #[179, 131, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d383b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 131, 211, 65])

private theorem FieldSub00At15 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 15 := by
  have native : instructions[15]! = #[51, 183, 227, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e3b733#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 183, 227, 1])

def FieldSub00Indexes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem FieldSub00Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldSub00Indexes) : Certificate m i := by
  simp only [FieldSub00Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldSub00At0 m profile
  · exact FieldSub00At1 m profile
  · exact FieldSub00At2 m profile
  · exact FieldSub00At3 m profile
  · exact FieldSub00At4 m profile
  · exact FieldSub00At5 m profile
  · exact FieldSub00At6 m profile
  · exact FieldSub00At7 m profile
  · exact FieldSub00At8 m profile
  · exact FieldSub00At9 m profile
  · exact FieldSub00At10 m profile
  · exact FieldSub00At11 m profile
  · exact FieldSub00At12 m profile
  · exact FieldSub00At13 m profile
  · exact FieldSub00At14 m profile
  · exact FieldSub00At15 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
