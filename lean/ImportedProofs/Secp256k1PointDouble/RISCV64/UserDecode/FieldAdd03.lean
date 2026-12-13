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

private theorem FieldAdd03At48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : instructions[48]! = #[51, 70, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x574633#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 70, 87, 0])

private theorem FieldAdd03At49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : instructions[49]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as aesInstruction
    agrees (decodeChunk #[109, 142])

private theorem FieldAdd03At50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : instructions[50]! = #[179, 194, 194, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc2c2b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 194, 194, 0])

private theorem FieldAdd03At51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : instructions[51]! = #[51, 198, 103, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x67c633#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 198, 103, 0])

private theorem FieldAdd03At52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : instructions[52]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as aesInstruction
    agrees (decodeChunk #[109, 142])

private theorem FieldAdd03At53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : instructions[53]! = #[51, 67, 195, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc34333#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 67, 195, 0])

private theorem FieldAdd03At54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : instructions[54]! = #[51, 70, 120, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x784633#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 70, 120, 0])

private theorem FieldAdd03At55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : instructions[55]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as aesInstruction
    agrees (decodeChunk #[109, 142])

private theorem FieldAdd03At56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : instructions[56]! = #[179, 195, 195, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc3c3b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 195, 195, 0])

private theorem FieldAdd03At57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : instructions[57]! = #[51, 198, 200, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c8c633#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 198, 200, 1])

private theorem FieldAdd03At58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : instructions[58]! = #[109, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e6d#16) in m under profile as aesInstruction
    agrees (decodeChunk #[109, 142])

private theorem FieldAdd03At59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : instructions[59]! = #[51, 78, 206, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xce4e33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 78, 206, 0])

private theorem FieldAdd03At60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : instructions[60]! = #[35, 48, 85, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x553023#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 48, 85, 0])

private theorem FieldAdd03At61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : instructions[61]! = #[35, 52, 101, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x653423#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 52, 101, 0])

private theorem FieldAdd03At62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : instructions[62]! = #[35, 56, 117, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x753823#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 56, 117, 0])

private theorem FieldAdd03At63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : instructions[63]! = #[35, 60, 197, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c53c23#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 60, 197, 1])

def FieldAdd03Indexes : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem FieldAdd03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldAdd03Indexes) : Certificate m i := by
  simp only [FieldAdd03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldAdd03At48 m profile
  · exact FieldAdd03At49 m profile
  · exact FieldAdd03At50 m profile
  · exact FieldAdd03At51 m profile
  · exact FieldAdd03At52 m profile
  · exact FieldAdd03At53 m profile
  · exact FieldAdd03At54 m profile
  · exact FieldAdd03At55 m profile
  · exact FieldAdd03At56 m profile
  · exact FieldAdd03At57 m profile
  · exact FieldAdd03At58 m profile
  · exact FieldAdd03At59 m profile
  · exact FieldAdd03At60 m profile
  · exact FieldAdd03At61 m profile
  · exact FieldAdd03At62 m profile
  · exact FieldAdd03At63 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
