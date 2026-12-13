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

private theorem FieldSub03At48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : instructions[48]! = #[35, 48, 85, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x553023#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 48, 85, 0])

private theorem FieldSub03At49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : instructions[49]! = #[35, 52, 101, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x653423#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 52, 101, 0])

private theorem FieldSub03At50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : instructions[50]! = #[35, 56, 117, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x753823#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 56, 117, 0])

private theorem FieldSub03At51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : instructions[51]! = #[35, 60, 197, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c53c23#32) in m under profile as aesInstruction
    agrees (decodeChunk #[35, 60, 197, 1])

private theorem FieldSub03At52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : instructions[52]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as aesInstruction
    agrees (decodeChunk #[130, 128])

def FieldSub03Indexes : List Nat := [48, 49, 50, 51, 52]

theorem FieldSub03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldSub03Indexes) : Certificate m i := by
  simp only [FieldSub03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldSub03At48 m profile
  · exact FieldSub03At49 m profile
  · exact FieldSub03At50 m profile
  · exact FieldSub03At51 m profile
  · exact FieldSub03At52 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
