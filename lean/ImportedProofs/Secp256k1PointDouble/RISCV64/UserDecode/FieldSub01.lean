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

private theorem FieldSub01At16 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 16 := by
  have native : instructions[16]! = #[179, 131, 227, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e383b3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 131, 227, 65])

private theorem FieldSub01At17 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 17 := by
  have native : instructions[17]! = #[51, 239, 239, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xefef33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 239, 239, 0])

private theorem FieldSub01At18 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 18 := by
  have native : instructions[18]! = #[3, 190, 133, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x185be03#32) in m under profile as aesInstruction
    agrees (decodeChunk #[3, 190, 133, 1])

private theorem FieldSub01At19 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 19 := by
  have native : instructions[19]! = #[131, 62, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1863e83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 62, 134, 1])

private theorem FieldSub01At20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 20 := by
  have native : instructions[20]! = #[179, 63, 222, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1de3fb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 63, 222, 1])

private theorem FieldSub01At21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 21 := by
  have native : instructions[21]! = #[51, 14, 222, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41de0e33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 14, 222, 65])

private theorem FieldSub01At22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 22 := by
  have native : instructions[22]! = #[51, 55, 238, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1ee3733#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 55, 238, 1])

private theorem FieldSub01At23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 23 := by
  have native : instructions[23]! = #[51, 14, 238, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41ee0e33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 14, 238, 65])

private theorem FieldSub01At24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 24 := by
  have native : instructions[24]! = #[51, 239, 239, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xefef33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 239, 239, 0])

private theorem FieldSub01At25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 25 := by
  have native : instructions[25]! = #[51, 15, 224, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e00f33#32) in m under profile as aesInstruction
    agrees (decodeChunk #[51, 15, 224, 65])

private theorem FieldSub01At26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 26 := by
  have native : instructions[26]! = #[131, 190, 6, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6be83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 190, 6, 0])

private theorem FieldSub01At27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 27 := by
  have native : instructions[27]! = #[179, 254, 238, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1eefeb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 254, 238, 1])

private theorem FieldSub01At28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 28 := by
  have native : instructions[28]! = #[246, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92f6#16) in m under profile as aesInstruction
    agrees (decodeChunk #[246, 146])

private theorem FieldSub01At29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 29 := by
  have native : instructions[29]! = #[179, 191, 210, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d2bfb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 191, 210, 1])

private theorem FieldSub01At30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 30 := by
  have native : instructions[30]! = #[131, 190, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x86be83#32) in m under profile as aesInstruction
    agrees (decodeChunk #[131, 190, 134, 0])

private theorem FieldSub01At31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 31 := by
  have native : instructions[31]! = #[179, 254, 238, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1eefeb3#32) in m under profile as aesInstruction
    agrees (decodeChunk #[179, 254, 238, 1])

def FieldSub01Indexes : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem FieldSub01Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ FieldSub01Indexes) : Certificate m i := by
  simp only [FieldSub01Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact FieldSub01At16 m profile
  · exact FieldSub01At17 m profile
  · exact FieldSub01At18 m profile
  · exact FieldSub01At19 m profile
  · exact FieldSub01At20 m profile
  · exact FieldSub01At21 m profile
  · exact FieldSub01At22 m profile
  · exact FieldSub01At23 m profile
  · exact FieldSub01At24 m profile
  · exact FieldSub01At25 m profile
  · exact FieldSub01At26 m profile
  · exact FieldSub01At27 m profile
  · exact FieldSub01At28 m profile
  · exact FieldSub01At29 m profile
  · exact FieldSub01At30 m profile
  · exact FieldSub01At31 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointDouble.RISCV64
