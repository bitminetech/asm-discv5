import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode112 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 112 := by
  have native : instructions[112]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode113 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 113 := by
  have native : instructions[113]! = #[3, 51, 15, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10f3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 15, 1])

private theorem decode114 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 114 := by
  have native : instructions[114]! = #[179, 51, 104, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x6833b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 51, 104, 0])

private theorem decode115 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 115 := by
  have native : instructions[115]! = #[51, 14, 104, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40680e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 104, 64])

private theorem decode116 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 116 := by
  have native : instructions[116]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode117 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 117 := by
  have native : instructions[117]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode118 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 118 := by
  have native : instructions[118]! = #[3, 51, 143, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18f3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 143, 1])

private theorem decode119 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 119 := by
  have native : instructions[119]! = #[179, 179, 104, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x68b3b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 179, 104, 0])

private theorem decode120 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 120 := by
  have native : instructions[120]! = #[51, 142, 104, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40688e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 142, 104, 64])

private theorem decode121 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 121 := by
  have native : instructions[121]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode122 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 122 := by
  have native : instructions[122]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode123 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 123 := by
  have native : instructions[123]! = #[179, 110, 247, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf76eb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 110, 247, 0])

private theorem decode124 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 124 := by
  have native : instructions[124]! = #[179, 238, 14, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10eeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 14, 1])

private theorem decode125 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 125 := by
  have native : instructions[125]! = #[179, 238, 30, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x11eeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 30, 1])

private theorem decode126 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 126 := by
  have native : instructions[126]! = #[179, 62, 208, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d03eb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 62, 208, 1])

private theorem decode127 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 127 := by
  have native : instructions[127]! = #[179, 242, 210, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d2f2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 242, 210, 1])

def Wrapper07Indexes : List Nat := [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

theorem Wrapper07Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper07Indexes) : Certificate m i := by
  simp only [Wrapper07Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode112 m profile
  · exact decode113 m profile
  · exact decode114 m profile
  · exact decode115 m profile
  · exact decode116 m profile
  · exact decode117 m profile
  · exact decode118 m profile
  · exact decode119 m profile
  · exact decode120 m profile
  · exact decode121 m profile
  · exact decode122 m profile
  · exact decode123 m profile
  · exact decode124 m profile
  · exact decode125 m profile
  · exact decode126 m profile
  · exact decode127 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PublicKey.RISCV64
