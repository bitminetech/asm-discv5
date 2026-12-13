import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode112 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 112 := by
  have native : instructions[112]! = #[35, 4, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 4, 249, 3])

private theorem decode113 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 113 := by
  have native : instructions[113]! = #[147, 95, 8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 3])

private theorem decode114 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 114 := by
  have native : instructions[114]! = #[163, 4, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f904a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 4, 249, 3])

private theorem decode115 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 115 := by
  have native : instructions[115]! = #[147, 95, 136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 2])

private theorem decode116 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 116 := by
  have native : instructions[116]! = #[35, 5, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90523#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 5, 249, 3])

private theorem decode117 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 117 := by
  have native : instructions[117]! = #[147, 95, 8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 2])

private theorem decode118 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 118 := by
  have native : instructions[118]! = #[163, 5, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f905a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 5, 249, 3])

private theorem decode119 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 119 := by
  have native : instructions[119]! = #[147, 95, 136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 1])

private theorem decode120 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 120 := by
  have native : instructions[120]! = #[35, 6, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90623#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 6, 249, 3])

private theorem decode121 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 121 := by
  have native : instructions[121]! = #[147, 95, 8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 1])

private theorem decode122 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 122 := by
  have native : instructions[122]! = #[163, 6, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f906a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 6, 249, 3])

private theorem decode123 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 123 := by
  have native : instructions[123]! = #[147, 95, 136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 0])

private theorem decode124 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 124 := by
  have native : instructions[124]! = #[35, 7, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90723#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 7, 249, 3])

private theorem decode125 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 125 := by
  have native : instructions[125]! = #[147, 95, 8, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x85f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 0])

private theorem decode126 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 126 := by
  have native : instructions[126]! = #[163, 7, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f907a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 7, 249, 3])

private theorem decode127 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 127 := by
  have native : instructions[127]! = #[147, 223, 135, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x387df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 3])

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

end Discv5.Imported.Secp256k1Decompress.RISCV64
