import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : instructions[48]! = #[35, 5, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90523#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 5, 249, 1])

private theorem decode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : instructions[49]! = #[147, 95, 8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 2])

private theorem decode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : instructions[50]! = #[163, 5, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f905a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 5, 249, 1])

private theorem decode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : instructions[51]! = #[147, 95, 136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 1])

private theorem decode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : instructions[52]! = #[35, 6, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90623#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 6, 249, 1])

private theorem decode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : instructions[53]! = #[147, 95, 8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1085f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 1])

private theorem decode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : instructions[54]! = #[163, 6, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f906a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 6, 249, 1])

private theorem decode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : instructions[55]! = #[147, 95, 136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 0])

private theorem decode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : instructions[56]! = #[35, 7, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90723#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 7, 249, 1])

private theorem decode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : instructions[57]! = #[147, 95, 8, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x85f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 8, 0])

private theorem decode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : instructions[58]! = #[163, 7, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f907a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 7, 249, 1])

private theorem decode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : instructions[59]! = #[147, 223, 135, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x387df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 3])

private theorem decode60 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 60 := by
  have native : instructions[60]! = #[35, 8, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 8, 249, 1])

private theorem decode61 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 61 := by
  have native : instructions[61]! = #[147, 223, 7, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x307df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 3])

private theorem decode62 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 62 := by
  have native : instructions[62]! = #[163, 8, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f908a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 8, 249, 1])

private theorem decode63 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 63 := by
  have native : instructions[63]! = #[147, 223, 135, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x287df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 2])

def Wrapper03Indexes : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

theorem Wrapper03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper03Indexes) : Certificate m i := by
  simp only [Wrapper03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode48 m profile
  · exact decode49 m profile
  · exact decode50 m profile
  · exact decode51 m profile
  · exact decode52 m profile
  · exact decode53 m profile
  · exact decode54 m profile
  · exact decode55 m profile
  · exact decode56 m profile
  · exact decode57 m profile
  · exact decode58 m profile
  · exact decode59 m profile
  · exact decode60 m profile
  · exact decode61 m profile
  · exact decode62 m profile
  · exact decode63 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Decompress.RISCV64
