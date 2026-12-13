import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode64 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 64 := by
  have native : instructions[64]! = #[35, 9, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90923#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 9, 249, 1])

private theorem decode65 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 65 := by
  have native : instructions[65]! = #[147, 223, 7, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x207df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 2])

private theorem decode66 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 66 := by
  have native : instructions[66]! = #[163, 9, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f909a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 9, 249, 1])

private theorem decode67 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 67 := by
  have native : instructions[67]! = #[147, 223, 135, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x187df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 1])

private theorem decode68 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 68 := by
  have native : instructions[68]! = #[35, 10, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90a23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 10, 249, 1])

private theorem decode69 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 69 := by
  have native : instructions[69]! = #[147, 223, 7, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x107df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 1])

private theorem decode70 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 70 := by
  have native : instructions[70]! = #[163, 10, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90aa3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 10, 249, 1])

private theorem decode71 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 71 := by
  have native : instructions[71]! = #[147, 223, 135, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x87df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 0])

private theorem decode72 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 72 := by
  have native : instructions[72]! = #[35, 11, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90b23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 11, 249, 1])

private theorem decode73 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 73 := by
  have native : instructions[73]! = #[147, 223, 7, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 0])

private theorem decode74 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 74 := by
  have native : instructions[74]! = #[163, 11, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90ba3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 11, 249, 1])

private theorem decode75 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 75 := by
  have native : instructions[75]! = #[147, 95, 135, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 3])

private theorem decode76 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 76 := by
  have native : instructions[76]! = #[35, 12, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 12, 249, 1])

private theorem decode77 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 77 := by
  have native : instructions[77]! = #[147, 95, 7, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3075f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 7, 3])

private theorem decode78 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 78 := by
  have native : instructions[78]! = #[163, 12, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90ca3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 12, 249, 1])

private theorem decode79 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 79 := by
  have native : instructions[79]! = #[147, 95, 135, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 2])

def Wrapper04Indexes : List Nat := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]

theorem Wrapper04Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper04Indexes) : Certificate m i := by
  simp only [Wrapper04Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode64 m profile
  · exact decode65 m profile
  · exact decode66 m profile
  · exact decode67 m profile
  · exact decode68 m profile
  · exact decode69 m profile
  · exact decode70 m profile
  · exact decode71 m profile
  · exact decode72 m profile
  · exact decode73 m profile
  · exact decode74 m profile
  · exact decode75 m profile
  · exact decode76 m profile
  · exact decode77 m profile
  · exact decode78 m profile
  · exact decode79 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Decompress.RISCV64
