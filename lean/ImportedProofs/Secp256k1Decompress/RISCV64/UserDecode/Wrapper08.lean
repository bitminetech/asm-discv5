import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 128 := by
  have native : instructions[128]! = #[35, 8, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 8, 249, 3])

private theorem decode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 129 := by
  have native : instructions[129]! = #[147, 223, 7, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x307df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 3])

private theorem decode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 130 := by
  have native : instructions[130]! = #[163, 8, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f908a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 8, 249, 3])

private theorem decode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 131 := by
  have native : instructions[131]! = #[147, 223, 135, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x287df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 2])

private theorem decode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 132 := by
  have native : instructions[132]! = #[35, 9, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90923#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 9, 249, 3])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : instructions[133]! = #[147, 223, 7, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x207df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 2])

private theorem decode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 134 := by
  have native : instructions[134]! = #[163, 9, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f909a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 9, 249, 3])

private theorem decode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 135 := by
  have native : instructions[135]! = #[147, 223, 135, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x187df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 1])

private theorem decode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 136 := by
  have native : instructions[136]! = #[35, 10, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90a23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 10, 249, 3])

private theorem decode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 137 := by
  have native : instructions[137]! = #[147, 223, 7, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x107df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 1])

private theorem decode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 138 := by
  have native : instructions[138]! = #[163, 10, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90aa3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 10, 249, 3])

private theorem decode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 139 := by
  have native : instructions[139]! = #[147, 223, 135, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x87df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 0])

private theorem decode140 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 140 := by
  have native : instructions[140]! = #[35, 11, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90b23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 11, 249, 3])

private theorem decode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 141 := by
  have native : instructions[141]! = #[147, 223, 7, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 0])

private theorem decode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 142 := by
  have native : instructions[142]! = #[163, 11, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90ba3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 11, 249, 3])

private theorem decode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 143 := by
  have native : instructions[143]! = #[147, 95, 135, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3875f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 135, 3])

def Wrapper08Indexes : List Nat := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]

theorem Wrapper08Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper08Indexes) : Certificate m i := by
  simp only [Wrapper08Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode128 m profile
  · exact decode129 m profile
  · exact decode130 m profile
  · exact decode131 m profile
  · exact decode132 m profile
  · exact decode133 m profile
  · exact decode134 m profile
  · exact decode135 m profile
  · exact decode136 m profile
  · exact decode137 m profile
  · exact decode138 m profile
  · exact decode139 m profile
  · exact decode140 m profile
  · exact decode141 m profile
  · exact decode142 m profile
  · exact decode143 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Decompress.RISCV64
