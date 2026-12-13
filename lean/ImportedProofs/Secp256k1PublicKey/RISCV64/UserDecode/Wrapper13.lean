import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode208 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 208 := by
  have native : instructions[208]! = #[35, 8, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 8, 249, 1])

private theorem decode209 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 209 := by
  have native : instructions[209]! = #[147, 223, 135, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x387df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 3])

private theorem decode210 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 210 := by
  have native : instructions[210]! = #[163, 8, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f908a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 8, 249, 1])

private theorem decode211 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 211 := by
  have native : instructions[211]! = #[147, 223, 7, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x307df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 3])

private theorem decode212 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 212 := by
  have native : instructions[212]! = #[35, 9, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90923#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 9, 249, 1])

private theorem decode213 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 213 := by
  have native : instructions[213]! = #[147, 223, 135, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x287df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 2])

private theorem decode214 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 214 := by
  have native : instructions[214]! = #[163, 9, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f909a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 9, 249, 1])

private theorem decode215 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 215 := by
  have native : instructions[215]! = #[147, 223, 7, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x207df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 2])

private theorem decode216 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 216 := by
  have native : instructions[216]! = #[35, 10, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90a23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 10, 249, 1])

private theorem decode217 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 217 := by
  have native : instructions[217]! = #[147, 223, 135, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x187df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 1])

private theorem decode218 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 218 := by
  have native : instructions[218]! = #[163, 10, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90aa3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 10, 249, 1])

private theorem decode219 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 219 := by
  have native : instructions[219]! = #[147, 223, 7, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x107df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 1])

private theorem decode220 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 220 := by
  have native : instructions[220]! = #[35, 11, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90b23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 11, 249, 1])

private theorem decode221 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 221 := by
  have native : instructions[221]! = #[147, 223, 135, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x87df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 135, 0])

private theorem decode222 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 222 := by
  have native : instructions[222]! = #[163, 11, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90ba3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 11, 249, 1])

private theorem decode223 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 223 := by
  have native : instructions[223]! = #[147, 223, 7, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 7, 0])

def Wrapper13Indexes : List Nat := [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]

theorem Wrapper13Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper13Indexes) : Certificate m i := by
  simp only [Wrapper13Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode208 m profile
  · exact decode209 m profile
  · exact decode210 m profile
  · exact decode211 m profile
  · exact decode212 m profile
  · exact decode213 m profile
  · exact decode214 m profile
  · exact decode215 m profile
  · exact decode216 m profile
  · exact decode217 m profile
  · exact decode218 m profile
  · exact decode219 m profile
  · exact decode220 m profile
  · exact decode221 m profile
  · exact decode222 m profile
  · exact decode223 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PublicKey.RISCV64
