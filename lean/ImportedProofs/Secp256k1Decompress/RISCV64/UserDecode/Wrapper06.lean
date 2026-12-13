import ImportedProofs.Secp256k1Decompress.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode96 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 96 := by
  have native : instructions[96]! = #[35, 0, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 0, 249, 3])

private theorem decode97 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 97 := by
  have native : instructions[97]! = #[147, 223, 8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x308df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 3])

private theorem decode98 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 98 := by
  have native : instructions[98]! = #[163, 0, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f900a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 0, 249, 3])

private theorem decode99 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 99 := by
  have native : instructions[99]! = #[147, 223, 136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x288df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 2])

private theorem decode100 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 100 := by
  have native : instructions[100]! = #[35, 1, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90123#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 1, 249, 3])

private theorem decode101 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 101 := by
  have native : instructions[101]! = #[147, 223, 8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x208df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 2])

private theorem decode102 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 102 := by
  have native : instructions[102]! = #[163, 1, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f901a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 1, 249, 3])

private theorem decode103 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 103 := by
  have native : instructions[103]! = #[147, 223, 136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x188df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 1])

private theorem decode104 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 104 := by
  have native : instructions[104]! = #[35, 2, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90223#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 2, 249, 3])

private theorem decode105 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 105 := by
  have native : instructions[105]! = #[147, 223, 8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x108df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 1])

private theorem decode106 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 106 := by
  have native : instructions[106]! = #[163, 2, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f902a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 2, 249, 3])

private theorem decode107 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 107 := by
  have native : instructions[107]! = #[147, 223, 136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x88df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 0])

private theorem decode108 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 108 := by
  have native : instructions[108]! = #[35, 3, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f90323#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 3, 249, 3])

private theorem decode109 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 109 := by
  have native : instructions[109]! = #[147, 223, 8, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 0])

private theorem decode110 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 110 := by
  have native : instructions[110]! = #[163, 3, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f903a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 3, 249, 3])

private theorem decode111 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 111 := by
  have native : instructions[111]! = #[147, 95, 136, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3885f93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 95, 136, 3])

def Wrapper06Indexes : List Nat := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]

theorem Wrapper06Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper06Indexes) : Certificate m i := by
  simp only [Wrapper06Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode96 m profile
  · exact decode97 m profile
  · exact decode98 m profile
  · exact decode99 m profile
  · exact decode100 m profile
  · exact decode101 m profile
  · exact decode102 m profile
  · exact decode103 m profile
  · exact decode104 m profile
  · exact decode105 m profile
  · exact decode106 m profile
  · exact decode107 m profile
  · exact decode108 m profile
  · exact decode109 m profile
  · exact decode110 m profile
  · exact decode111 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Decompress.RISCV64
