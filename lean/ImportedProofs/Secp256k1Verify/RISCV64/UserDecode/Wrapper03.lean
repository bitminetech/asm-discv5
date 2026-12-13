import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode72 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 72 := by
  have native : instructions[72]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode73 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 73 := by
  have native : instructions[73]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode74 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 74 := by
  have native : instructions[74]! = #[131, 207, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x129cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 41, 1])

private theorem decode75 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 75 := by
  have native : instructions[75]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode76 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 76 := by
  have native : instructions[76]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode77 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 77 := by
  have native : instructions[77]! = #[131, 207, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x139cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 57, 1])

private theorem decode78 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 78 := by
  have native : instructions[78]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode79 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 79 := by
  have native : instructions[79]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode80 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 80 := by
  have native : instructions[80]! = #[131, 207, 73, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x149cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 73, 1])

private theorem decode81 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 81 := by
  have native : instructions[81]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode82 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 82 := by
  have native : instructions[82]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode83 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 83 := by
  have native : instructions[83]! = #[131, 207, 89, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x159cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 89, 1])

private theorem decode84 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 84 := by
  have native : instructions[84]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode85 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 85 := by
  have native : instructions[85]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode86 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 86 := by
  have native : instructions[86]! = #[131, 207, 105, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x169cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 105, 1])

private theorem decode87 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 87 := by
  have native : instructions[87]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode88 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 88 := by
  have native : instructions[88]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode89 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 89 := by
  have native : instructions[89]! = #[131, 207, 121, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x179cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 121, 1])

private theorem decode90 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 90 := by
  have native : instructions[90]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode91 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 91 := by
  have native : instructions[91]! = #[3, 199, 137, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x189c703#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 199, 137, 1])

private theorem decode92 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 92 := by
  have native : instructions[92]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode93 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 93 := by
  have native : instructions[93]! = #[131, 207, 153, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x199cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 153, 1])

private theorem decode94 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 94 := by
  have native : instructions[94]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode95 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 95 := by
  have native : instructions[95]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

def Wrapper03Indexes : List Nat := [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]

theorem Wrapper03Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper03Indexes) : Certificate m i := by
  simp only [Wrapper03Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode72 m profile
  · exact decode73 m profile
  · exact decode74 m profile
  · exact decode75 m profile
  · exact decode76 m profile
  · exact decode77 m profile
  · exact decode78 m profile
  · exact decode79 m profile
  · exact decode80 m profile
  · exact decode81 m profile
  · exact decode82 m profile
  · exact decode83 m profile
  · exact decode84 m profile
  · exact decode85 m profile
  · exact decode86 m profile
  · exact decode87 m profile
  · exact decode88 m profile
  · exact decode89 m profile
  · exact decode90 m profile
  · exact decode91 m profile
  · exact decode92 m profile
  · exact decode93 m profile
  · exact decode94 m profile
  · exact decode95 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
