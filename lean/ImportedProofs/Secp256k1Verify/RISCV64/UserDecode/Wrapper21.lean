import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode504 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 504 := by
  have native : instructions[504]! = #[51, 207, 226, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xe2cf33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 207, 226, 0])

private theorem decode505 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 505 := by
  have native : instructions[505]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode506 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 506 := by
  have native : instructions[506]! = #[51, 71, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e74733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 71, 231, 1])

private theorem decode507 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 507 := by
  have native : instructions[507]! = #[51, 79, 243, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf34f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 79, 243, 0])

private theorem decode508 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 508 := by
  have native : instructions[508]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode509 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 509 := by
  have native : instructions[509]! = #[179, 199, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e7c7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 199, 231, 1])

private theorem decode510 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 510 := by
  have native : instructions[510]! = #[51, 207, 3, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x103cf33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 207, 3, 1])

private theorem decode511 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 511 := by
  have native : instructions[511]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode512 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 512 := by
  have native : instructions[512]! = #[51, 72, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e84833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 72, 232, 1])

private theorem decode513 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 513 := by
  have native : instructions[513]! = #[51, 79, 30, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x11e4f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 79, 30, 1])

private theorem decode514 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 514 := by
  have native : instructions[514]! = #[51, 127, 223, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1df7f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 127, 223, 1])

private theorem decode515 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 515 := by
  have native : instructions[515]! = #[179, 200, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e8c8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 200, 232, 1])

private theorem decode516 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 516 := by
  have native : instructions[516]! = #[131, 50, 1, 34] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x22013283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 1, 34])

private theorem decode517 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 517 := by
  have native : instructions[517]! = #[51, 71, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x574733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 71, 87, 0])

private theorem decode518 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 518 := by
  have native : instructions[518]! = #[131, 50, 129, 34] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x22813283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 129, 34])

private theorem decode519 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 519 := by
  have native : instructions[519]! = #[179, 199, 87, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x57c7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 199, 87, 0])

private theorem decode520 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 520 := by
  have native : instructions[520]! = #[131, 50, 1, 35] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x23013283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 1, 35])

private theorem decode521 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 521 := by
  have native : instructions[521]! = #[51, 72, 88, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x584833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 72, 88, 0])

private theorem decode522 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 522 := by
  have native : instructions[522]! = #[131, 50, 129, 35] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x23813283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 129, 35])

private theorem decode523 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 523 := by
  have native : instructions[523]! = #[179, 200, 88, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x58c8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 200, 88, 0])

private theorem decode524 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 524 := by
  have native : instructions[524]! = #[93, 143] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8f5d#16) in m under profile as callerInstruction
    agrees (decodeChunk #[93, 143])

private theorem decode525 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 525 := by
  have native : instructions[525]! = #[51, 104, 24, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1186833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 24, 1])

private theorem decode526 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 526 := by
  have native : instructions[526]! = #[51, 103, 7, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1076733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 7, 1])

private theorem decode527 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 527 := by
  have native : instructions[527]! = #[147, 58, 23, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x173a93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 58, 23, 0])

def Wrapper21Indexes : List Nat := [504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527]

theorem Wrapper21Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper21Indexes) : Certificate m i := by
  simp only [Wrapper21Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode504 m profile
  · exact decode505 m profile
  · exact decode506 m profile
  · exact decode507 m profile
  · exact decode508 m profile
  · exact decode509 m profile
  · exact decode510 m profile
  · exact decode511 m profile
  · exact decode512 m profile
  · exact decode513 m profile
  · exact decode514 m profile
  · exact decode515 m profile
  · exact decode516 m profile
  · exact decode517 m profile
  · exact decode518 m profile
  · exact decode519 m profile
  · exact decode520 m profile
  · exact decode521 m profile
  · exact decode522 m profile
  · exact decode523 m profile
  · exact decode524 m profile
  · exact decode525 m profile
  · exact decode526 m profile
  · exact decode527 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
