import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode480 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 480 := by
  have native : instructions[480]! = #[94, 120] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x785e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[94, 120])

private theorem decode481 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 481 := by
  have native : instructions[481]! = #[254, 120] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x78fe#16) in m under profile as callerInstruction
    agrees (decodeChunk #[254, 120])

private theorem decode482 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 482 := by
  have native : instructions[482]! = #[3, 191, 12, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xcbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 12, 0])

private theorem decode483 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 483 := by
  have native : instructions[483]! = #[179, 62, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e73eb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 62, 231, 1])

private theorem decode484 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 484 := by
  have native : instructions[484]! = #[179, 2, 231, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e702b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 2, 231, 65])

private theorem decode485 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 485 := by
  have native : instructions[485]! = #[3, 191, 140, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8cbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 140, 0])

private theorem decode486 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 486 := by
  have native : instructions[486]! = #[179, 191, 231, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e7bfb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 191, 231, 1])

private theorem decode487 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 487 := by
  have native : instructions[487]! = #[51, 131, 231, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e78333#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 131, 231, 65])

private theorem decode488 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 488 := by
  have native : instructions[488]! = #[51, 63, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d33f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 63, 211, 1])

private theorem decode489 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 489 := by
  have native : instructions[489]! = #[51, 3, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d30333#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 3, 211, 65])

private theorem decode490 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 490 := by
  have native : instructions[490]! = #[179, 238, 239, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1efeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 239, 1])

private theorem decode491 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 491 := by
  have native : instructions[491]! = #[3, 191, 12, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10cbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 12, 1])

private theorem decode492 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 492 := by
  have native : instructions[492]! = #[179, 63, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e83fb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 63, 232, 1])

private theorem decode493 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 493 := by
  have native : instructions[493]! = #[179, 3, 232, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e803b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 3, 232, 65])

private theorem decode494 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 494 := by
  have native : instructions[494]! = #[51, 191, 211, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3bf33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 191, 211, 1])

private theorem decode495 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 495 := by
  have native : instructions[495]! = #[179, 131, 211, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41d383b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 131, 211, 65])

private theorem decode496 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 496 := by
  have native : instructions[496]! = #[179, 238, 239, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1efeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 239, 1])

private theorem decode497 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 497 := by
  have native : instructions[497]! = #[3, 191, 140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18cbf03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 191, 140, 1])

private theorem decode498 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 498 := by
  have native : instructions[498]! = #[179, 191, 232, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1e8bfb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 191, 232, 1])

private theorem decode499 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 499 := by
  have native : instructions[499]! = #[51, 142, 232, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41e88e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 142, 232, 65])

private theorem decode500 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 500 := by
  have native : instructions[500]! = #[51, 63, 222, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1de3f33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 63, 222, 1])

private theorem decode501 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 501 := by
  have native : instructions[501]! = #[51, 14, 222, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41de0e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 222, 65])

private theorem decode502 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 502 := by
  have native : instructions[502]! = #[179, 238, 239, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1efeeb3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 238, 239, 1])

private theorem decode503 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 503 := by
  have native : instructions[503]! = #[253, 30] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1efd#16) in m under profile as callerInstruction
    agrees (decodeChunk #[253, 30])

def Wrapper20Indexes : List Nat := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503]

theorem Wrapper20Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper20Indexes) : Certificate m i := by
  simp only [Wrapper20Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode480 m profile
  · exact decode481 m profile
  · exact decode482 m profile
  · exact decode483 m profile
  · exact decode484 m profile
  · exact decode485 m profile
  · exact decode486 m profile
  · exact decode487 m profile
  · exact decode488 m profile
  · exact decode489 m profile
  · exact decode490 m profile
  · exact decode491 m profile
  · exact decode492 m profile
  · exact decode493 m profile
  · exact decode494 m profile
  · exact decode495 m profile
  · exact decode496 m profile
  · exact decode497 m profile
  · exact decode498 m profile
  · exact decode499 m profile
  · exact decode500 m profile
  · exact decode501 m profile
  · exact decode502 m profile
  · exact decode503 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
