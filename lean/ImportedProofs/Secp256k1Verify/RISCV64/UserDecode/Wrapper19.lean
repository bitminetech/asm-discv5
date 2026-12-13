import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode456 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 456 := by
  have native : instructions[456]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode457 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 457 := by
  have native : instructions[457]! = #[239, 0, 80, 54] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x365000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 80, 54])

private theorem decode458 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 458 := by
  have native : instructions[458]! = #[136, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x588#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 5])

private theorem decode459 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 459 := by
  have native : instructions[459]! = #[140, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x58c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 5])

private theorem decode460 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 460 := by
  have native : instructions[460]! = #[16, 6] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x610#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 6])

private theorem decode461 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 461 := by
  have native : instructions[461]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode462 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 462 := by
  have native : instructions[462]! = #[239, 0, 144, 53] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x359000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 144, 53])

private theorem decode463 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 463 := by
  have native : instructions[463]! = #[136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x188#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 1])

private theorem decode464 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 464 := by
  have native : instructions[464]! = #[12, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x150c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 21])

private theorem decode465 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 465 := by
  have native : instructions[465]! = #[144, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1090#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 16])

private theorem decode466 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 466 := by
  have native : instructions[466]! = #[239, 0, 224, 62] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3ee000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 224, 62])

private theorem decode467 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 467 := by
  have native : instructions[467]! = #[8, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 18])

private theorem decode468 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 468 := by
  have native : instructions[468]! = #[140, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x58c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 5])

private theorem decode469 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 469 := by
  have native : instructions[469]! = #[10, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x860a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[10, 134])

private theorem decode470 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 470 := by
  have native : instructions[470]! = #[239, 0, 64, 62] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3e4000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 64, 62])

private theorem decode471 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 471 := by
  have native : instructions[471]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode472 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 472 := by
  have native : instructions[472]! = #[140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x18c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 1])

private theorem decode473 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 473 := by
  have native : instructions[473]! = #[16, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1210#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 18])

private theorem decode474 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 474 := by
  have native : instructions[474]! = #[239, 0, 160, 83] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x53a000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 160, 83])

private theorem decode475 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 475 := by
  have native : instructions[475]! = #[136, 19] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1388#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 19])

private theorem decode476 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 476 := by
  have native : instructions[476]! = #[12, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x30c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 3])

private theorem decode477 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 477 := by
  have native : instructions[477]! = #[239, 0, 48, 28] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 48, 28])

private theorem decode478 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 478 := by
  have native : instructions[478]! = #[30, 119] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x771e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[30, 119])

private theorem decode479 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 479 := by
  have native : instructions[479]! = #[190, 119] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x77be#16) in m under profile as callerInstruction
    agrees (decodeChunk #[190, 119])

def Wrapper19Indexes : List Nat := [456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]

theorem Wrapper19Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper19Indexes) : Certificate m i := by
  simp only [Wrapper19Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode456 m profile
  · exact decode457 m profile
  · exact decode458 m profile
  · exact decode459 m profile
  · exact decode460 m profile
  · exact decode461 m profile
  · exact decode462 m profile
  · exact decode463 m profile
  · exact decode464 m profile
  · exact decode465 m profile
  · exact decode466 m profile
  · exact decode467 m profile
  · exact decode468 m profile
  · exact decode469 m profile
  · exact decode470 m profile
  · exact decode471 m profile
  · exact decode472 m profile
  · exact decode473 m profile
  · exact decode474 m profile
  · exact decode475 m profile
  · exact decode476 m profile
  · exact decode477 m profile
  · exact decode478 m profile
  · exact decode479 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
