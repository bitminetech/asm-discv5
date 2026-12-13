import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode432 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 432 := by
  have native : instructions[432]! = #[239, 0, 16, 45] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2d1000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 16, 45])

private theorem decode433 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 433 := by
  have native : instructions[433]! = #[136, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1588#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 21])

private theorem decode434 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 434 := by
  have native : instructions[434]! = #[140, 20] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x148c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 20])

private theorem decode435 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 435 := by
  have native : instructions[435]! = #[16, 22] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1610#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 22])

private theorem decode436 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 436 := by
  have native : instructions[436]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode437 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 437 := by
  have native : instructions[437]! = #[239, 0, 80, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x395000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 80, 57])

private theorem decode438 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 438 := by
  have native : instructions[438]! = #[8, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1508#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 21])

private theorem decode439 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 439 := by
  have native : instructions[439]! = #[140, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x158c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 21])

private theorem decode440 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 440 := by
  have native : instructions[440]! = #[16, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x510#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 5])

private theorem decode441 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 441 := by
  have native : instructions[441]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode442 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 442 := by
  have native : instructions[442]! = #[239, 0, 144, 56] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x389000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 144, 56])

private theorem decode443 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 443 := by
  have native : instructions[443]! = #[8, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1508#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 21])

private theorem decode444 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 444 := by
  have native : instructions[444]! = #[12, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x150c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 21])

private theorem decode445 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 445 := by
  have native : instructions[445]! = #[16, 6] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x610#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 6])

private theorem decode446 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 446 := by
  have native : instructions[446]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode447 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 447 := by
  have native : instructions[447]! = #[239, 0, 208, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37d000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 208, 55])

private theorem decode448 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 448 := by
  have native : instructions[448]! = #[136, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1588#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 21])

private theorem decode449 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 449 := by
  have native : instructions[449]! = #[12, 20] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x140c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 20])

private theorem decode450 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 450 := by
  have native : instructions[450]! = #[16, 22] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1610#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 22])

private theorem decode451 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 451 := by
  have native : instructions[451]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode452 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 452 := by
  have native : instructions[452]! = #[239, 0, 16, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x371000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 16, 55])

private theorem decode453 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 453 := by
  have native : instructions[453]! = #[136, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x588#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 5])

private theorem decode454 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 454 := by
  have native : instructions[454]! = #[140, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x158c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 21])

private theorem decode455 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 455 := by
  have native : instructions[455]! = #[16, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x510#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 5])

def Wrapper18Indexes : List Nat := [432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455]

theorem Wrapper18Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper18Indexes) : Certificate m i := by
  simp only [Wrapper18Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode432 m profile
  · exact decode433 m profile
  · exact decode434 m profile
  · exact decode435 m profile
  · exact decode436 m profile
  · exact decode437 m profile
  · exact decode438 m profile
  · exact decode439 m profile
  · exact decode440 m profile
  · exact decode441 m profile
  · exact decode442 m profile
  · exact decode443 m profile
  · exact decode444 m profile
  · exact decode445 m profile
  · exact decode446 m profile
  · exact decode447 m profile
  · exact decode448 m profile
  · exact decode449 m profile
  · exact decode450 m profile
  · exact decode451 m profile
  · exact decode452 m profile
  · exact decode453 m profile
  · exact decode454 m profile
  · exact decode455 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
