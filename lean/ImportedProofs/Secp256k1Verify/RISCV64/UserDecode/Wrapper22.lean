import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode528 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 528 := by
  have native : instructions[528]! = #[35, 48, 90, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x15a3023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 90, 1])

private theorem decode529 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 529 := by
  have native : instructions[529]! = #[1, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
    agrees (decodeChunk #[1, 69])

private theorem decode530 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 530 := by
  have native : instructions[530]! = #[131, 48, 1, 52] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x34013083#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 48, 1, 52])

private theorem decode531 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 531 := by
  have native : instructions[531]! = #[3, 52, 129, 52] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x34813403#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 52, 129, 52])

private theorem decode532 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 532 := by
  have native : instructions[532]! = #[131, 52, 1, 53] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x35013483#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 52, 1, 53])

private theorem decode533 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 533 := by
  have native : instructions[533]! = #[3, 57, 129, 53] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x35813903#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 57, 129, 53])

private theorem decode534 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 534 := by
  have native : instructions[534]! = #[131, 57, 1, 54] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x36013983#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 57, 1, 54])

private theorem decode535 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 535 := by
  have native : instructions[535]! = #[3, 58, 129, 54] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x36813a03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 58, 129, 54])

private theorem decode536 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 536 := by
  have native : instructions[536]! = #[131, 58, 1, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37013a83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 58, 1, 55])

private theorem decode537 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 537 := by
  have native : instructions[537]! = #[3, 59, 129, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37813b03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 59, 129, 55])

private theorem decode538 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 538 := by
  have native : instructions[538]! = #[131, 59, 1, 56] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x38013b83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 59, 1, 56])

private theorem decode539 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 539 := by
  have native : instructions[539]! = #[3, 60, 129, 56] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x38813c03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 60, 129, 56])

private theorem decode540 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 540 := by
  have native : instructions[540]! = #[131, 60, 1, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39013c83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 60, 1, 57])

private theorem decode541 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 541 := by
  have native : instructions[541]! = #[3, 61, 129, 57] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x39813d03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 61, 129, 57])

private theorem decode542 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 542 := by
  have native : instructions[542]! = #[131, 61, 1, 58] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3a013d83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 61, 1, 58])

private theorem decode543 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 543 := by
  have native : instructions[543]! = #[19, 1, 1, 59] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3b010113#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 1, 1, 59])

private theorem decode544 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 544 := by
  have native : instructions[544]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decodeChunk #[130, 128])

def Wrapper22Indexes : List Nat := [528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544]

theorem Wrapper22Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper22Indexes) : Certificate m i := by
  simp only [Wrapper22Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode528 m profile
  · exact decode529 m profile
  · exact decode530 m profile
  · exact decode531 m profile
  · exact decode532 m profile
  · exact decode533 m profile
  · exact decode534 m profile
  · exact decode535 m profile
  · exact decode536 m profile
  · exact decode537 m profile
  · exact decode538 m profile
  · exact decode539 m profile
  · exact decode540 m profile
  · exact decode541 m profile
  · exact decode542 m profile
  · exact decode543 m profile
  · exact decode544 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
