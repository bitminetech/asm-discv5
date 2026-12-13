import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode408 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 408 := by
  have native : instructions[408]! = #[131, 50, 3, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 3])

private theorem decode409 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 409 := by
  have native : instructions[409]! = #[22, 233] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe916#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 233])

private theorem decode410 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 410 := by
  have native : instructions[410]! = #[131, 50, 131, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 3])

private theorem decode411 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 411 := by
  have native : instructions[411]! = #[22, 237] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xed16#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 237])

private theorem decode412 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 412 := by
  have native : instructions[412]! = #[23, 19, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1317#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 19, 0, 0])

private theorem decode413 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 413 := by
  have native : instructions[413]! = #[19, 3, 35, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21230313#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 3, 35, 33])

private theorem decode414 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 414 := by
  have native : instructions[414]! = #[131, 50, 131, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 2])

private theorem decode415 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 415 := by
  have native : instructions[415]! = #[22, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf116#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 241])

private theorem decode416 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 416 := by
  have native : instructions[416]! = #[131, 50, 3, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 3])

private theorem decode417 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 417 := by
  have native : instructions[417]! = #[22, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf516#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 245])

private theorem decode418 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 418 := by
  have native : instructions[418]! = #[131, 50, 131, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 3])

private theorem decode419 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 419 := by
  have native : instructions[419]! = #[22, 249] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf916#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 249])

private theorem decode420 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 420 := by
  have native : instructions[420]! = #[131, 50, 3, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x4033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 4])

private theorem decode421 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 421 := by
  have native : instructions[421]! = #[22, 253] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfd16#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 253])

private theorem decode422 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 422 := by
  have native : instructions[422]! = #[136, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1588#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 21])

private theorem decode423 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 423 := by
  have native : instructions[423]! = #[140, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x48c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 4])

private theorem decode424 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 424 := by
  have native : instructions[424]! = #[16, 22] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1610#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 22])

private theorem decode425 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 425 := by
  have native : instructions[425]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

private theorem decode426 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 426 := by
  have native : instructions[426]! = #[239, 0, 48, 59] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3b3000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 48, 59])

private theorem decode427 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 427 := by
  have native : instructions[427]! = #[8, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x508#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 5])

private theorem decode428 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 428 := by
  have native : instructions[428]! = #[140, 21] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x158c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 21])

private theorem decode429 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 429 := by
  have native : instructions[429]! = #[23, 22, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1617#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 22, 0, 0])

private theorem decode430 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 430 := by
  have native : instructions[430]! = #[19, 6, 38, 55] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x37260613#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 6, 38, 55])

private theorem decode431 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 431 := by
  have native : instructions[431]! = #[230, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86e6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[230, 134])

def Wrapper17Indexes : List Nat := [408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431]

theorem Wrapper17Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper17Indexes) : Certificate m i := by
  simp only [Wrapper17Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode408 m profile
  · exact decode409 m profile
  · exact decode410 m profile
  · exact decode411 m profile
  · exact decode412 m profile
  · exact decode413 m profile
  · exact decode414 m profile
  · exact decode415 m profile
  · exact decode416 m profile
  · exact decode417 m profile
  · exact decode418 m profile
  · exact decode419 m profile
  · exact decode420 m profile
  · exact decode421 m profile
  · exact decode422 m profile
  · exact decode423 m profile
  · exact decode424 m profile
  · exact decode425 m profile
  · exact decode426 m profile
  · exact decode427 m profile
  · exact decode428 m profile
  · exact decode429 m profile
  · exact decode430 m profile
  · exact decode431 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
