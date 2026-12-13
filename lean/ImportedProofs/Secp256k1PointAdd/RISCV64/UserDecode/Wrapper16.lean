import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode256 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 256 := by
  have native : instructions[256]! = #[158, 96] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x609e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[158, 96])

private theorem decode257 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 257 := by
  have native : instructions[257]! = #[62, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x643e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[62, 100])

private theorem decode258 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 258 := by
  have native : instructions[258]! = #[222, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x64de#16) in m under profile as callerInstruction
    agrees (decodeChunk #[222, 100])

private theorem decode259 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 259 := by
  have native : instructions[259]! = #[126, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x697e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[126, 105])

private theorem decode260 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 260 := by
  have native : instructions[260]! = #[158, 121] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x799e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[158, 121])

private theorem decode261 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 261 := by
  have native : instructions[261]! = #[62, 122] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a3e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[62, 122])

private theorem decode262 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 262 := by
  have native : instructions[262]! = #[222, 122] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7ade#16) in m under profile as callerInstruction
    agrees (decodeChunk #[222, 122])

private theorem decode263 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 263 := by
  have native : instructions[263]! = #[126, 123] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7b7e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[126, 123])

private theorem decode264 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 264 := by
  have native : instructions[264]! = #[131, 59, 1, 32] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x20013b83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 59, 1, 32])

private theorem decode265 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 265 := by
  have native : instructions[265]! = #[3, 60, 129, 32] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x20813c03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 60, 129, 32])

private theorem decode266 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 266 := by
  have native : instructions[266]! = #[131, 60, 1, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21013c83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 60, 1, 33])

private theorem decode267 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 267 := by
  have native : instructions[267]! = #[3, 61, 129, 33] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x21813d03#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 61, 129, 33])

private theorem decode268 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 268 := by
  have native : instructions[268]! = #[131, 61, 1, 34] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x22013d83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 61, 1, 34])

private theorem decode269 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 269 := by
  have native : instructions[269]! = #[19, 1, 1, 35] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x23010113#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 1, 1, 35])

private theorem decode270 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 270 := by
  have native : instructions[270]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decodeChunk #[130, 128])

def Wrapper16Indexes : List Nat := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270]

theorem Wrapper16Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper16Indexes) : Certificate m i := by
  simp only [Wrapper16Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode256 m profile
  · exact decode257 m profile
  · exact decode258 m profile
  · exact decode259 m profile
  · exact decode260 m profile
  · exact decode261 m profile
  · exact decode262 m profile
  · exact decode263 m profile
  · exact decode264 m profile
  · exact decode265 m profile
  · exact decode266 m profile
  · exact decode267 m profile
  · exact decode268 m profile
  · exact decode269 m profile
  · exact decode270 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
