import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode216 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 216 := by
  have native : instructions[216]! = #[131, 207, 201, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3c9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 201, 3])

private theorem decode217 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 217 := by
  have native : instructions[217]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode218 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 218 := by
  have native : instructions[218]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode219 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 219 := by
  have native : instructions[219]! = #[131, 207, 217, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3d9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 217, 3])

private theorem decode220 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 220 := by
  have native : instructions[220]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode221 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 221 := by
  have native : instructions[221]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode222 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 222 := by
  have native : instructions[222]! = #[131, 207, 233, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3e9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 233, 3])

private theorem decode223 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 223 := by
  have native : instructions[223]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode224 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 224 := by
  have native : instructions[224]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x722#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 7])

private theorem decode225 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 225 := by
  have native : instructions[225]! = #[131, 207, 249, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f9cf83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 207, 249, 3])

private theorem decode226 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 226 := by
  have native : instructions[226]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f76733#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 103, 247, 1])

private theorem decode227 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 227 := by
  have native : instructions[227]! = #[179, 98, 247, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf762b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 98, 247, 0])

private theorem decode228 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 228 := by
  have native : instructions[228]! = #[179, 226, 2, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x102e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 2, 1])

private theorem decode229 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 229 := by
  have native : instructions[229]! = #[179, 226, 18, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x112e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 18, 1])

private theorem decode230 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 230 := by
  have native : instructions[230]! = #[99, 138, 2, 62] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3e028a63#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 138, 2, 62])

private theorem decode231 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 231 := by
  have native : instructions[231]! = #[23, 31, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f17#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 31, 0, 0])

private theorem decode232 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 232 := by
  have native : instructions[232]! = #[19, 15, 175, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x64af0f13#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 15, 175, 100])

private theorem decode233 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 233 := by
  have native : instructions[233]! = #[3, 51, 15, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 15, 0])

private theorem decode234 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 234 := by
  have native : instructions[234]! = #[179, 50, 227, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xe332b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 50, 227, 0])

private theorem decode235 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 235 := by
  have native : instructions[235]! = #[3, 51, 143, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8f3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 143, 0])

private theorem decode236 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 236 := by
  have native : instructions[236]! = #[179, 51, 243, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf333b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 51, 243, 0])

private theorem decode237 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 237 := by
  have native : instructions[237]! = #[51, 14, 243, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40f30e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 243, 64])

private theorem decode238 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 238 := by
  have native : instructions[238]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode239 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 239 := by
  have native : instructions[239]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

def Wrapper09Indexes : List Nat := [216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]

theorem Wrapper09Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper09Indexes) : Certificate m i := by
  simp only [Wrapper09Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode216 m profile
  · exact decode217 m profile
  · exact decode218 m profile
  · exact decode219 m profile
  · exact decode220 m profile
  · exact decode221 m profile
  · exact decode222 m profile
  · exact decode223 m profile
  · exact decode224 m profile
  · exact decode225 m profile
  · exact decode226 m profile
  · exact decode227 m profile
  · exact decode228 m profile
  · exact decode229 m profile
  · exact decode230 m profile
  · exact decode231 m profile
  · exact decode232 m profile
  · exact decode233 m profile
  · exact decode234 m profile
  · exact decode235 m profile
  · exact decode236 m profile
  · exact decode237 m profile
  · exact decode238 m profile
  · exact decode239 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
