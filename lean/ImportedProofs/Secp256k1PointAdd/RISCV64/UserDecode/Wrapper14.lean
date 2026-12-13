import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode224 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 224 := by
  have native : instructions[224]! = #[144, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x290#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 2])

private theorem decode225 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 225 := by
  have native : instructions[225]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode226 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 226 := by
  have native : instructions[226]! = #[239, 0, 160, 59] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3ba000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 160, 59])

private theorem decode227 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 227 := by
  have native : instructions[227]! = #[8, 19] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 19])

private theorem decode228 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 228 := by
  have native : instructions[228]! = #[12, 19] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x130c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 19])

private theorem decode229 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 229 := by
  have native : instructions[229]! = #[144, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x190#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 1])

private theorem decode230 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 230 := by
  have native : instructions[230]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode231 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 231 := by
  have native : instructions[231]! = #[239, 0, 240, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2f000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 240, 2])

private theorem decode232 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 232 := by
  have native : instructions[232]! = #[150, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7296#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 114])

private theorem decode233 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 233 := by
  have native : instructions[233]! = #[35, 176, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 84, 0])

private theorem decode234 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 234 := by
  have native : instructions[234]! = #[182, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72b6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[182, 114])

private theorem decode235 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 235 := by
  have native : instructions[235]! = #[35, 180, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54b423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 180, 84, 0])

private theorem decode236 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 236 := by
  have native : instructions[236]! = #[214, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72d6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[214, 114])

private theorem decode237 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 237 := by
  have native : instructions[237]! = #[35, 184, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54b823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 184, 84, 0])

private theorem decode238 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 238 := by
  have native : instructions[238]! = #[246, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72f6#16) in m under profile as callerInstruction
    agrees (decodeChunk #[246, 114])

private theorem decode239 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 239 := by
  have native : instructions[239]! = #[35, 188, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x54bc23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 188, 84, 0])

def Wrapper14Indexes : List Nat := [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]

theorem Wrapper14Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper14Indexes) : Certificate m i := by
  simp only [Wrapper14Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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

end Discv5.Imported.Secp256k1PointAdd.RISCV64
