import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode208 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 208 := by
  have native : instructions[208]! = #[140, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x118c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 17])

private theorem decode209 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 209 := by
  have native : instructions[209]! = #[16, 19] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1310#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 19])

private theorem decode210 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 210 := by
  have native : instructions[210]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode211 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 211 := by
  have native : instructions[211]! = #[239, 0, 224, 61] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3de000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 224, 61])

private theorem decode212 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 212 := by
  have native : instructions[212]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode213 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 213 := by
  have native : instructions[213]! = #[140, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x118c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 17])

private theorem decode214 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 214 := by
  have native : instructions[214]! = #[16, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x310#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 3])

private theorem decode215 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 215 := by
  have native : instructions[215]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode216 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 216 := by
  have native : instructions[216]! = #[239, 0, 48, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x53000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 48, 5])

private theorem decode217 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 217 := by
  have native : instructions[217]! = #[136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x188#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 1])

private theorem decode218 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 218 := by
  have native : instructions[218]! = #[140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x18c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 1])

private theorem decode219 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 219 := by
  have native : instructions[219]! = #[16, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1210#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 18])

private theorem decode220 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 220 := by
  have native : instructions[220]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode221 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 221 := by
  have native : instructions[221]! = #[239, 0, 96, 60] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3c6000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 96, 60])

private theorem decode222 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 222 := by
  have native : instructions[222]! = #[8, 19] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 19])

private theorem decode223 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 223 := by
  have native : instructions[223]! = #[12, 19] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x130c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 19])

def Wrapper13Indexes : List Nat := [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]

theorem Wrapper13Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper13Indexes) : Certificate m i := by
  simp only [Wrapper13Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode208 m profile
  · exact decode209 m profile
  · exact decode210 m profile
  · exact decode211 m profile
  · exact decode212 m profile
  · exact decode213 m profile
  · exact decode214 m profile
  · exact decode215 m profile
  · exact decode216 m profile
  · exact decode217 m profile
  · exact decode218 m profile
  · exact decode219 m profile
  · exact decode220 m profile
  · exact decode221 m profile
  · exact decode222 m profile
  · exact decode223 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
