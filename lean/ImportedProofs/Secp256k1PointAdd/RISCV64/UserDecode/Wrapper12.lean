import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode192 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 192 := by
  have native : instructions[192]! = #[8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x208#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 2])

private theorem decode193 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 193 := by
  have native : instructions[193]! = #[12, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x120c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 18])

private theorem decode194 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 194 := by
  have native : instructions[194]! = #[144, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1190#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 17])

private theorem decode195 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 195 := by
  have native : instructions[195]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode196 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 196 := by
  have native : instructions[196]! = #[239, 0, 32, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x402000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 32, 64])

private theorem decode197 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 197 := by
  have native : instructions[197]! = #[136, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 18])

private theorem decode198 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 198 := by
  have native : instructions[198]! = #[12, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x20c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 2])

private theorem decode199 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 199 := by
  have native : instructions[199]! = #[144, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1290#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 18])

private theorem decode200 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 200 := by
  have native : instructions[200]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode201 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 201 := by
  have native : instructions[201]! = #[239, 0, 112, 22] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x167000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 112, 22])

private theorem decode202 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 202 := by
  have native : instructions[202]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode203 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 203 := by
  have native : instructions[203]! = #[12, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x30c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[12, 3])

private theorem decode204 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 204 := by
  have native : instructions[204]! = #[144, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x190#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 1])

private theorem decode205 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 205 := by
  have native : instructions[205]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode206 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 206 := by
  have native : instructions[206]! = #[239, 0, 160, 62] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3ea000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 160, 62])

private theorem decode207 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 207 := by
  have native : instructions[207]! = #[136, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 17])

def Wrapper12Indexes : List Nat := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]

theorem Wrapper12Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper12Indexes) : Certificate m i := by
  simp only [Wrapper12Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode192 m profile
  · exact decode193 m profile
  · exact decode194 m profile
  · exact decode195 m profile
  · exact decode196 m profile
  · exact decode197 m profile
  · exact decode198 m profile
  · exact decode199 m profile
  · exact decode200 m profile
  · exact decode201 m profile
  · exact decode202 m profile
  · exact decode203 m profile
  · exact decode204 m profile
  · exact decode205 m profile
  · exact decode206 m profile
  · exact decode207 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
