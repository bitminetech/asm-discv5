import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 144 := by
  have native : instructions[144]! = #[16, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x310#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 3])

private theorem decode145 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 145 := by
  have native : instructions[145]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode146 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 146 := by
  have native : instructions[146]! = #[239, 0, 160, 71] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x47a000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 160, 71])

private theorem decode147 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 147 := by
  have native : instructions[147]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode148 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 148 := by
  have native : instructions[148]! = #[140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x18c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 1])

private theorem decode149 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 149 := by
  have native : instructions[149]! = #[16, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x210#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 2])

private theorem decode150 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 150 := by
  have native : instructions[150]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode151 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 151 := by
  have native : instructions[151]! = #[239, 0, 240, 14] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xef000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 240, 14])

private theorem decode152 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 152 := by
  have native : instructions[152]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode153 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 153 := by
  have native : instructions[153]! = #[140, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x128c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 18])

private theorem decode154 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 154 := by
  have native : instructions[154]! = #[16, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x310#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 3])

private theorem decode155 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 155 := by
  have native : instructions[155]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode156 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 156 := by
  have native : instructions[156]! = #[239, 0, 48, 29] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1d3000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 48, 29])

private theorem decode157 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 157 := by
  have native : instructions[157]! = #[136, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 18])

private theorem decode158 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 158 := by
  have native : instructions[158]! = #[140, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x18c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 1])

private theorem decode159 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 159 := by
  have native : instructions[159]! = #[144, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x190#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 1])

def Wrapper09Indexes : List Nat := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]

theorem Wrapper09Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper09Indexes) : Certificate m i := by
  simp only [Wrapper09Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode144 m profile
  · exact decode145 m profile
  · exact decode146 m profile
  · exact decode147 m profile
  · exact decode148 m profile
  · exact decode149 m profile
  · exact decode150 m profile
  · exact decode151 m profile
  · exact decode152 m profile
  · exact decode153 m profile
  · exact decode154 m profile
  · exact decode155 m profile
  · exact decode156 m profile
  · exact decode157 m profile
  · exact decode158 m profile
  · exact decode159 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
