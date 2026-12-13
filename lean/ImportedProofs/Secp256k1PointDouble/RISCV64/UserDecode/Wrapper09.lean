import ImportedProofs.Secp256k1PointDouble.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 144 := by
  have native : instructions[144]! = #[35, 180, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254b423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 180, 84, 2])

private theorem decode145 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 145 := by
  have native : instructions[145]! = #[206, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72ce#16) in m under profile as callerInstruction
    agrees (decodeChunk #[206, 114])

private theorem decode146 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 146 := by
  have native : instructions[146]! = #[35, 184, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254b823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 184, 84, 2])

private theorem decode147 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 147 := by
  have native : instructions[147]! = #[238, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 114])

private theorem decode148 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 148 := by
  have native : instructions[148]! = #[35, 188, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254bc23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 188, 84, 2])

private theorem decode149 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 149 := by
  have native : instructions[149]! = #[146, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6292#16) in m under profile as callerInstruction
    agrees (decodeChunk #[146, 98])

private theorem decode150 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 150 := by
  have native : instructions[150]! = #[35, 176, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454b023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 176, 84, 4])

private theorem decode151 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 151 := by
  have native : instructions[151]! = #[178, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62b2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[178, 98])

private theorem decode152 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 152 := by
  have native : instructions[152]! = #[35, 180, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454b423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 180, 84, 4])

private theorem decode153 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 153 := by
  have native : instructions[153]! = #[210, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62d2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[210, 98])

private theorem decode154 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 154 := by
  have native : instructions[154]! = #[35, 184, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454b823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 184, 84, 4])

private theorem decode155 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 155 := by
  have native : instructions[155]! = #[242, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62f2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[242, 98])

private theorem decode156 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 156 := by
  have native : instructions[156]! = #[35, 188, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454bc23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 188, 84, 4])

private theorem decode157 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 157 := by
  have native : instructions[157]! = #[146, 112] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7092#16) in m under profile as callerInstruction
    agrees (decodeChunk #[146, 112])

private theorem decode158 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 158 := by
  have native : instructions[158]! = #[50, 116] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7432#16) in m under profile as callerInstruction
    agrees (decodeChunk #[50, 116])

private theorem decode159 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 159 := by
  have native : instructions[159]! = #[210, 116] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x74d2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[210, 116])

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

end Discv5.Imported.Secp256k1PointDouble.RISCV64
