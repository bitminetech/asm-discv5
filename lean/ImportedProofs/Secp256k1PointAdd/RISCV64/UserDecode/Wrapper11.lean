import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 176 := by
  have native : instructions[176]! = #[239, 0, 48, 11] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xb3000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 48, 11])

private theorem decode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 177 := by
  have native : instructions[177]! = #[136, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 17])

private theorem decode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 178 := by
  have native : instructions[178]! = #[140, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x118c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 17])

private theorem decode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 179 := by
  have native : instructions[179]! = #[16, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x210#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 2])

private theorem decode180 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 180 := by
  have native : instructions[180]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode181 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 181 := by
  have native : instructions[181]! = #[239, 0, 112, 25] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x197000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 112, 25])

private theorem decode182 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 182 := by
  have native : instructions[182]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode183 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 183 := by
  have native : instructions[183]! = #[234, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x85ea#16) in m under profile as callerInstruction
    agrees (decodeChunk #[234, 133])

private theorem decode184 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 184 := by
  have native : instructions[184]! = #[16, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x310#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 3])

private theorem decode185 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 185 := by
  have native : instructions[185]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode186 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 186 := by
  have native : instructions[186]! = #[239, 0, 160, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41a000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 160, 65])

private theorem decode187 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 187 := by
  have native : instructions[187]! = #[136, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 18])

private theorem decode188 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 188 := by
  have native : instructions[188]! = #[140, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x28c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 2])

private theorem decode189 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 189 := by
  have native : instructions[189]! = #[16, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x310#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 3])

private theorem decode190 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 190 := by
  have native : instructions[190]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode191 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 191 := by
  have native : instructions[191]! = #[239, 0, 224, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40e000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 224, 64])

def Wrapper11Indexes : List Nat := [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]

theorem Wrapper11Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper11Indexes) : Certificate m i := by
  simp only [Wrapper11Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode176 m profile
  · exact decode177 m profile
  · exact decode178 m profile
  · exact decode179 m profile
  · exact decode180 m profile
  · exact decode181 m profile
  · exact decode182 m profile
  · exact decode183 m profile
  · exact decode184 m profile
  · exact decode185 m profile
  · exact decode186 m profile
  · exact decode187 m profile
  · exact decode188 m profile
  · exact decode189 m profile
  · exact decode190 m profile
  · exact decode191 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
