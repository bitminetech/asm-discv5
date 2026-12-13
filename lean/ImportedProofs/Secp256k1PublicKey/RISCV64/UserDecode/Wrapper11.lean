import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 176 := by
  have native : instructions[176]! = #[238, 120] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x78ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 120])

private theorem decode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 177 := by
  have native : instructions[177]! = #[147, 223, 136, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x388df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 3])

private theorem decode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 178 := by
  have native : instructions[178]! = #[163, 0, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f900a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 0, 249, 1])

private theorem decode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 179 := by
  have native : instructions[179]! = #[147, 223, 8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x308df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 3])

private theorem decode180 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 180 := by
  have native : instructions[180]! = #[35, 1, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90123#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 1, 249, 1])

private theorem decode181 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 181 := by
  have native : instructions[181]! = #[147, 223, 136, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x288df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 2])

private theorem decode182 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 182 := by
  have native : instructions[182]! = #[163, 1, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f901a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 1, 249, 1])

private theorem decode183 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 183 := by
  have native : instructions[183]! = #[147, 223, 8, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x208df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 2])

private theorem decode184 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 184 := by
  have native : instructions[184]! = #[35, 2, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90223#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 2, 249, 1])

private theorem decode185 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 185 := by
  have native : instructions[185]! = #[147, 223, 136, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x188df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 1])

private theorem decode186 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 186 := by
  have native : instructions[186]! = #[163, 2, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f902a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 2, 249, 1])

private theorem decode187 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 187 := by
  have native : instructions[187]! = #[147, 223, 8, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x108df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 1])

private theorem decode188 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 188 := by
  have native : instructions[188]! = #[35, 3, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f90323#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 3, 249, 1])

private theorem decode189 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 189 := by
  have native : instructions[189]! = #[147, 223, 136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x88df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 136, 0])

private theorem decode190 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 190 := by
  have native : instructions[190]! = #[163, 3, 249, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f903a3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[163, 3, 249, 1])

private theorem decode191 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 191 := by
  have native : instructions[191]! = #[147, 223, 8, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8df93#32) in m under profile as callerInstruction
    agrees (decodeChunk #[147, 223, 8, 0])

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

end Discv5.Imported.Secp256k1PublicKey.RISCV64
