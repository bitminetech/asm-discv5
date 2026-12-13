import ImportedProofs.Secp256k1LiftX.RISCV64.Linked
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (images 0).bytes .lift
private abbrev decoder := (images 0).decoder .lift
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode180 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 180 := by
  have native : chunks[180]! = #[51, 103, 7, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01076733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 7, 1])

private theorem decode181 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 181 := by
  have native : chunks[181]! = #[21, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4515#16) in m under profile as callerInstruction
    agrees (decoder #[21, 69])

private theorem decode182 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 182 := by
  have native : chunks[182]! = #[53, 235] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xeb35#16) in m under profile as callerInstruction
    agrees (decoder #[53, 235])

private theorem decode183 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 183 := by
  have native : chunks[183]! = #[133, 66] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4285#16) in m under profile as callerInstruction
    agrees (decoder #[133, 66])

private theorem decode184 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 184 := by
  have native : chunks[184]! = #[22, 225] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe116#16) in m under profile as callerInstruction
    agrees (decoder #[22, 225])

private theorem decode185 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 185 := by
  have native : chunks[185]! = #[2, 229] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe502#16) in m under profile as callerInstruction
    agrees (decoder #[2, 229])

private theorem decode186 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 186 := by
  have native : chunks[186]! = #[2, 233] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe902#16) in m under profile as callerInstruction
    agrees (decoder #[2, 233])

private theorem decode187 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 187 := by
  have native : chunks[187]! = #[2, 237] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xed02#16) in m under profile as callerInstruction
    agrees (decoder #[2, 237])

private theorem decode188 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 188 := by
  have native : chunks[188]! = #[136, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
    agrees (decoder #[136, 16])

private theorem decode189 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 189 := by
  have native : chunks[189]! = #[140, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
    agrees (decoder #[140, 0])

private theorem decode190 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 190 := by
  have native : chunks[190]! = #[16, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0110#16) in m under profile as callerInstruction
    agrees (decoder #[16, 1])

private theorem decode191 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 191 := by
  have native : chunks[191]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode192 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 192 := by
  have native : chunks[192]! = #[239, 0, 128, 126] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x7e8000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 128, 126])

private theorem decode193 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 193 := by
  have native : chunks[193]! = #[134, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7286#16) in m under profile as callerInstruction
    agrees (decoder #[134, 114])

private theorem decode194 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 194 := by
  have native : chunks[194]! = #[179, 194, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0132c2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 194, 50, 1])

private theorem decode195 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 195 := by
  have native : chunks[195]! = #[147, 242, 18, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0012f293#32) in m under profile as callerInstruction
    agrees (decoder #[147, 242, 18, 0])

private theorem decode196 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 196 := by
  have native : chunks[196]! = #[99, 140, 2, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00028c63#32) in m under profile as callerInstruction
    agrees (decoder #[99, 140, 2, 0])

private theorem decode197 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 197 := by
  have native : chunks[197]! = #[2, 241] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf102#16) in m under profile as callerInstruction
    agrees (decoder #[2, 241])

private theorem decode198 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 198 := by
  have native : chunks[198]! = #[2, 245] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf502#16) in m under profile as callerInstruction
    agrees (decoder #[2, 245])

private theorem decode199 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 199 := by
  have native : chunks[199]! = #[2, 249] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf902#16) in m under profile as callerInstruction
    agrees (decoder #[2, 249])

def Lift09Indexes : List Nat := [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199]

theorem Lift09Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift09Indexes) : Certificate m i := by
  simp only [Lift09Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode192 m profile
  · exact decode193 m profile
  · exact decode194 m profile
  · exact decode195 m profile
  · exact decode196 m profile
  · exact decode197 m profile
  · exact decode198 m profile
  · exact decode199 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
