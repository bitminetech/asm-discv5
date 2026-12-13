import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .multiply
private abbrev decoder := (familyAt 0).decoder .multiply
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode180 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 180 := by
  have native : chunks[180]! = #[131, 63, 6, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1063f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 63, 6, 1])

private theorem decode181 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 181 := by
  have native : chunks[181]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode182 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 182 := by
  have native : chunks[182]! = #[179, 4, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f704b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 247, 3])

private theorem decode183 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 183 := by
  have native : chunks[183]! = #[51, 57, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f73933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 247, 3])

private theorem decode184 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 184 := by
  have native : chunks[184]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

private theorem decode185 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 185 := by
  have native : chunks[185]! = #[179, 180, 146, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x92b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 146, 0])

private theorem decode186 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 186 := by
  have native : chunks[186]! = #[206, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 146])

private theorem decode187 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 187 := by
  have native : chunks[187]! = #[179, 185, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 50, 1])

private theorem decode188 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 188 := by
  have native : chunks[188]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode189 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 189 := by
  have native : chunks[189]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode190 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 190 := by
  have native : chunks[190]! = #[179, 132, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f784b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 247, 3])

private theorem decode191 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 191 := by
  have native : chunks[191]! = #[51, 185, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f7b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 247, 3])

private theorem decode192 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 192 := by
  have native : chunks[192]! = #[38, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
    agrees (decoder #[38, 147])

private theorem decode193 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 193 := by
  have native : chunks[193]! = #[179, 52, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9334b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 147, 0])

private theorem decode194 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 194 := by
  have native : chunks[194]! = #[78, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 147])

private theorem decode195 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 195 := by
  have native : chunks[195]! = #[179, 57, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13339b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 51, 1])

private theorem decode196 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 196 := by
  have native : chunks[196]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode197 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 197 := by
  have native : chunks[197]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode198 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 198 := by
  have native : chunks[198]! = #[179, 4, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f804b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 248, 3])

private theorem decode199 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 199 := by
  have native : chunks[199]! = #[51, 57, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f83933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 248, 3])

def Product09Indexes : List Nat := [180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199]

theorem Product09Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product09Indexes) : Certificate m i := by
  simp only [Product09Indexes, List.mem_cons, List.not_mem_nil] at member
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

end Discv5.Imported.Secp256k1PointAffine.RISCV64
