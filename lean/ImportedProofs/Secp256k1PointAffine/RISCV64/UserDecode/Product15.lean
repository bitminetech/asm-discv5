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

private theorem decode300 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 300 := by
  have native : chunks[300]! = #[51, 132, 130, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2828433#32) in m under profile as callerInstruction
    agrees (decoder #[51, 132, 130, 2])

private theorem decode301 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 301 := by
  have native : chunks[301]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode302 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 302 := by
  have native : chunks[302]! = #[132, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6284#16) in m under profile as callerInstruction
    agrees (decoder #[132, 98])

private theorem decode303 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 303 := by
  have native : chunks[303]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode304 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 304 := by
  have native : chunks[304]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode305 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 305 := by
  have native : chunks[305]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

private theorem decode306 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 306 := by
  have native : chunks[306]! = #[179, 180, 146, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x92b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 146, 0])

private theorem decode307 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 307 := by
  have native : chunks[307]! = #[206, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 146])

private theorem decode308 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 308 := by
  have native : chunks[308]! = #[179, 185, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 50, 1])

private theorem decode309 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 309 := by
  have native : chunks[309]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode310 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 310 := by
  have native : chunks[310]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode311 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 311 := by
  have native : chunks[311]! = #[132, 102] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6684#16) in m under profile as callerInstruction
    agrees (decoder #[132, 102])

private theorem decode312 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 312 := by
  have native : chunks[312]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode313 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 313 := by
  have native : chunks[313]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode314 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 314 := by
  have native : chunks[314]! = #[38, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
    agrees (decoder #[38, 147])

private theorem decode315 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 315 := by
  have native : chunks[315]! = #[179, 52, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9334b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 147, 0])

private theorem decode316 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 316 := by
  have native : chunks[316]! = #[78, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 147])

private theorem decode317 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 317 := by
  have native : chunks[317]! = #[179, 57, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13339b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 51, 1])

private theorem decode318 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 318 := by
  have native : chunks[318]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode319 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 319 := by
  have native : chunks[319]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

def Product15Indexes : List Nat := [300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319]

theorem Product15Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product15Indexes) : Certificate m i := by
  simp only [Product15Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode300 m profile
  · exact decode301 m profile
  · exact decode302 m profile
  · exact decode303 m profile
  · exact decode304 m profile
  · exact decode305 m profile
  · exact decode306 m profile
  · exact decode307 m profile
  · exact decode308 m profile
  · exact decode309 m profile
  · exact decode310 m profile
  · exact decode311 m profile
  · exact decode312 m profile
  · exact decode313 m profile
  · exact decode314 m profile
  · exact decode315 m profile
  · exact decode316 m profile
  · exact decode317 m profile
  · exact decode318 m profile
  · exact decode319 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
