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

private theorem decode280 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 280 := by
  have native : chunks[280]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode281 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 281 := by
  have native : chunks[281]! = #[179, 4, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f804b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 248, 3])

private theorem decode282 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 282 := by
  have native : chunks[282]! = #[51, 57, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f83933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 248, 3])

private theorem decode283 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 283 := by
  have native : chunks[283]! = #[166, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 147])

private theorem decode284 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 284 := by
  have native : chunks[284]! = #[179, 180, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x93b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 147, 0])

private theorem decode285 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 285 := by
  have native : chunks[285]! = #[206, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 147])

private theorem decode286 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 286 := by
  have native : chunks[286]! = #[179, 185, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 51, 1])

private theorem decode287 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 287 := by
  have native : chunks[287]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode288 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 288 := by
  have native : chunks[288]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode289 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 289 := by
  have native : chunks[289]! = #[179, 132, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f884b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 248, 3])

private theorem decode290 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 290 := by
  have native : chunks[290]! = #[51, 185, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f8b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 248, 3])

private theorem decode291 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 291 := by
  have native : chunks[291]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode292 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 292 := by
  have native : chunks[292]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode293 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 293 := by
  have native : chunks[293]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode294 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 294 := by
  have native : chunks[294]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode295 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 295 := by
  have native : chunks[295]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode296 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 296 := by
  have native : chunks[296]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode297 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 297 := by
  have native : chunks[297]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode298 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 298 := by
  have native : chunks[298]! = #[51, 191, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13ebf33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 191, 62, 1])

private theorem decode299 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 299 := by
  have native : chunks[299]! = #[128, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7280#16) in m under profile as callerInstruction
    agrees (decoder #[128, 114])

def Product14Indexes : List Nat := [280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299]

theorem Product14Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product14Indexes) : Certificate m i := by
  simp only [Product14Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode280 m profile
  · exact decode281 m profile
  · exact decode282 m profile
  · exact decode283 m profile
  · exact decode284 m profile
  · exact decode285 m profile
  · exact decode286 m profile
  · exact decode287 m profile
  · exact decode288 m profile
  · exact decode289 m profile
  · exact decode290 m profile
  · exact decode291 m profile
  · exact decode292 m profile
  · exact decode293 m profile
  · exact decode294 m profile
  · exact decode295 m profile
  · exact decode296 m profile
  · exact decode297 m profile
  · exact decode298 m profile
  · exact decode299 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
