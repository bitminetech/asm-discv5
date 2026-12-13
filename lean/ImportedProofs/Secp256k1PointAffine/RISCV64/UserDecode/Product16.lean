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

private theorem decode320 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 320 := by
  have native : chunks[320]! = #[132, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6a84#16) in m under profile as callerInstruction
    agrees (decoder #[132, 106])

private theorem decode321 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 321 := by
  have native : chunks[321]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode322 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 322 := by
  have native : chunks[322]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode323 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 323 := by
  have native : chunks[323]! = #[166, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 147])

private theorem decode324 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 324 := by
  have native : chunks[324]! = #[179, 180, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x93b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 147, 0])

private theorem decode325 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 325 := by
  have native : chunks[325]! = #[206, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 147])

private theorem decode326 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 326 := by
  have native : chunks[326]! = #[179, 185, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 51, 1])

private theorem decode327 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 327 := by
  have native : chunks[327]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode328 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 328 := by
  have native : chunks[328]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode329 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 329 := by
  have native : chunks[329]! = #[132, 110] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
    agrees (decoder #[132, 110])

private theorem decode330 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 330 := by
  have native : chunks[330]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode331 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 331 := by
  have native : chunks[331]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode332 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 332 := by
  have native : chunks[332]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode333 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 333 := by
  have native : chunks[333]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode334 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 334 := by
  have native : chunks[334]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode335 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 335 := by
  have native : chunks[335]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode336 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 336 := by
  have native : chunks[336]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode337 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 337 := by
  have native : chunks[337]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode338 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 338 := by
  have native : chunks[338]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode339 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 339 := by
  have native : chunks[339]! = #[179, 180, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13eb4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 62, 1])

def Product16Indexes : List Nat := [320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339]

theorem Product16Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product16Indexes) : Certificate m i := by
  simp only [Product16Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode320 m profile
  · exact decode321 m profile
  · exact decode322 m profile
  · exact decode323 m profile
  · exact decode324 m profile
  · exact decode325 m profile
  · exact decode326 m profile
  · exact decode327 m profile
  · exact decode328 m profile
  · exact decode329 m profile
  · exact decode330 m profile
  · exact decode331 m profile
  · exact decode332 m profile
  · exact decode333 m profile
  · exact decode334 m profile
  · exact decode335 m profile
  · exact decode336 m profile
  · exact decode337 m profile
  · exact decode338 m profile
  · exact decode339 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
