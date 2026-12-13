import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .wrapper
private abbrev decoder := (familyAt 0).decoder .wrapper
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 20 := by
  have native : chunks[20]! = #[2, 244] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf402#16) in m under profile as callerInstruction
    agrees (decoder #[2, 244])

private theorem decode21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 21 := by
  have native : chunks[21]! = #[2, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf802#16) in m under profile as callerInstruction
    agrees (decoder #[2, 248])

private theorem decode22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 22 := by
  have native : chunks[22]! = #[2, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc02#16) in m under profile as callerInstruction
    agrees (decoder #[2, 252])

private theorem decode23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 23 := by
  have native : chunks[23]! = #[10, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
    agrees (decoder #[10, 133])

private theorem decode24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 24 := by
  have native : chunks[24]! = #[147, 5, 9, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x04090593#32) in m under profile as callerInstruction
    agrees (decoder #[147, 5, 9, 4])

private theorem decode25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 25 := by
  have native : chunks[25]! = #[23, 22, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00001617#32) in m under profile as callerInstruction
    agrees (decoder #[23, 22, 0, 0])

private theorem decode26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 26 := by
  have native : chunks[26]! = #[19, 6, 6, 140] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x8c060613#32) in m under profile as callerInstruction
    agrees (decoder #[19, 6, 6, 140])

private theorem decode27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 27 := by
  have native : chunks[27]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 28 := by
  have native : chunks[28]! = #[239, 0, 224, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x05e000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 224, 5])

private theorem decode29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 29 := by
  have native : chunks[29]! = #[38, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8526#16) in m under profile as callerInstruction
    agrees (decoder #[38, 133])

private theorem decode30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 30 := by
  have native : chunks[30]! = #[202, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x85ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 133])

private theorem decode31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 31 := by
  have native : chunks[31]! = #[10, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x860a#16) in m under profile as callerInstruction
    agrees (decoder #[10, 134])

private theorem decode32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : chunks[32]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : chunks[33]! = #[239, 0, 32, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x122000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 32, 18])

private theorem decode34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : chunks[34]! = #[38, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8526#16) in m under profile as callerInstruction
    agrees (decoder #[38, 133])

private theorem decode35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : chunks[35]! = #[166, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x85a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 133])

private theorem decode36 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 36 := by
  have native : chunks[36]! = #[16, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1010#16) in m under profile as callerInstruction
    agrees (decoder #[16, 16])

private theorem decode37 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 37 := by
  have native : chunks[37]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : chunks[38]! = #[239, 0, 96, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x116000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 96, 17])

private theorem decode39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : chunks[39]! = #[19, 133, 4, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x02048513#32) in m under profile as callerInstruction
    agrees (decoder #[19, 133, 4, 2])

def Wrapper01Indexes : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

theorem Wrapper01Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper01Indexes) : Certificate m i := by
  simp only [Wrapper01Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode20 m profile
  · exact decode21 m profile
  · exact decode22 m profile
  · exact decode23 m profile
  · exact decode24 m profile
  · exact decode25 m profile
  · exact decode26 m profile
  · exact decode27 m profile
  · exact decode28 m profile
  · exact decode29 m profile
  · exact decode30 m profile
  · exact decode31 m profile
  · exact decode32 m profile
  · exact decode33 m profile
  · exact decode34 m profile
  · exact decode35 m profile
  · exact decode36 m profile
  · exact decode37 m profile
  · exact decode38 m profile
  · exact decode39 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
