import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .exponentiate
private abbrev decoder := (familyAt 0).decoder .exponentiate
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode20 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 20 := by
  have native : chunks[20]! = #[22, 228] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe416#16) in m under profile as callerInstruction
    agrees (decoder #[22, 228])

private theorem decode21 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 21 := by
  have native : chunks[21]! = #[131, 178, 5, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0105b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 5, 1])

private theorem decode22 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 22 := by
  have native : chunks[22]! = #[22, 232] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe816#16) in m under profile as callerInstruction
    agrees (decoder #[22, 232])

private theorem decode23 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 23 := by
  have native : chunks[23]! = #[131, 178, 133, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0185b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 133, 1])

private theorem decode24 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 24 := by
  have native : chunks[24]! = #[22, 236] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xec16#16) in m under profile as callerInstruction
    agrees (decoder #[22, 236])

private theorem decode25 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 25 := by
  have native : chunks[25]! = #[131, 178, 137, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0289b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 137, 2])

private theorem decode26 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 26 := by
  have native : chunks[26]! = #[22, 240] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
    agrees (decoder #[22, 240])

private theorem decode27 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 27 := by
  have native : chunks[27]! = #[131, 178, 9, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0309b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 9, 3])

private theorem decode28 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 28 := by
  have native : chunks[28]! = #[22, 244] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
    agrees (decoder #[22, 244])

private theorem decode29 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 29 := by
  have native : chunks[29]! = #[131, 178, 137, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0389b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 137, 3])

private theorem decode30 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 30 := by
  have native : chunks[30]! = #[22, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
    agrees (decoder #[22, 248])

private theorem decode31 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 31 := by
  have native : chunks[31]! = #[131, 178, 9, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0409b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 9, 4])

private theorem decode32 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 32 := by
  have native : chunks[32]! = #[22, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
    agrees (decoder #[22, 252])

private theorem decode33 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 33 := by
  have native : chunks[33]! = #[19, 10, 240, 15] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0ff00a13#32) in m under profile as callerInstruction
    agrees (decoder #[19, 10, 240, 15])

private theorem decode34 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 34 := by
  have native : chunks[34]! = #[8, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
    agrees (decoder #[8, 16])

private theorem decode35 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 35 := by
  have native : chunks[35]! = #[12, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
    agrees (decoder #[12, 16])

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
  have native : chunks[37]! = #[206, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 134])

private theorem decode38 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 38 := by
  have native : chunks[38]! = #[239, 0, 32, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x072000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 32, 7])

private theorem decode39 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 39 := by
  have native : chunks[39]! = #[147, 82, 106, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x006a5293#32) in m under profile as callerInstruction
    agrees (decoder #[147, 82, 106, 0])

def Power01Indexes : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

theorem Power01Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Power01Indexes) : Certificate m i := by
  simp only [Power01Indexes, List.mem_cons, List.not_mem_nil] at member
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
