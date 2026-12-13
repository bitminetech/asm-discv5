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

private theorem decode40 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 40 := by
  have native : chunks[40]! = #[142, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x028e#16) in m under profile as callerInstruction
    agrees (decoder #[142, 2])

private theorem decode41 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 41 := by
  have native : chunks[41]! = #[202, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 146])

private theorem decode42 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 42 := by
  have native : chunks[42]! = #[131, 178, 2, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0002b283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 2, 0])

private theorem decode43 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 43 := by
  have native : chunks[43]! = #[179, 210, 66, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0142d2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 210, 66, 1])

private theorem decode44 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 44 := by
  have native : chunks[44]! = #[147, 242, 18, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0012f293#32) in m under profile as callerInstruction
    agrees (decoder #[147, 242, 18, 0])

private theorem decode45 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 45 := by
  have native : chunks[45]! = #[99, 136, 2, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00028863#32) in m under profile as callerInstruction
    agrees (decoder #[99, 136, 2, 0])

private theorem decode46 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 46 := by
  have native : chunks[46]! = #[8, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
    agrees (decoder #[8, 16])

private theorem decode47 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 47 := by
  have native : chunks[47]! = #[12, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
    agrees (decoder #[12, 16])

private theorem decode48 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 48 := by
  have native : chunks[48]! = #[10, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x860a#16) in m under profile as callerInstruction
    agrees (decoder #[10, 134])

private theorem decode49 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 49 := by
  have native : chunks[49]! = #[206, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 134])

private theorem decode50 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 50 := by
  have native : chunks[50]! = #[239, 0, 224, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x04e000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 224, 4])

private theorem decode51 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 51 := by
  have native : chunks[51]! = #[125, 26] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1a7d#16) in m under profile as callerInstruction
    agrees (decoder #[125, 26])

private theorem decode52 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 52 := by
  have native : chunks[52]! = #[227, 87, 10, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xfc0a57e3#32) in m under profile as callerInstruction
    agrees (decoder #[227, 87, 10, 252])

private theorem decode53 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 53 := by
  have native : chunks[53]! = #[130, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7282#16) in m under profile as callerInstruction
    agrees (decoder #[130, 114])

private theorem decode54 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 54 := by
  have native : chunks[54]! = #[35, 176, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0054b023#32) in m under profile as callerInstruction
    agrees (decoder #[35, 176, 84, 0])

private theorem decode55 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 55 := by
  have native : chunks[55]! = #[162, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 114])

private theorem decode56 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 56 := by
  have native : chunks[56]! = #[35, 180, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0054b423#32) in m under profile as callerInstruction
    agrees (decoder #[35, 180, 84, 0])

private theorem decode57 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 57 := by
  have native : chunks[57]! = #[194, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72c2#16) in m under profile as callerInstruction
    agrees (decoder #[194, 114])

private theorem decode58 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 58 := by
  have native : chunks[58]! = #[35, 184, 84, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0054b823#32) in m under profile as callerInstruction
    agrees (decoder #[35, 184, 84, 0])

private theorem decode59 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 59 := by
  have native : chunks[59]! = #[226, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x72e2#16) in m under profile as callerInstruction
    agrees (decoder #[226, 114])

def Power02Indexes : List Nat := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]

theorem Power02Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Power02Indexes) : Certificate m i := by
  simp only [Power02Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode40 m profile
  · exact decode41 m profile
  · exact decode42 m profile
  · exact decode43 m profile
  · exact decode44 m profile
  · exact decode45 m profile
  · exact decode46 m profile
  · exact decode47 m profile
  · exact decode48 m profile
  · exact decode49 m profile
  · exact decode50 m profile
  · exact decode51 m profile
  · exact decode52 m profile
  · exact decode53 m profile
  · exact decode54 m profile
  · exact decode55 m profile
  · exact decode56 m profile
  · exact decode57 m profile
  · exact decode58 m profile
  · exact decode59 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
