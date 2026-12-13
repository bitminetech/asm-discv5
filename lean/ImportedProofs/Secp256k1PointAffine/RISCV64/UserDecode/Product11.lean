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

private theorem decode220 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 220 := by
  have native : chunks[220]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode221 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 221 := by
  have native : chunks[221]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode222 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 222 := by
  have native : chunks[222]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

private theorem decode223 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 223 := by
  have native : chunks[223]! = #[179, 180, 146, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x92b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 146, 0])

private theorem decode224 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 224 := by
  have native : chunks[224]! = #[206, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 146])

private theorem decode225 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 225 := by
  have native : chunks[225]! = #[179, 185, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 50, 1])

private theorem decode226 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 226 := by
  have native : chunks[226]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode227 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 227 := by
  have native : chunks[227]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode228 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 228 := by
  have native : chunks[228]! = #[132, 102] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6684#16) in m under profile as callerInstruction
    agrees (decoder #[132, 102])

private theorem decode229 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 229 := by
  have native : chunks[229]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode230 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 230 := by
  have native : chunks[230]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode231 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 231 := by
  have native : chunks[231]! = #[38, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
    agrees (decoder #[38, 147])

private theorem decode232 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 232 := by
  have native : chunks[232]! = #[179, 52, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9334b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 147, 0])

private theorem decode233 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 233 := by
  have native : chunks[233]! = #[78, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 147])

private theorem decode234 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 234 := by
  have native : chunks[234]! = #[179, 57, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13339b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 51, 1])

private theorem decode235 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 235 := by
  have native : chunks[235]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode236 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 236 := by
  have native : chunks[236]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode237 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 237 := by
  have native : chunks[237]! = #[132, 106] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6a84#16) in m under profile as callerInstruction
    agrees (decoder #[132, 106])

private theorem decode238 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 238 := by
  have native : chunks[238]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode239 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 239 := by
  have native : chunks[239]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

def Product11Indexes : List Nat := [220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]

theorem Product11Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product11Indexes) : Certificate m i := by
  simp only [Product11Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode220 m profile
  · exact decode221 m profile
  · exact decode222 m profile
  · exact decode223 m profile
  · exact decode224 m profile
  · exact decode225 m profile
  · exact decode226 m profile
  · exact decode227 m profile
  · exact decode228 m profile
  · exact decode229 m profile
  · exact decode230 m profile
  · exact decode231 m profile
  · exact decode232 m profile
  · exact decode233 m profile
  · exact decode234 m profile
  · exact decode235 m profile
  · exact decode236 m profile
  · exact decode237 m profile
  · exact decode238 m profile
  · exact decode239 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
