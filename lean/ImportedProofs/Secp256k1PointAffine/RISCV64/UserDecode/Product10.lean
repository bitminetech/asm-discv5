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

private theorem decode200 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 200 := by
  have native : chunks[200]! = #[166, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 147])

private theorem decode201 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 201 := by
  have native : chunks[201]! = #[179, 180, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x93b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 147, 0])

private theorem decode202 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 202 := by
  have native : chunks[202]! = #[206, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 147])

private theorem decode203 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 203 := by
  have native : chunks[203]! = #[179, 185, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 51, 1])

private theorem decode204 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 204 := by
  have native : chunks[204]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode205 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 205 := by
  have native : chunks[205]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode206 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 206 := by
  have native : chunks[206]! = #[179, 132, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f884b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 248, 3])

private theorem decode207 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 207 := by
  have native : chunks[207]! = #[51, 185, 248, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f8b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 248, 3])

private theorem decode208 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 208 := by
  have native : chunks[208]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode209 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 209 := by
  have native : chunks[209]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode210 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 210 := by
  have native : chunks[210]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode211 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 211 := by
  have native : chunks[211]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode212 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 212 := by
  have native : chunks[212]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode213 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 213 := by
  have native : chunks[213]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode214 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 214 := by
  have native : chunks[214]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode215 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 215 := by
  have native : chunks[215]! = #[51, 191, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13ebf33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 191, 62, 1])

private theorem decode216 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 216 := by
  have native : chunks[216]! = #[128, 114] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7280#16) in m under profile as callerInstruction
    agrees (decoder #[128, 114])

private theorem decode217 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 217 := by
  have native : chunks[217]! = #[51, 132, 130, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2828433#32) in m under profile as callerInstruction
    agrees (decoder #[51, 132, 130, 2])

private theorem decode218 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 218 := by
  have native : chunks[218]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode219 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 219 := by
  have native : chunks[219]! = #[132, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6284#16) in m under profile as callerInstruction
    agrees (decoder #[132, 98])

def Product10Indexes : List Nat := [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219]

theorem Product10Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product10Indexes) : Certificate m i := by
  simp only [Product10Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode200 m profile
  · exact decode201 m profile
  · exact decode202 m profile
  · exact decode203 m profile
  · exact decode204 m profile
  · exact decode205 m profile
  · exact decode206 m profile
  · exact decode207 m profile
  · exact decode208 m profile
  · exact decode209 m profile
  · exact decode210 m profile
  · exact decode211 m profile
  · exact decode212 m profile
  · exact decode213 m profile
  · exact decode214 m profile
  · exact decode215 m profile
  · exact decode216 m profile
  · exact decode217 m profile
  · exact decode218 m profile
  · exact decode219 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
