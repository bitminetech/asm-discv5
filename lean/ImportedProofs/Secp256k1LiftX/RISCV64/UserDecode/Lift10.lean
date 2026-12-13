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

private theorem decode200 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 200 := by
  have native : chunks[200]! = #[2, 253] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfd02#16) in m under profile as callerInstruction
    agrees (decoder #[2, 253])

private theorem decode201 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 201 := by
  have native : chunks[201]! = #[136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
    agrees (decoder #[136, 0])

private theorem decode202 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 202 := by
  have native : chunks[202]! = #[12, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
    agrees (decoder #[12, 17])

private theorem decode203 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 203 := by
  have native : chunks[203]! = #[144, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0090#16) in m under profile as callerInstruction
    agrees (decoder #[144, 0])

private theorem decode204 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 204 := by
  have native : chunks[204]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode205 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 205 := by
  have native : chunks[205]! = #[239, 0, 112, 83] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x537000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 112, 83])

private theorem decode206 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 206 := by
  have native : chunks[206]! = #[134, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6286#16) in m under profile as callerInstruction
    agrees (decoder #[134, 98])

private theorem decode207 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 207 := by
  have native : chunks[207]! = #[35, 176, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254b023#32) in m under profile as callerInstruction
    agrees (decoder #[35, 176, 84, 2])

private theorem decode208 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 208 := by
  have native : chunks[208]! = #[166, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 98])

private theorem decode209 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 209 := by
  have native : chunks[209]! = #[35, 180, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254b423#32) in m under profile as callerInstruction
    agrees (decoder #[35, 180, 84, 2])

private theorem decode210 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 210 := by
  have native : chunks[210]! = #[198, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62c6#16) in m under profile as callerInstruction
    agrees (decoder #[198, 98])

private theorem decode211 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 211 := by
  have native : chunks[211]! = #[35, 184, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254b823#32) in m under profile as callerInstruction
    agrees (decoder #[35, 184, 84, 2])

private theorem decode212 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 212 := by
  have native : chunks[212]! = #[230, 98] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x62e6#16) in m under profile as callerInstruction
    agrees (decoder #[230, 98])

private theorem decode213 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 213 := by
  have native : chunks[213]! = #[35, 188, 84, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0254bc23#32) in m under profile as callerInstruction
    agrees (decoder #[35, 188, 84, 2])

private theorem decode214 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 214 := by
  have native : chunks[214]! = #[131, 178, 141, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x028db283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 141, 2])

private theorem decode215 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 215 := by
  have native : chunks[215]! = #[35, 176, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454b023#32) in m under profile as callerInstruction
    agrees (decoder #[35, 176, 84, 4])

private theorem decode216 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 216 := by
  have native : chunks[216]! = #[131, 178, 13, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x030db283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 13, 3])

private theorem decode217 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 217 := by
  have native : chunks[217]! = #[35, 180, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454b423#32) in m under profile as callerInstruction
    agrees (decoder #[35, 180, 84, 4])

private theorem decode218 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 218 := by
  have native : chunks[218]! = #[131, 178, 141, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x038db283#32) in m under profile as callerInstruction
    agrees (decoder #[131, 178, 141, 3])

private theorem decode219 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 219 := by
  have native : chunks[219]! = #[35, 184, 84, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0454b823#32) in m under profile as callerInstruction
    agrees (decoder #[35, 184, 84, 4])

def Lift10Indexes : List Nat := [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219]

theorem Lift10Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift10Indexes) : Certificate m i := by
  simp only [Lift10Indexes, List.mem_cons, List.not_mem_nil] at member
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

end Discv5.Imported.Secp256k1LiftX.RISCV64
