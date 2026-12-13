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

private theorem decode260 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 260 := by
  have native : chunks[260]! = #[242, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x83f2#16) in m under profile as callerInstruction
    agrees (decoder #[242, 131])

private theorem decode261 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 261 := by
  have native : chunks[261]! = #[118, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e76#16) in m under profile as callerInstruction
    agrees (decoder #[118, 142])

private theorem decode262 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 262 := by
  have native : chunks[262]! = #[250, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8efa#16) in m under profile as callerInstruction
    agrees (decoder #[250, 142])

private theorem decode263 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 263 := by
  have native : chunks[263]! = #[131, 63, 134, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1863f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 63, 134, 1])

private theorem decode264 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 264 := by
  have native : chunks[264]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode265 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 265 := by
  have native : chunks[265]! = #[179, 4, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f704b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 247, 3])

private theorem decode266 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 266 := by
  have native : chunks[266]! = #[51, 57, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f73933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 247, 3])

private theorem decode267 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 267 := by
  have native : chunks[267]! = #[166, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 146])

private theorem decode268 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 268 := by
  have native : chunks[268]! = #[179, 180, 146, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x92b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 146, 0])

private theorem decode269 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 269 := by
  have native : chunks[269]! = #[206, 146] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 146])

private theorem decode270 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 270 := by
  have native : chunks[270]! = #[179, 185, 50, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x132b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 50, 1])

private theorem decode271 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 271 := by
  have native : chunks[271]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode272 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 272 := by
  have native : chunks[272]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode273 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 273 := by
  have native : chunks[273]! = #[179, 132, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f784b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 132, 247, 3])

private theorem decode274 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 274 := by
  have native : chunks[274]! = #[51, 185, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f7b933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 185, 247, 3])

private theorem decode275 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 275 := by
  have native : chunks[275]! = #[38, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
    agrees (decoder #[38, 147])

private theorem decode276 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 276 := by
  have native : chunks[276]! = #[179, 52, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9334b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 147, 0])

private theorem decode277 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 277 := by
  have native : chunks[277]! = #[78, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 147])

private theorem decode278 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 278 := by
  have native : chunks[278]! = #[179, 57, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13339b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 51, 1])

private theorem decode279 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 279 := by
  have native : chunks[279]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

def Product13Indexes : List Nat := [260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279]

theorem Product13Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product13Indexes) : Certificate m i := by
  simp only [Product13Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode260 m profile
  · exact decode261 m profile
  · exact decode262 m profile
  · exact decode263 m profile
  · exact decode264 m profile
  · exact decode265 m profile
  · exact decode266 m profile
  · exact decode267 m profile
  · exact decode268 m profile
  · exact decode269 m profile
  · exact decode270 m profile
  · exact decode271 m profile
  · exact decode272 m profile
  · exact decode273 m profile
  · exact decode274 m profile
  · exact decode275 m profile
  · exact decode276 m profile
  · exact decode277 m profile
  · exact decode278 m profile
  · exact decode279 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
