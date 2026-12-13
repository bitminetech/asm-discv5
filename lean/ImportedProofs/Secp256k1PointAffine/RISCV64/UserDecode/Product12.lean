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

private theorem decode240 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 240 := by
  have native : chunks[240]! = #[166, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 147])

private theorem decode241 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 241 := by
  have native : chunks[241]! = #[179, 180, 147, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x93b4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 147, 0])

private theorem decode242 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 242 := by
  have native : chunks[242]! = #[206, 147] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
    agrees (decoder #[206, 147])

private theorem decode243 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 243 := by
  have native : chunks[243]! = #[179, 185, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 51, 1])

private theorem decode244 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 244 := by
  have native : chunks[244]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode245 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 245 := by
  have native : chunks[245]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode246 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 246 := by
  have native : chunks[246]! = #[132, 110] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
    agrees (decoder #[132, 110])

private theorem decode247 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 247 := by
  have native : chunks[247]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode248 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 248 := by
  have native : chunks[248]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode249 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 249 := by
  have native : chunks[249]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode250 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 250 := by
  have native : chunks[250]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode251 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 251 := by
  have native : chunks[251]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode252 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 252 := by
  have native : chunks[252]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode253 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 253 := by
  have native : chunks[253]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode254 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 254 := by
  have native : chunks[254]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode255 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 255 := by
  have native : chunks[255]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode256 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 256 := by
  have native : chunks[256]! = #[179, 180, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13eb4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 62, 1])

private theorem decode257 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 257 := by
  have native : chunks[257]! = #[38, 159] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9f26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 159])

private theorem decode258 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 258 := by
  have native : chunks[258]! = #[154, 130] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x829a#16) in m under profile as callerInstruction
    agrees (decoder #[154, 130])

private theorem decode259 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 259 := by
  have native : chunks[259]! = #[30, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x831e#16) in m under profile as callerInstruction
    agrees (decoder #[30, 131])

def Product12Indexes : List Nat := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259]

theorem Product12Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product12Indexes) : Certificate m i := by
  simp only [Product12Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode240 m profile
  · exact decode241 m profile
  · exact decode242 m profile
  · exact decode243 m profile
  · exact decode244 m profile
  · exact decode245 m profile
  · exact decode246 m profile
  · exact decode247 m profile
  · exact decode248 m profile
  · exact decode249 m profile
  · exact decode250 m profile
  · exact decode251 m profile
  · exact decode252 m profile
  · exact decode253 m profile
  · exact decode254 m profile
  · exact decode255 m profile
  · exact decode256 m profile
  · exact decode257 m profile
  · exact decode258 m profile
  · exact decode259 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
