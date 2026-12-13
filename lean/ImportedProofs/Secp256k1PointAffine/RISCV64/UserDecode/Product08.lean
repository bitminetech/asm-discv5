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

private theorem decode160 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 160 := by
  have native : chunks[160]! = #[179, 185, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133b9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 185, 51, 1])

private theorem decode161 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 161 := by
  have native : chunks[161]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode162 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 162 := by
  have native : chunks[162]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode163 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 163 := by
  have native : chunks[163]! = #[132, 110] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
    agrees (decoder #[132, 110])

private theorem decode164 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 164 := by
  have native : chunks[164]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode165 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 165 := by
  have native : chunks[165]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode166 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 166 := by
  have native : chunks[166]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode167 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 167 := by
  have native : chunks[167]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode168 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 168 := by
  have native : chunks[168]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode169 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 169 := by
  have native : chunks[169]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode170 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 170 := by
  have native : chunks[170]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode171 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 171 := by
  have native : chunks[171]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode172 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 172 := by
  have native : chunks[172]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode173 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 173 := by
  have native : chunks[173]! = #[179, 180, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13eb4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 62, 1])

private theorem decode174 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 174 := by
  have native : chunks[174]! = #[38, 159] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9f26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 159])

private theorem decode175 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 175 := by
  have native : chunks[175]! = #[154, 130] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x829a#16) in m under profile as callerInstruction
    agrees (decoder #[154, 130])

private theorem decode176 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 176 := by
  have native : chunks[176]! = #[30, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x831e#16) in m under profile as callerInstruction
    agrees (decoder #[30, 131])

private theorem decode177 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 177 := by
  have native : chunks[177]! = #[242, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x83f2#16) in m under profile as callerInstruction
    agrees (decoder #[242, 131])

private theorem decode178 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 178 := by
  have native : chunks[178]! = #[118, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e76#16) in m under profile as callerInstruction
    agrees (decoder #[118, 142])

private theorem decode179 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 179 := by
  have native : chunks[179]! = #[250, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8efa#16) in m under profile as callerInstruction
    agrees (decoder #[250, 142])

def Product08Indexes : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]

theorem Product08Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product08Indexes) : Certificate m i := by
  simp only [Product08Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode160 m profile
  · exact decode161 m profile
  · exact decode162 m profile
  · exact decode163 m profile
  · exact decode164 m profile
  · exact decode165 m profile
  · exact decode166 m profile
  · exact decode167 m profile
  · exact decode168 m profile
  · exact decode169 m profile
  · exact decode170 m profile
  · exact decode171 m profile
  · exact decode172 m profile
  · exact decode173 m profile
  · exact decode174 m profile
  · exact decode175 m profile
  · exact decode176 m profile
  · exact decode177 m profile
  · exact decode178 m profile
  · exact decode179 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
