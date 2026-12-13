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

private theorem decode80 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 80 := by
  have native : chunks[80]! = #[132, 110] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
    agrees (decoder #[132, 110])

private theorem decode81 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 81 := by
  have native : chunks[81]! = #[51, 57, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2943933#32) in m under profile as callerInstruction
    agrees (decoder #[51, 57, 148, 2])

private theorem decode82 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 82 := by
  have native : chunks[82]! = #[179, 4, 148, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x29404b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 148, 2])

private theorem decode83 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 83 := by
  have native : chunks[83]! = #[38, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 158])

private theorem decode84 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 84 := by
  have native : chunks[84]! = #[179, 52, 158, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x9e34b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 52, 158, 0])

private theorem decode85 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 85 := by
  have native : chunks[85]! = #[78, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
    agrees (decoder #[78, 158])

private theorem decode86 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 86 := by
  have native : chunks[86]! = #[179, 57, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e39b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 57, 62, 1])

private theorem decode87 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 87 := by
  have native : chunks[87]! = #[166, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 153])

private theorem decode88 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 88 := by
  have native : chunks[88]! = #[202, 153] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
    agrees (decoder #[202, 153])

private theorem decode89 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 89 := by
  have native : chunks[89]! = #[206, 158] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
    agrees (decoder #[206, 158])

private theorem decode90 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 90 := by
  have native : chunks[90]! = #[179, 180, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13eb4b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 180, 62, 1])

private theorem decode91 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 91 := by
  have native : chunks[91]! = #[38, 159] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x9f26#16) in m under profile as callerInstruction
    agrees (decoder #[38, 159])

private theorem decode92 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 92 := by
  have native : chunks[92]! = #[154, 130] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x829a#16) in m under profile as callerInstruction
    agrees (decoder #[154, 130])

private theorem decode93 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 93 := by
  have native : chunks[93]! = #[30, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x831e#16) in m under profile as callerInstruction
    agrees (decoder #[30, 131])

private theorem decode94 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 94 := by
  have native : chunks[94]! = #[242, 131] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x83f2#16) in m under profile as callerInstruction
    agrees (decoder #[242, 131])

private theorem decode95 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 95 := by
  have native : chunks[95]! = #[118, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8e76#16) in m under profile as callerInstruction
    agrees (decoder #[118, 142])

private theorem decode96 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 96 := by
  have native : chunks[96]! = #[250, 142] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8efa#16) in m under profile as callerInstruction
    agrees (decoder #[250, 142])

private theorem decode97 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 97 := by
  have native : chunks[97]! = #[131, 63, 134, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x863f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 63, 134, 0])

private theorem decode98 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 98 := by
  have native : chunks[98]! = #[129, 73] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
    agrees (decoder #[129, 73])

private theorem decode99 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 99 := by
  have native : chunks[99]! = #[179, 4, 247, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3f704b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 4, 247, 3])

def Product04Indexes : List Nat := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]

theorem Product04Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product04Indexes) : Certificate m i := by
  simp only [Product04Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode80 m profile
  · exact decode81 m profile
  · exact decode82 m profile
  · exact decode83 m profile
  · exact decode84 m profile
  · exact decode85 m profile
  · exact decode86 m profile
  · exact decode87 m profile
  · exact decode88 m profile
  · exact decode89 m profile
  · exact decode90 m profile
  · exact decode91 m profile
  · exact decode92 m profile
  · exact decode93 m profile
  · exact decode94 m profile
  · exact decode95 m profile
  · exact decode96 m profile
  · exact decode97 m profile
  · exact decode98 m profile
  · exact decode99 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
