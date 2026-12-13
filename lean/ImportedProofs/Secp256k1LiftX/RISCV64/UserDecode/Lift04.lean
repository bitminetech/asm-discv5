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

private theorem decode80 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 80 := by
  have native : chunks[80]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode81 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 81 := by
  have native : chunks[81]! = #[131, 79, 105, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01694f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 105, 1])

private theorem decode82 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 82 := by
  have native : chunks[82]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

private theorem decode83 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 83 := by
  have native : chunks[83]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode84 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 84 := by
  have native : chunks[84]! = #[131, 79, 121, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01794f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 121, 1])

private theorem decode85 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 85 := by
  have native : chunks[85]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

private theorem decode86 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 86 := by
  have native : chunks[86]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 7])

private theorem decode87 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 87 := by
  have native : chunks[87]! = #[131, 79, 137, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01894f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 137, 1])

private theorem decode88 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 88 := by
  have native : chunks[88]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 231, 247, 1])

private theorem decode89 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 89 := by
  have native : chunks[89]! = #[3, 71, 153, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01994703#32) in m under profile as callerInstruction
    agrees (decoder #[3, 71, 153, 1])

private theorem decode90 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 90 := by
  have native : chunks[90]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

private theorem decode91 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 91 := by
  have native : chunks[91]! = #[131, 79, 169, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01a94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 169, 1])

private theorem decode92 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 92 := by
  have native : chunks[92]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode93 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 93 := by
  have native : chunks[93]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

private theorem decode94 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 94 := by
  have native : chunks[94]! = #[131, 79, 185, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01b94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 185, 1])

private theorem decode95 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 95 := by
  have native : chunks[95]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode96 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 96 := by
  have native : chunks[96]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

private theorem decode97 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 97 := by
  have native : chunks[97]! = #[131, 79, 201, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01c94f83#32) in m under profile as callerInstruction
    agrees (decoder #[131, 79, 201, 1])

private theorem decode98 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 98 := by
  have native : chunks[98]! = #[51, 103, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
    agrees (decoder #[51, 103, 247, 1])

private theorem decode99 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 99 := by
  have native : chunks[99]! = #[34, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
    agrees (decoder #[34, 7])

def Lift04Indexes : List Nat := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]

theorem Lift04Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift04Indexes) : Certificate m i := by
  simp only [Lift04Indexes, List.mem_cons, List.not_mem_nil] at member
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

end Discv5.Imported.Secp256k1LiftX.RISCV64
