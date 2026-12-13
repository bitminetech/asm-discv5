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

private theorem decode120 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 120 := by
  have native : chunks[120]! = #[51, 14, 104, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40680e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 14, 104, 64])

private theorem decode121 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 121 := by
  have native : chunks[121]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x005e3e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 62, 94, 0])

private theorem decode122 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 122 := by
  have native : chunks[122]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01c3e2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 226, 195, 1])

private theorem decode123 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 123 := by
  have native : chunks[123]! = #[3, 179, 141, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x018db303#32) in m under profile as callerInstruction
    agrees (decoder #[3, 179, 141, 1])

private theorem decode124 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 124 := by
  have native : chunks[124]! = #[179, 179, 104, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x0068b3b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 179, 104, 0])

private theorem decode125 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 125 := by
  have native : chunks[125]! = #[51, 142, 104, 64] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x40688e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 142, 104, 64])

private theorem decode126 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 126 := by
  have native : chunks[126]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x005e3e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 62, 94, 0])

private theorem decode127 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 127 := by
  have native : chunks[127]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x01c3e2b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 226, 195, 1])

private theorem decode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 128 := by
  have native : chunks[128]! = #[21, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4515#16) in m under profile as callerInstruction
    agrees (decoder #[21, 69])

private theorem decode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 129 := by
  have native : chunks[129]! = #[99, 129, 2, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10028163#32) in m under profile as callerInstruction
    agrees (decoder #[99, 129, 2, 16])

private theorem decode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 130 := by
  have native : chunks[130]! = #[58, 224] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe03a#16) in m under profile as callerInstruction
    agrees (decoder #[58, 224])

private theorem decode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 131 := by
  have native : chunks[131]! = #[62, 228] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe43e#16) in m under profile as callerInstruction
    agrees (decoder #[62, 228])

private theorem decode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 132 := by
  have native : chunks[132]! = #[66, 232] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe842#16) in m under profile as callerInstruction
    agrees (decoder #[66, 232])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : chunks[133]! = #[70, 236] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xec46#16) in m under profile as callerInstruction
    agrees (decoder #[70, 236])

private theorem decode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 134 := by
  have native : chunks[134]! = #[38, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8526#16) in m under profile as callerInstruction
    agrees (decoder #[38, 133])

private theorem decode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 135 := by
  have native : chunks[135]! = #[138, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
    agrees (decoder #[138, 133])

private theorem decode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 136 := by
  have native : chunks[136]! = #[19, 134, 141, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x048d8613#32) in m under profile as callerInstruction
    agrees (decoder #[19, 134, 141, 4])

private theorem decode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 137 := by
  have native : chunks[137]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 138 := by
  have native : chunks[138]! = #[239, 0, 80, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x075000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 80, 7])

private theorem decode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 139 := by
  have native : chunks[139]! = #[8, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
    agrees (decoder #[8, 16])

def Lift06Indexes : List Nat := [120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139]

theorem Lift06Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift06Indexes) : Certificate m i := by
  simp only [Lift06Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode120 m profile
  · exact decode121 m profile
  · exact decode122 m profile
  · exact decode123 m profile
  · exact decode124 m profile
  · exact decode125 m profile
  · exact decode126 m profile
  · exact decode127 m profile
  · exact decode128 m profile
  · exact decode129 m profile
  · exact decode130 m profile
  · exact decode131 m profile
  · exact decode132 m profile
  · exact decode133 m profile
  · exact decode134 m profile
  · exact decode135 m profile
  · exact decode136 m profile
  · exact decode137 m profile
  · exact decode138 m profile
  · exact decode139 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
