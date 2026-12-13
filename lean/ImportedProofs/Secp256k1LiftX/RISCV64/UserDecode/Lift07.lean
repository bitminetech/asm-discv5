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

private theorem decode140 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 140 := by
  have native : chunks[140]! = #[166, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x85a6#16) in m under profile as callerInstruction
    agrees (decoder #[166, 133])

private theorem decode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 141 := by
  have native : chunks[141]! = #[38, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8626#16) in m under profile as callerInstruction
    agrees (decoder #[38, 134])

private theorem decode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 142 := by
  have native : chunks[142]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 143 := by
  have native : chunks[143]! = #[239, 0, 144, 6] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x069000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 144, 6])

private theorem decode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 144 := by
  have native : chunks[144]! = #[8, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
    agrees (decoder #[8, 16])

private theorem decode145 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 145 := by
  have native : chunks[145]! = #[12, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
    agrees (decoder #[12, 16])

private theorem decode146 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 146 := by
  have native : chunks[146]! = #[38, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8626#16) in m under profile as callerInstruction
    agrees (decoder #[38, 134])

private theorem decode147 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 147 := by
  have native : chunks[147]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode148 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 148 := by
  have native : chunks[148]! = #[239, 0, 208, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x05d000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 208, 5])

private theorem decode149 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 149 := by
  have native : chunks[149]! = #[8, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
    agrees (decoder #[8, 16])

private theorem decode150 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 150 := by
  have native : chunks[150]! = #[12, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
    agrees (decoder #[12, 16])

private theorem decode151 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 151 := by
  have native : chunks[151]! = #[23, 22, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00001617#32) in m under profile as callerInstruction
    agrees (decoder #[23, 22, 0, 0])

private theorem decode152 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 152 := by
  have native : chunks[152]! = #[19, 6, 198, 251] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xfbc60613#32) in m under profile as callerInstruction
    agrees (decoder #[19, 6, 198, 251])

private theorem decode153 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 153 := by
  have native : chunks[153]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

private theorem decode154 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 154 := by
  have native : chunks[154]! = #[239, 0, 176, 76] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x4cb000ef#32) in m under profile as callerInstruction
    agrees (decoder #[239, 0, 176, 76])

private theorem decode155 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 155 := by
  have native : chunks[155]! = #[136, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
    agrees (decoder #[136, 0])

private theorem decode156 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 156 := by
  have native : chunks[156]! = #[12, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
    agrees (decoder #[12, 16])

private theorem decode157 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 157 := by
  have native : chunks[157]! = #[23, 22, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x00001617#32) in m under profile as callerInstruction
    agrees (decoder #[23, 22, 0, 0])

private theorem decode158 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 158 := by
  have native : chunks[158]! = #[19, 6, 166, 254] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xfea60613#32) in m under profile as callerInstruction
    agrees (decoder #[19, 6, 166, 254])

private theorem decode159 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 159 := by
  have native : chunks[159]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decoder #[238, 134])

def Lift07Indexes : List Nat := [140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]

theorem Lift07Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Lift07Indexes) : Certificate m i := by
  simp only [Lift07Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode140 m profile
  · exact decode141 m profile
  · exact decode142 m profile
  · exact decode143 m profile
  · exact decode144 m profile
  · exact decode145 m profile
  · exact decode146 m profile
  · exact decode147 m profile
  · exact decode148 m profile
  · exact decode149 m profile
  · exact decode150 m profile
  · exact decode151 m profile
  · exact decode152 m profile
  · exact decode153 m profile
  · exact decode154 m profile
  · exact decode155 m profile
  · exact decode156 m profile
  · exact decode157 m profile
  · exact decode158 m profile
  · exact decode159 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1LiftX.RISCV64
