import ImportedProofs.Secp256k1PointAdd.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 128 := by
  have native : instructions[128]! = #[140, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x28c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 2])

private theorem decode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 129 := by
  have native : instructions[129]! = #[144, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1290#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 18])

private theorem decode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 130 := by
  have native : instructions[130]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 131 := by
  have native : instructions[131]! = #[239, 0, 240, 32] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x20f000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 240, 32])

private theorem decode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 132 := by
  have native : instructions[132]! = #[136, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 18])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : instructions[133]! = #[138, 133] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[138, 133])

private theorem decode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 134 := by
  have native : instructions[134]! = #[144, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x90#16) in m under profile as callerInstruction
    agrees (decodeChunk #[144, 0])

private theorem decode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 135 := by
  have native : instructions[135]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 136 := by
  have native : instructions[136]! = #[239, 0, 48, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x113000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 48, 17])

private theorem decode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 137 := by
  have native : instructions[137]! = #[8, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x308#16) in m under profile as callerInstruction
    agrees (decodeChunk #[8, 3])

private theorem decode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 138 := by
  have native : instructions[138]! = #[140, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 16])

private theorem decode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 139 := by
  have native : instructions[139]! = #[16, 17] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1110#16) in m under profile as callerInstruction
    agrees (decodeChunk #[16, 17])

private theorem decode140 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 140 := by
  have native : instructions[140]! = #[238, 134] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x86ee#16) in m under profile as callerInstruction
    agrees (decodeChunk #[238, 134])

private theorem decode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 141 := by
  have native : instructions[141]! = #[239, 0, 112, 16] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x107000ef#32) in m under profile as callerInstruction
    agrees (decodeChunk #[239, 0, 112, 16])

private theorem decode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 142 := by
  have native : instructions[142]! = #[136, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
    agrees (decodeChunk #[136, 18])

private theorem decode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 143 := by
  have native : instructions[143]! = #[140, 18] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x128c#16) in m under profile as callerInstruction
    agrees (decodeChunk #[140, 18])

def Wrapper08Indexes : List Nat := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]

theorem Wrapper08Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper08Indexes) : Certificate m i := by
  simp only [Wrapper08Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode140 m profile
  · exact decode141 m profile
  · exact decode142 m profile
  · exact decode143 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAdd.RISCV64
