import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode128 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 128 := by
  have native : instructions[128]! = #[17, 69] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x4511#16) in m under profile as callerInstruction
    agrees (decodeChunk #[17, 69])

private theorem decode129 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 129 := by
  have native : instructions[129]! = #[99, 135, 2, 24] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18028763#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 135, 2, 24])

private theorem decode130 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 130 := by
  have native : instructions[130]! = #[58, 224] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe03a#16) in m under profile as callerInstruction
    agrees (decodeChunk #[58, 224])

private theorem decode131 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 131 := by
  have native : instructions[131]! = #[62, 228] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe43e#16) in m under profile as callerInstruction
    agrees (decodeChunk #[62, 228])

private theorem decode132 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 132 := by
  have native : instructions[132]! = #[66, 232] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe842#16) in m under profile as callerInstruction
    agrees (decodeChunk #[66, 232])

private theorem decode133 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 133 := by
  have native : instructions[133]! = #[70, 236] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xec46#16) in m under profile as callerInstruction
    agrees (decodeChunk #[70, 236])

private theorem decode134 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 134 := by
  have native : instructions[134]! = #[23, 51, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3317#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 51, 0, 0])

private theorem decode135 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 135 := by
  have native : instructions[135]! = #[19, 3, 35, 196] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc4230313#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 3, 35, 196])

private theorem decode136 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 136 := by
  have native : instructions[136]! = #[131, 50, 3, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x33283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 0])

private theorem decode137 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 137 := by
  have native : instructions[137]! = #[22, 240] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 240])

private theorem decode138 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 138 := by
  have native : instructions[138]! = #[131, 50, 131, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 0])

private theorem decode139 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 139 := by
  have native : instructions[139]! = #[22, 244] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 244])

private theorem decode140 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 140 := by
  have native : instructions[140]! = #[131, 50, 3, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 1])

private theorem decode141 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 141 := by
  have native : instructions[141]! = #[22, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 248])

private theorem decode142 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 142 := by
  have native : instructions[142]! = #[131, 50, 131, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 1])

private theorem decode143 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 143 := by
  have native : instructions[143]! = #[22, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 252])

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

end Discv5.Imported.Secp256k1PublicKey.RISCV64
