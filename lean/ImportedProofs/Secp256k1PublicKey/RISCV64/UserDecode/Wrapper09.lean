import ImportedProofs.Secp256k1PublicKey.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode144 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 144 := by
  have native : instructions[144]! = #[131, 50, 3, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 2])

private theorem decode145 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 145 := by
  have native : instructions[145]! = #[150, 224] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe096#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 224])

private theorem decode146 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 146 := by
  have native : instructions[146]! = #[131, 50, 131, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 2])

private theorem decode147 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 147 := by
  have native : instructions[147]! = #[150, 228] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe496#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 228])

private theorem decode148 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 148 := by
  have native : instructions[148]! = #[131, 50, 3, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 3])

private theorem decode149 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 149 := by
  have native : instructions[149]! = #[150, 232] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe896#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 232])

private theorem decode150 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 150 := by
  have native : instructions[150]! = #[131, 50, 131, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 3])

private theorem decode151 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 151 := by
  have native : instructions[151]! = #[150, 236] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xec96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 236])

private theorem decode152 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 152 := by
  have native : instructions[152]! = #[23, 51, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3317#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 51, 0, 0])

private theorem decode153 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 153 := by
  have native : instructions[153]! = #[19, 3, 163, 179] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xb3a30313#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 3, 163, 179])

private theorem decode154 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 154 := by
  have native : instructions[154]! = #[131, 50, 131, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 2])

private theorem decode155 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 155 := by
  have native : instructions[155]! = #[150, 240] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf096#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 240])

private theorem decode156 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 156 := by
  have native : instructions[156]! = #[131, 50, 3, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 3])

private theorem decode157 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 157 := by
  have native : instructions[157]! = #[150, 244] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf496#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 244])

private theorem decode158 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 158 := by
  have native : instructions[158]! = #[131, 50, 131, 3] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 3])

private theorem decode159 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 159 := by
  have native : instructions[159]! = #[150, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf896#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 248])

def Wrapper09Indexes : List Nat := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]

theorem Wrapper09Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper09Indexes) : Certificate m i := by
  simp only [Wrapper09Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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

end Discv5.Imported.Secp256k1PublicKey.RISCV64
