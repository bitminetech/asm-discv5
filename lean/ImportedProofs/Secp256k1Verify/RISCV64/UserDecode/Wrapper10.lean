import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode240 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 240 := by
  have native : instructions[240]! = #[3, 51, 15, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10f3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 15, 1])

private theorem decode241 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 241 := by
  have native : instructions[241]! = #[179, 51, 3, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x10333b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 51, 3, 1])

private theorem decode242 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 242 := by
  have native : instructions[242]! = #[51, 14, 3, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41030e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 3, 65])

private theorem decode243 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 243 := by
  have native : instructions[243]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode244 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 244 := by
  have native : instructions[244]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode245 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 245 := by
  have native : instructions[245]! = #[3, 51, 143, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x18f3303#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 51, 143, 1])

private theorem decode246 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 246 := by
  have native : instructions[246]! = #[179, 51, 19, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x11333b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 51, 19, 1])

private theorem decode247 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 247 := by
  have native : instructions[247]! = #[51, 14, 19, 65] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x41130e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 14, 19, 65])

private theorem decode248 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 248 := by
  have native : instructions[248]! = #[51, 62, 94, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x5e3e33#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 62, 94, 0])

private theorem decode249 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 249 := by
  have native : instructions[249]! = #[179, 226, 195, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c3e2b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 226, 195, 1])

private theorem decode250 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 250 := by
  have native : instructions[250]! = #[99, 146, 2, 58] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x3a029263#32) in m under profile as callerInstruction
    agrees (decodeChunk #[99, 146, 2, 58])

private theorem decode251 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 251 := by
  have native : instructions[251]! = #[35, 48, 225, 36] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x24e13023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 225, 36])

private theorem decode252 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 252 := by
  have native : instructions[252]! = #[35, 52, 241, 36] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x24f13423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 241, 36])

private theorem decode253 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 253 := by
  have native : instructions[253]! = #[35, 56, 1, 37] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x25013823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 1, 37])

private theorem decode254 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 254 := by
  have native : instructions[254]! = #[35, 60, 17, 37] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x25113c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 17, 37])

private theorem decode255 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 255 := by
  have native : instructions[255]! = #[131, 72, 9, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x94883#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 72, 9, 0])

private theorem decode256 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 256 := by
  have native : instructions[256]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode257 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 257 := by
  have native : instructions[257]! = #[131, 79, 25, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x194f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 25, 0])

private theorem decode258 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 258 := by
  have native : instructions[258]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode259 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 259 := by
  have native : instructions[259]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode260 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 260 := by
  have native : instructions[260]! = #[131, 79, 41, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x294f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 41, 0])

private theorem decode261 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 261 := by
  have native : instructions[261]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode262 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 262 := by
  have native : instructions[262]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode263 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 263 := by
  have native : instructions[263]! = #[131, 79, 57, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x394f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 57, 0])

def Wrapper10Indexes : List Nat := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263]

theorem Wrapper10Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper10Indexes) : Certificate m i := by
  simp only [Wrapper10Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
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
  · exact decode260 m profile
  · exact decode261 m profile
  · exact decode262 m profile
  · exact decode263 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
