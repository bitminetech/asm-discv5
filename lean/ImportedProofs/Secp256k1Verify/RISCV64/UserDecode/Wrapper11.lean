import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode264 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 264 := by
  have native : instructions[264]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode265 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 265 := by
  have native : instructions[265]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode266 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 266 := by
  have native : instructions[266]! = #[131, 79, 73, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x494f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 73, 0])

private theorem decode267 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 267 := by
  have native : instructions[267]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode268 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 268 := by
  have native : instructions[268]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode269 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 269 := by
  have native : instructions[269]! = #[131, 79, 89, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x594f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 89, 0])

private theorem decode270 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 270 := by
  have native : instructions[270]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode271 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 271 := by
  have native : instructions[271]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode272 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 272 := by
  have native : instructions[272]! = #[131, 79, 105, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x694f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 105, 0])

private theorem decode273 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 273 := by
  have native : instructions[273]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode274 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 274 := by
  have native : instructions[274]! = #[162, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 8])

private theorem decode275 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 275 := by
  have native : instructions[275]! = #[131, 79, 121, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x794f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 121, 0])

private theorem decode276 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 276 := by
  have native : instructions[276]! = #[179, 232, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f8e8b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 232, 248, 1])

private theorem decode277 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 277 := by
  have native : instructions[277]! = #[3, 72, 137, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x894803#32) in m under profile as callerInstruction
    agrees (decodeChunk #[3, 72, 137, 0])

private theorem decode278 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 278 := by
  have native : instructions[278]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode279 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 279 := by
  have native : instructions[279]! = #[131, 79, 153, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x994f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 153, 0])

private theorem decode280 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 280 := by
  have native : instructions[280]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode281 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 281 := by
  have native : instructions[281]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode282 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 282 := by
  have native : instructions[282]! = #[131, 79, 169, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xa94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 169, 0])

private theorem decode283 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 283 := by
  have native : instructions[283]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode284 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 284 := by
  have native : instructions[284]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode285 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 285 := by
  have native : instructions[285]! = #[131, 79, 185, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xb94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 185, 0])

private theorem decode286 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 286 := by
  have native : instructions[286]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode287 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 287 := by
  have native : instructions[287]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

def Wrapper11Indexes : List Nat := [264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]

theorem Wrapper11Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper11Indexes) : Certificate m i := by
  simp only [Wrapper11Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode264 m profile
  · exact decode265 m profile
  · exact decode266 m profile
  · exact decode267 m profile
  · exact decode268 m profile
  · exact decode269 m profile
  · exact decode270 m profile
  · exact decode271 m profile
  · exact decode272 m profile
  · exact decode273 m profile
  · exact decode274 m profile
  · exact decode275 m profile
  · exact decode276 m profile
  · exact decode277 m profile
  · exact decode278 m profile
  · exact decode279 m profile
  · exact decode280 m profile
  · exact decode281 m profile
  · exact decode282 m profile
  · exact decode283 m profile
  · exact decode284 m profile
  · exact decode285 m profile
  · exact decode286 m profile
  · exact decode287 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
