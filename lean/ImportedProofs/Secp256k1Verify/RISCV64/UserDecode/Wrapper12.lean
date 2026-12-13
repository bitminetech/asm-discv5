import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode288 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 288 := by
  have native : instructions[288]! = #[131, 79, 201, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xc94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 201, 0])

private theorem decode289 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 289 := by
  have native : instructions[289]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode290 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 290 := by
  have native : instructions[290]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode291 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 291 := by
  have native : instructions[291]! = #[131, 79, 217, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xd94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 217, 0])

private theorem decode292 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 292 := by
  have native : instructions[292]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode293 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 293 := by
  have native : instructions[293]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode294 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 294 := by
  have native : instructions[294]! = #[131, 79, 233, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xe94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 233, 0])

private theorem decode295 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 295 := by
  have native : instructions[295]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode296 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 296 := by
  have native : instructions[296]! = #[34, 8] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x822#16) in m under profile as callerInstruction
    agrees (decodeChunk #[34, 8])

private theorem decode297 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 297 := by
  have native : instructions[297]! = #[131, 79, 249, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0xf94f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 249, 0])

private theorem decode298 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 298 := by
  have native : instructions[298]! = #[51, 104, 248, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f86833#32) in m under profile as callerInstruction
    agrees (decodeChunk #[51, 104, 248, 1])

private theorem decode299 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 299 := by
  have native : instructions[299]! = #[131, 71, 9, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1094783#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 71, 9, 1])

private theorem decode300 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 300 := by
  have native : instructions[300]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode301 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 301 := by
  have native : instructions[301]! = #[131, 79, 25, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1194f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 25, 1])

private theorem decode302 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 302 := by
  have native : instructions[302]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode303 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 303 := by
  have native : instructions[303]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode304 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 304 := by
  have native : instructions[304]! = #[131, 79, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1294f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 41, 1])

private theorem decode305 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 305 := by
  have native : instructions[305]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode306 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 306 := by
  have native : instructions[306]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode307 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 307 := by
  have native : instructions[307]! = #[131, 79, 57, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1394f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 57, 1])

private theorem decode308 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 308 := by
  have native : instructions[308]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

private theorem decode309 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 309 := by
  have native : instructions[309]! = #[162, 7] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x7a2#16) in m under profile as callerInstruction
    agrees (decodeChunk #[162, 7])

private theorem decode310 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 310 := by
  have native : instructions[310]! = #[131, 79, 73, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1494f83#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 79, 73, 1])

private theorem decode311 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 311 := by
  have native : instructions[311]! = #[179, 231, 247, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1f7e7b3#32) in m under profile as callerInstruction
    agrees (decodeChunk #[179, 231, 247, 1])

def Wrapper12Indexes : List Nat := [288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311]

theorem Wrapper12Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper12Indexes) : Certificate m i := by
  simp only [Wrapper12Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode288 m profile
  · exact decode289 m profile
  · exact decode290 m profile
  · exact decode291 m profile
  · exact decode292 m profile
  · exact decode293 m profile
  · exact decode294 m profile
  · exact decode295 m profile
  · exact decode296 m profile
  · exact decode297 m profile
  · exact decode298 m profile
  · exact decode299 m profile
  · exact decode300 m profile
  · exact decode301 m profile
  · exact decode302 m profile
  · exact decode303 m profile
  · exact decode304 m profile
  · exact decode305 m profile
  · exact decode306 m profile
  · exact decode307 m profile
  · exact decode308 m profile
  · exact decode309 m profile
  · exact decode310 m profile
  · exact decode311 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
