import ImportedProofs.Secp256k1Verify.RISCV64.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

private theorem decode384 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 384 := by
  have native : instructions[384]! = #[35, 56, 1, 48] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x30013823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 1, 48])

private theorem decode385 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 385 := by
  have native : instructions[385]! = #[35, 60, 1, 48] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x30013c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 1, 48])

private theorem decode386 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 386 := by
  have native : instructions[386]! = #[131, 178, 140, 4] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x48cb283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 140, 4])

private theorem decode387 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 387 := by
  have native : instructions[387]! = #[35, 48, 81, 50] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x32513023#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 48, 81, 50])

private theorem decode388 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 388 := by
  have native : instructions[388]! = #[131, 178, 12, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x50cb283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 12, 5])

private theorem decode389 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 389 := by
  have native : instructions[389]! = #[35, 52, 81, 50] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x32513423#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 52, 81, 50])

private theorem decode390 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 390 := by
  have native : instructions[390]! = #[131, 178, 140, 5] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x58cb283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 140, 5])

private theorem decode391 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 391 := by
  have native : instructions[391]! = #[35, 56, 81, 50] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x32513823#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 56, 81, 50])

private theorem decode392 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 392 := by
  have native : instructions[392]! = #[131, 178, 12, 6] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x60cb283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 178, 12, 6])

private theorem decode393 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 393 := by
  have native : instructions[393]! = #[35, 60, 81, 50] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x32513c23#32) in m under profile as callerInstruction
    agrees (decodeChunk #[35, 60, 81, 50])

private theorem decode394 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 394 := by
  have native : instructions[394]! = #[23, 19, 0, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1317#32) in m under profile as callerInstruction
    agrees (decodeChunk #[23, 19, 0, 0])

private theorem decode395 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 395 := by
  have native : instructions[395]! = #[19, 3, 163, 49] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x31a30313#32) in m under profile as callerInstruction
    agrees (decodeChunk #[19, 3, 163, 49])

private theorem decode396 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 396 := by
  have native : instructions[396]! = #[131, 50, 3, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x33283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 0])

private theorem decode397 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 397 := by
  have native : instructions[397]! = #[150, 240] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf096#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 240])

private theorem decode398 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 398 := by
  have native : instructions[398]! = #[131, 50, 131, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 0])

private theorem decode399 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 399 := by
  have native : instructions[399]! = #[150, 244] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf496#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 244])

private theorem decode400 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 400 := by
  have native : instructions[400]! = #[131, 50, 3, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 1])

private theorem decode401 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 401 := by
  have native : instructions[401]! = #[150, 248] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xf896#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 248])

private theorem decode402 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 402 := by
  have native : instructions[402]! = #[131, 50, 131, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 1])

private theorem decode403 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 403 := by
  have native : instructions[403]! = #[150, 252] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xfc96#16) in m under profile as callerInstruction
    agrees (decodeChunk #[150, 252])

private theorem decode404 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 404 := by
  have native : instructions[404]! = #[131, 50, 3, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2033283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 3, 2])

private theorem decode405 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 405 := by
  have native : instructions[405]! = #[22, 225] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe116#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 225])

private theorem decode406 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 406 := by
  have native : instructions[406]! = #[131, 50, 131, 2] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x2833283#32) in m under profile as callerInstruction
    agrees (decodeChunk #[131, 50, 131, 2])

private theorem decode407 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 407 := by
  have native : instructions[407]! = #[22, 229] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0xe516#16) in m under profile as callerInstruction
    agrees (decodeChunk #[22, 229])

def Wrapper16Indexes : List Nat := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407]

theorem Wrapper16Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Wrapper16Indexes) : Certificate m i := by
  simp only [Wrapper16Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode384 m profile
  · exact decode385 m profile
  · exact decode386 m profile
  · exact decode387 m profile
  · exact decode388 m profile
  · exact decode389 m profile
  · exact decode390 m profile
  · exact decode391 m profile
  · exact decode392 m profile
  · exact decode393 m profile
  · exact decode394 m profile
  · exact decode395 m profile
  · exact decode396 m profile
  · exact decode397 m profile
  · exact decode398 m profile
  · exact decode399 m profile
  · exact decode400 m profile
  · exact decode401 m profile
  · exact decode402 m profile
  · exact decode403 m profile
  · exact decode404 m profile
  · exact decode405 m profile
  · exact decode406 m profile
  · exact decode407 m profile
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1Verify.RISCV64
