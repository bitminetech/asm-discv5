import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .multiply
private abbrev decoder := (familyAt 0).decoder .multiply
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

private theorem decode380 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 380 := by
  have native : chunks[380]! = #[179, 249, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x129f9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 249, 41, 1])

private theorem decode381 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 381 := by
  have native : chunks[381]! = #[179, 195, 51, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x133c3b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 195, 51, 1])

private theorem decode382 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 382 := by
  have native : chunks[382]! = #[179, 201, 200, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c8c9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 201, 200, 1])

private theorem decode383 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 383 := by
  have native : chunks[383]! = #[179, 249, 41, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x129f9b3#32) in m under profile as callerInstruction
    agrees (decoder #[179, 249, 41, 1])

private theorem decode384 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 384 := by
  have native : chunks[384]! = #[51, 78, 62, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x13e4e33#32) in m under profile as callerInstruction
    agrees (decoder #[51, 78, 62, 1])

private theorem decode385 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 385 := by
  have native : chunks[385]! = #[35, 48, 85, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x553023#32) in m under profile as callerInstruction
    agrees (decoder #[35, 48, 85, 0])

private theorem decode386 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 386 := by
  have native : chunks[386]! = #[35, 52, 101, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x653423#32) in m under profile as callerInstruction
    agrees (decoder #[35, 52, 101, 0])

private theorem decode387 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 387 := by
  have native : chunks[387]! = #[35, 56, 117, 0] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x753823#32) in m under profile as callerInstruction
    agrees (decoder #[35, 56, 117, 0])

private theorem decode388 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 388 := by
  have native : chunks[388]! = #[35, 60, 197, 1] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode32 (0x1c53c23#32) in m under profile as callerInstruction
    agrees (decoder #[35, 60, 197, 1])

private theorem decode389 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 389 := by
  have native : chunks[389]! = #[2, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6402#16) in m under profile as callerInstruction
    agrees (decoder #[2, 100])

private theorem decode390 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 390 := by
  have native : chunks[390]! = #[162, 100] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x64a2#16) in m under profile as callerInstruction
    agrees (decoder #[162, 100])

private theorem decode391 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 391 := by
  have native : chunks[391]! = #[66, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6942#16) in m under profile as callerInstruction
    agrees (decoder #[66, 105])

private theorem decode392 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 392 := by
  have native : chunks[392]! = #[226, 105] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x69e2#16) in m under profile as callerInstruction
    agrees (decoder #[226, 105])

private theorem decode393 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 393 := by
  have native : chunks[393]! = #[5, 97] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x6105#16) in m under profile as callerInstruction
    agrees (decoder #[5, 97])

private theorem decode394 (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m 394 := by
  have native : chunks[394]! = #[130, 128] := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
    agrees (decoder #[130, 128])

def Product19Indexes : List Nat := [380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394]

theorem Product19Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ Product19Indexes) : Certificate m i := by
  simp only [Product19Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · exact decode380 m profile
  · exact decode381 m profile
  · exact decode382 m profile
  · exact decode383 m profile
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
  · exact False.elim ‹False›

end Discv5.Imported.Secp256k1PointAffine.RISCV64
