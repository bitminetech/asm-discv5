import Proofs.Secp256k1Decompress.RISCVLinked
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Init.RISCV64.Expand

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
open Crypto.Secp256k1.Decompress.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (imagesAt 0).bytes (.lift .wrapper)
private abbrev decoder := (imagesAt 0).decoder (.lift .wrapper)

theorem userLift1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[33]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[34]! = #[131, 79, 89, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00594f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 89, 0])
  · have native : chunks[35]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[36]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[37]! = #[131, 79, 105, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00694f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 105, 0])
  · have native : chunks[38]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[39]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[40]! = #[131, 79, 121, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00794f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 121, 0])
  · have native : chunks[41]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[42]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[43]! = #[131, 79, 137, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00894f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 137, 0])
  · have native : chunks[44]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[45]! = #[3, 72, 153, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00994803#32) in m under profile as callerInstruction
      agrees (decoder #[3, 72, 153, 0])
  · have native : chunks[46]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[47]! = #[131, 79, 169, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00a94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 169, 0])
  · have native : chunks[48]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[49]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[50]! = #[131, 79, 185, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 185, 0])
  · have native : chunks[51]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[52]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[53]! = #[131, 79, 201, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00c94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 201, 0])
  · have native : chunks[54]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[55]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[56]! = #[131, 79, 217, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00d94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 217, 0])
  · have native : chunks[57]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[58]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[59]! = #[131, 79, 233, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00e94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 233, 0])
  · have native : chunks[60]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[61]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[62]! = #[131, 79, 249, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00f94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 249, 0])
  · have native : chunks[63]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
