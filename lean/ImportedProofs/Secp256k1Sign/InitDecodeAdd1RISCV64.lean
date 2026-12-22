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

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .add))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .add))

theorem userAdd1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[179, 135, 247, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41f787b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 135, 247, 65])
  · have native : chunks[33]! = #[179, 111, 181, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b56fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 111, 181, 0])
  · have native : chunks[34]! = #[131, 62, 6, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01063e83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 62, 6, 1])
  · have native : chunks[35]! = #[51, 181, 211, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d3b533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 181, 211, 1])
  · have native : chunks[36]! = #[51, 136, 211, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41d38833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 136, 211, 65])
  · have native : chunks[37]! = #[179, 53, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f835b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 53, 248, 1])
  · have native : chunks[38]! = #[51, 8, 248, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41f80833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 8, 248, 65])
  · have native : chunks[39]! = #[179, 111, 181, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b56fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 111, 181, 0])
  · have native : chunks[40]! = #[131, 62, 134, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01863e83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 62, 134, 1])
  · have native : chunks[41]! = #[51, 53, 222, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01de3533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 53, 222, 1])
  · have native : chunks[42]! = #[179, 8, 222, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41de08b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 8, 222, 65])
  · have native : chunks[43]! = #[179, 181, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8b5b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 181, 248, 1])
  · have native : chunks[44]! = #[179, 136, 248, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41f888b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 136, 248, 65])
  · have native : chunks[45]! = #[179, 111, 181, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b56fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 111, 181, 0])
  · have native : chunks[46]! = #[51, 53, 255, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01ff3533#32) in m under profile as callerInstruction
      agrees (decoder #[51, 53, 255, 1])
  · have native : chunks[47]! = #[125, 21] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x157d#16) in m under profile as callerInstruction
      agrees (decoder #[125, 21])
  · have native : chunks[48]! = #[179, 69, 87, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x005745b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 69, 87, 0])
  · have native : chunks[49]! = #[233, 141] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8de9#16) in m under profile as callerInstruction
      agrees (decoder #[233, 141])
  · have native : chunks[50]! = #[179, 194, 178, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b2c2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 194, 178, 0])
  · have native : chunks[51]! = #[179, 197, 103, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0067c5b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 197, 103, 0])
  · have native : chunks[52]! = #[233, 141] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8de9#16) in m under profile as callerInstruction
      agrees (decoder #[233, 141])
  · have native : chunks[53]! = #[51, 67, 179, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b34333#32) in m under profile as callerInstruction
      agrees (decoder #[51, 67, 179, 0])
  · have native : chunks[54]! = #[179, 69, 120, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x007845b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 69, 120, 0])
  · have native : chunks[55]! = #[233, 141] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8de9#16) in m under profile as callerInstruction
      agrees (decoder #[233, 141])
  · have native : chunks[56]! = #[179, 195, 179, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b3c3b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 195, 179, 0])
  · have native : chunks[57]! = #[179, 197, 200, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c8c5b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 197, 200, 1])
  · have native : chunks[58]! = #[233, 141] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8de9#16) in m under profile as callerInstruction
      agrees (decoder #[233, 141])
  · have native : chunks[59]! = #[51, 78, 190, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00be4e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 78, 190, 0])
  · have native : chunks[60]! = #[35, 176, 86, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0056b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 86, 0])
  · have native : chunks[61]! = #[35, 180, 102, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0066b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 102, 0])
  · have native : chunks[62]! = #[35, 184, 118, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0076b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 118, 0])
  · have native : chunks[63]! = #[35, 188, 198, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c6bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 198, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
