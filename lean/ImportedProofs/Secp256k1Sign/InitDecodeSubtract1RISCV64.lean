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

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .sub))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .sub))

theorem userSubtract1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 54) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[118, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9376#16) in m under profile as callerInstruction
      agrees (decoder #[118, 147])
  · have native : chunks[33]! = #[51, 55, 211, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d33733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 55, 211, 1])
  · have native : chunks[34]! = #[126, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x937e#16) in m under profile as callerInstruction
      agrees (decoder #[126, 147])
  · have native : chunks[35]! = #[179, 55, 243, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f337b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 55, 243, 1])
  · have native : chunks[36]! = #[179, 111, 247, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00f76fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 111, 247, 0])
  · have native : chunks[37]! = #[131, 62, 6, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01063e83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 62, 6, 1])
  · have native : chunks[38]! = #[179, 254, 238, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01eefeb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 254, 238, 1])
  · have native : chunks[39]! = #[246, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93f6#16) in m under profile as callerInstruction
      agrees (decoder #[246, 147])
  · have native : chunks[40]! = #[51, 183, 211, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d3b733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 183, 211, 1])
  · have native : chunks[41]! = #[254, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93fe#16) in m under profile as callerInstruction
      agrees (decoder #[254, 147])
  · have native : chunks[42]! = #[179, 183, 243, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f3b7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 183, 243, 1])
  · have native : chunks[43]! = #[179, 111, 247, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00f76fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 111, 247, 0])
  · have native : chunks[44]! = #[131, 62, 134, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01863e83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 62, 134, 1])
  · have native : chunks[45]! = #[179, 254, 238, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01eefeb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 254, 238, 1])
  · have native : chunks[46]! = #[118, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 158])
  · have native : chunks[47]! = #[126, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e7e#16) in m under profile as callerInstruction
      agrees (decoder #[126, 158])
  · have native : chunks[48]! = #[35, 176, 86, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0056b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 86, 0])
  · have native : chunks[49]! = #[35, 180, 102, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0066b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 102, 0])
  · have native : chunks[50]! = #[35, 184, 118, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0076b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 118, 0])
  · have native : chunks[51]! = #[35, 188, 198, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c6bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 198, 1])
  · have native : chunks[52]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · have native : chunks[53]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
