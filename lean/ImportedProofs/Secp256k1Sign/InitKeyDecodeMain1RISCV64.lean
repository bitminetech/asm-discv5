import Proofs.Secp256k1PublicKey.RISCVLinked
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)
open Crypto.Secp256k1.PublicKey.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (imagesAt 0).bytes .main
private abbrev decoder := (imagesAt 0).decoder .main

theorem keyMain1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[33]! = #[131, 207, 100, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0064cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 100, 0])
  · have native : chunks[34]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[35]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[36]! = #[131, 207, 116, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0074cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 116, 0])
  · have native : chunks[37]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[38]! = #[3, 200, 132, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0084c803#32) in m under profile as callerInstruction
      agrees (decoder #[3, 200, 132, 0])
  · have native : chunks[39]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[40]! = #[131, 207, 148, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0094cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 148, 0])
  · have native : chunks[41]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[42]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[43]! = #[131, 207, 164, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00a4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 164, 0])
  · have native : chunks[44]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[45]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[46]! = #[131, 207, 180, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00b4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 180, 0])
  · have native : chunks[47]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[48]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[49]! = #[131, 207, 196, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00c4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 196, 0])
  · have native : chunks[50]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[51]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[52]! = #[131, 207, 212, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00d4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 212, 0])
  · have native : chunks[53]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[54]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[55]! = #[131, 207, 228, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00e4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 228, 0])
  · have native : chunks[56]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[57]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[58]! = #[131, 207, 244, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00f4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 244, 0])
  · have native : chunks[59]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[60]! = #[131, 199, 4, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0104c783#32) in m under profile as callerInstruction
      agrees (decoder #[131, 199, 4, 1])
  · have native : chunks[61]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[62]! = #[131, 207, 20, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0114cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 20, 1])
  · have native : chunks[63]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
