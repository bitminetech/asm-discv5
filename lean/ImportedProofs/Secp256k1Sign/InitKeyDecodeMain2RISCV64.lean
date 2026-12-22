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

theorem keyMain2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[65]! = #[131, 207, 36, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0124cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 36, 1])
  · have native : chunks[66]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[67]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[68]! = #[131, 207, 52, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0134cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 52, 1])
  · have native : chunks[69]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[70]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[71]! = #[131, 207, 68, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0144cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 68, 1])
  · have native : chunks[72]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[73]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[74]! = #[131, 207, 84, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0154cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 84, 1])
  · have native : chunks[75]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[76]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[77]! = #[131, 207, 100, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0164cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 100, 1])
  · have native : chunks[78]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[79]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[80]! = #[131, 207, 116, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0174cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 116, 1])
  · have native : chunks[81]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[82]! = #[3, 199, 132, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0184c703#32) in m under profile as callerInstruction
      agrees (decoder #[3, 199, 132, 1])
  · have native : chunks[83]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[84]! = #[131, 207, 148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0194cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 148, 1])
  · have native : chunks[85]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[86]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[87]! = #[131, 207, 164, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01a4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 164, 1])
  · have native : chunks[88]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[89]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[90]! = #[131, 207, 180, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01b4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 180, 1])
  · have native : chunks[91]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[92]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[93]! = #[131, 207, 196, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c4cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 196, 1])
  · have native : chunks[94]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[95]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
