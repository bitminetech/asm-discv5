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

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .mul))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .mul))

theorem userMultiply12 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 384 ≤ i) (hi : i < 401) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[384]! = #[179, 73, 120, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x007849b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 73, 120, 0])
  · have native : chunks[385]! = #[179, 249, 41, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0129f9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 249, 41, 1])
  · have native : chunks[386]! = #[179, 195, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0133c3b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 195, 51, 1])
  · have native : chunks[387]! = #[179, 201, 200, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c8c9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 201, 200, 1])
  · have native : chunks[388]! = #[179, 249, 41, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0129f9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 249, 41, 1])
  · have native : chunks[389]! = #[51, 78, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013e4e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 78, 62, 1])
  · have native : chunks[390]! = #[35, 48, 85, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00553023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 48, 85, 0])
  · have native : chunks[391]! = #[35, 52, 101, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00653423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 52, 101, 0])
  · have native : chunks[392]! = #[35, 56, 117, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00753823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 56, 117, 0])
  · have native : chunks[393]! = #[35, 60, 197, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c53c23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 60, 197, 1])
  · have native : chunks[394]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · have native : chunks[395]! = #[2, 100] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6402#16) in m under profile as callerInstruction
      agrees (decoder #[2, 100])
  · have native : chunks[396]! = #[162, 100] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x64a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 100])
  · have native : chunks[397]! = #[66, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6942#16) in m under profile as callerInstruction
      agrees (decoder #[66, 105])
  · have native : chunks[398]! = #[226, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x69e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 105])
  · have native : chunks[399]! = #[5, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6105#16) in m under profile as callerInstruction
      agrees (decoder #[5, 97])
  · have native : chunks[400]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.Expand
