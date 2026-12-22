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

theorem userLift2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[34, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0822#16) in m under profile as callerInstruction
      agrees (decoder #[34, 8])
  · have native : chunks[65]! = #[131, 79, 9, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01094f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 9, 1])
  · have native : chunks[66]! = #[51, 104, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f86833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 104, 248, 1])
  · have native : chunks[67]! = #[131, 71, 25, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01194783#32) in m under profile as callerInstruction
      agrees (decoder #[131, 71, 25, 1])
  · have native : chunks[68]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[69]! = #[131, 79, 41, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01294f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 41, 1])
  · have native : chunks[70]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[71]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[72]! = #[131, 79, 57, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01394f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 57, 1])
  · have native : chunks[73]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[74]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[75]! = #[131, 79, 73, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01494f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 73, 1])
  · have native : chunks[76]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[77]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[78]! = #[131, 79, 89, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01594f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 89, 1])
  · have native : chunks[79]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[80]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[81]! = #[131, 79, 105, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01694f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 105, 1])
  · have native : chunks[82]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[83]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[84]! = #[131, 79, 121, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01794f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 121, 1])
  · have native : chunks[85]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[86]! = #[162, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x07a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 7])
  · have native : chunks[87]! = #[131, 79, 137, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01894f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 137, 1])
  · have native : chunks[88]! = #[179, 231, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f7e7b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 231, 247, 1])
  · have native : chunks[89]! = #[3, 71, 153, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01994703#32) in m under profile as callerInstruction
      agrees (decoder #[3, 71, 153, 1])
  · have native : chunks[90]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[91]! = #[131, 79, 169, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01a94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 169, 1])
  · have native : chunks[92]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · have native : chunks[93]! = #[34, 7] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0722#16) in m under profile as callerInstruction
      agrees (decoder #[34, 7])
  · have native : chunks[94]! = #[131, 79, 185, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01b94f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 185, 1])
  · have native : chunks[95]! = #[51, 103, 247, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f76733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 103, 247, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
