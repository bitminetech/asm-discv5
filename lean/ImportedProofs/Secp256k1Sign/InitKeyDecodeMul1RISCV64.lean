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

private abbrev chunks := (imagesAt 0).bytes (.multiply .main)
private abbrev decoder := (imagesAt 0).decoder (.multiply .main)

theorem keyMul1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[131, 50, 133, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 3])
  · have native : chunks[33]! = #[150, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfd96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 253])
  · have native : chunks[34]! = #[131, 50, 5, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 4])
  · have native : chunks[35]! = #[22, 226] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe216#16) in m under profile as callerInstruction
      agrees (decoder #[22, 226])
  · have native : chunks[36]! = #[131, 50, 133, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 4])
  · have native : chunks[37]! = #[22, 230] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe616#16) in m under profile as callerInstruction
      agrees (decoder #[22, 230])
  · have native : chunks[38]! = #[131, 50, 5, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x05053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 5])
  · have native : chunks[39]! = #[22, 234] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xea16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 234])
  · have native : chunks[40]! = #[131, 50, 133, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x05853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 5])
  · have native : chunks[41]! = #[22, 238] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xee16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 238])
  · have native : chunks[42]! = #[2, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe002#16) in m under profile as callerInstruction
      agrees (decoder #[2, 224])
  · have native : chunks[43]! = #[2, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe402#16) in m under profile as callerInstruction
      agrees (decoder #[2, 228])
  · have native : chunks[44]! = #[2, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe802#16) in m under profile as callerInstruction
      agrees (decoder #[2, 232])
  · have native : chunks[45]! = #[2, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec02#16) in m under profile as callerInstruction
      agrees (decoder #[2, 236])
  · have native : chunks[46]! = #[131, 178, 141, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x028db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 141, 2])
  · have native : chunks[47]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[48]! = #[131, 178, 13, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x030db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 13, 3])
  · have native : chunks[49]! = #[22, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 244])
  · have native : chunks[50]! = #[131, 178, 141, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x038db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 141, 3])
  · have native : chunks[51]! = #[22, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 248])
  · have native : chunks[52]! = #[131, 178, 13, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x040db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 13, 4])
  · have native : chunks[53]! = #[22, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 252])
  · have native : chunks[54]! = #[130, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 224])
  · have native : chunks[55]! = #[130, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe482#16) in m under profile as callerInstruction
      agrees (decoder #[130, 228])
  · have native : chunks[56]! = #[130, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe882#16) in m under profile as callerInstruction
      agrees (decoder #[130, 232])
  · have native : chunks[57]! = #[130, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec82#16) in m under profile as callerInstruction
      agrees (decoder #[130, 236])
  · have native : chunks[58]! = #[147, 9, 240, 15] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0ff00993#32) in m under profile as callerInstruction
      agrees (decoder #[147, 9, 240, 15])
  · have native : chunks[59]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[60]! = #[140, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 16])
  · have native : chunks[61]! = #[239, 0, 0, 57] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x390000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 0, 57])
  · have native : chunks[62]! = #[136, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 16])
  · have native : chunks[63]! = #[140, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x018c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 1])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
