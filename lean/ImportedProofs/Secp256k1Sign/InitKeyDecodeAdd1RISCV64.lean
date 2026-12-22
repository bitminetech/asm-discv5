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

private abbrev chunks := (imagesAt 0).bytes (.multiply (.add .parent))
private abbrev decoder := (imagesAt 0).decoder (.multiply (.add .parent))

theorem keyAdd1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[22, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 248])
  · have native : chunks[33]! = #[131, 50, 133, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 3])
  · have native : chunks[34]! = #[22, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 252])
  · have native : chunks[35]! = #[131, 50, 5, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 4])
  · have native : chunks[36]! = #[150, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe096#16) in m under profile as callerInstruction
      agrees (decoder #[150, 224])
  · have native : chunks[37]! = #[131, 50, 133, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 4])
  · have native : chunks[38]! = #[150, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe496#16) in m under profile as callerInstruction
      agrees (decoder #[150, 228])
  · have native : chunks[39]! = #[131, 50, 5, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x05053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 5])
  · have native : chunks[40]! = #[150, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe896#16) in m under profile as callerInstruction
      agrees (decoder #[150, 232])
  · have native : chunks[41]! = #[131, 50, 133, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x05853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 5])
  · have native : chunks[42]! = #[150, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 236])
  · have native : chunks[43]! = #[131, 178, 5, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0005b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 5, 0])
  · have native : chunks[44]! = #[150, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf096#16) in m under profile as callerInstruction
      agrees (decoder #[150, 240])
  · have native : chunks[45]! = #[131, 178, 133, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0085b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 133, 0])
  · have native : chunks[46]! = #[150, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf496#16) in m under profile as callerInstruction
      agrees (decoder #[150, 244])
  · have native : chunks[47]! = #[131, 178, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0105b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 5, 1])
  · have native : chunks[48]! = #[150, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf896#16) in m under profile as callerInstruction
      agrees (decoder #[150, 248])
  · have native : chunks[49]! = #[131, 178, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0185b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 133, 1])
  · have native : chunks[50]! = #[150, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 252])
  · have native : chunks[51]! = #[131, 178, 5, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0205b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 5, 2])
  · have native : chunks[52]! = #[22, 225] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe116#16) in m under profile as callerInstruction
      agrees (decoder #[22, 225])
  · have native : chunks[53]! = #[131, 178, 133, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0285b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 133, 2])
  · have native : chunks[54]! = #[22, 229] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe516#16) in m under profile as callerInstruction
      agrees (decoder #[22, 229])
  · have native : chunks[55]! = #[131, 178, 5, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0305b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 5, 3])
  · have native : chunks[56]! = #[22, 233] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe916#16) in m under profile as callerInstruction
      agrees (decoder #[22, 233])
  · have native : chunks[57]! = #[131, 178, 133, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0385b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 133, 3])
  · have native : chunks[58]! = #[22, 237] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xed16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 237])
  · have native : chunks[59]! = #[131, 178, 5, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0405b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 5, 4])
  · have native : chunks[60]! = #[22, 241] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf116#16) in m under profile as callerInstruction
      agrees (decoder #[22, 241])
  · have native : chunks[61]! = #[131, 178, 133, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0485b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 133, 4])
  · have native : chunks[62]! = #[22, 245] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf516#16) in m under profile as callerInstruction
      agrees (decoder #[22, 245])
  · have native : chunks[63]! = #[131, 178, 5, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0505b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 5, 5])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
