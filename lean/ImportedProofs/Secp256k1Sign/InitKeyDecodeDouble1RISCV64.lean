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

private abbrev chunks := (imagesAt 0).bytes (.multiply (.double .parent))
private abbrev decoder := (imagesAt 0).decoder (.multiply (.double .parent))

theorem keyDouble1 (m : RegisterMachine) (profile : UserDecodeProfile m)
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
  · have native : chunks[43]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[44]! = #[12, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 16])
  · have native : chunks[45]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[46]! = #[148, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 16])
  · have native : chunks[47]! = #[239, 0, 32, 42] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x2a2000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 42])
  · have native : chunks[48]! = #[136, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 16])
  · have native : chunks[49]! = #[140, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 16])
  · have native : chunks[50]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[51]! = #[20, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 17])
  · have native : chunks[52]! = #[239, 0, 96, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x726000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 114])
  · have native : chunks[53]! = #[8, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 17])
  · have native : chunks[54]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[55]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[56]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[57]! = #[239, 0, 160, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x71a000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 113])
  · have native : chunks[58]! = #[136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 1])
  · have native : chunks[59]! = #[140, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x018c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 1])
  · have native : chunks[60]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[61]! = #[20, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 17])
  · have native : chunks[62]! = #[239, 0, 224, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x70e000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 112])
  · have native : chunks[63]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
