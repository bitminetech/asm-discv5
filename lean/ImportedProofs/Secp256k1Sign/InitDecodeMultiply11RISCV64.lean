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

theorem userMultiply11 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 352 ≤ i) (hi : i < 384) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[352]! = #[128, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6280#16) in m under profile as callerInstruction
      agrees (decoder #[128, 98])
  · have native : chunks[353]! = #[51, 185, 130, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0082b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 130, 0])
  · have native : chunks[354]! = #[51, 135, 130, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40828733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 135, 130, 64])
  · have native : chunks[355]! = #[179, 57, 151, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009739b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 151, 0])
  · have native : chunks[356]! = #[5, 143] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8f05#16) in m under profile as callerInstruction
      agrees (decoder #[5, 143])
  · have native : chunks[357]! = #[179, 100, 57, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013964b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 100, 57, 1])
  · have native : chunks[358]! = #[128, 102] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6680#16) in m under profile as callerInstruction
      agrees (decoder #[128, 102])
  · have native : chunks[359]! = #[51, 57, 131, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00833933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 131, 0])
  · have native : chunks[360]! = #[179, 7, 131, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x408307b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 7, 131, 64])
  · have native : chunks[361]! = #[179, 185, 151, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0097b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 151, 0])
  · have native : chunks[362]! = #[133, 143] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8f85#16) in m under profile as callerInstruction
      agrees (decoder #[133, 143])
  · have native : chunks[363]! = #[179, 100, 57, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013964b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 100, 57, 1])
  · have native : chunks[364]! = #[128, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a80#16) in m under profile as callerInstruction
      agrees (decoder #[128, 106])
  · have native : chunks[365]! = #[51, 185, 131, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0083b933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 131, 0])
  · have native : chunks[366]! = #[51, 136, 131, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40838833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 136, 131, 64])
  · have native : chunks[367]! = #[179, 57, 152, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009839b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 152, 0])
  · have native : chunks[368]! = #[51, 8, 152, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x40980833#32) in m under profile as callerInstruction
      agrees (decoder #[51, 8, 152, 64])
  · have native : chunks[369]! = #[179, 100, 57, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013964b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 100, 57, 1])
  · have native : chunks[370]! = #[128, 110] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6e80#16) in m under profile as callerInstruction
      agrees (decoder #[128, 110])
  · have native : chunks[371]! = #[51, 57, 142, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x008e3933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 142, 0])
  · have native : chunks[372]! = #[179, 8, 142, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x408e08b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 8, 142, 64])
  · have native : chunks[373]! = #[179, 185, 152, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0098b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 152, 0])
  · have native : chunks[374]! = #[179, 136, 152, 64] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x409888b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 136, 152, 64])
  · have native : chunks[375]! = #[179, 100, 57, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013964b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 100, 57, 1])
  · have native : chunks[376]! = #[51, 185, 158, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009eb933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 185, 158, 0])
  · have native : chunks[377]! = #[125, 25] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x197d#16) in m under profile as callerInstruction
      agrees (decoder #[125, 25])
  · have native : chunks[378]! = #[179, 73, 87, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x005749b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 73, 87, 0])
  · have native : chunks[379]! = #[179, 249, 41, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0129f9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 249, 41, 1])
  · have native : chunks[380]! = #[179, 194, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132c2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 194, 50, 1])
  · have native : chunks[381]! = #[179, 201, 103, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0067c9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 201, 103, 0])
  · have native : chunks[382]! = #[179, 249, 41, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0129f9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 249, 41, 1])
  · have native : chunks[383]! = #[51, 67, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01334333#32) in m under profile as callerInstruction
      agrees (decoder #[51, 67, 51, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
