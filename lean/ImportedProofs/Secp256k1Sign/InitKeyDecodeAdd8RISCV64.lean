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

theorem keyAdd8 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 256 ≤ i) (hi : i < 271) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[256]! = #[158, 96] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x609e#16) in m under profile as callerInstruction
      agrees (decoder #[158, 96])
  · have native : chunks[257]! = #[62, 100] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x643e#16) in m under profile as callerInstruction
      agrees (decoder #[62, 100])
  · have native : chunks[258]! = #[222, 100] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x64de#16) in m under profile as callerInstruction
      agrees (decoder #[222, 100])
  · have native : chunks[259]! = #[126, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x697e#16) in m under profile as callerInstruction
      agrees (decoder #[126, 105])
  · have native : chunks[260]! = #[158, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x799e#16) in m under profile as callerInstruction
      agrees (decoder #[158, 121])
  · have native : chunks[261]! = #[62, 122] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7a3e#16) in m under profile as callerInstruction
      agrees (decoder #[62, 122])
  · have native : chunks[262]! = #[222, 122] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7ade#16) in m under profile as callerInstruction
      agrees (decoder #[222, 122])
  · have native : chunks[263]! = #[126, 123] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7b7e#16) in m under profile as callerInstruction
      agrees (decoder #[126, 123])
  · have native : chunks[264]! = #[131, 59, 1, 32] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x20013b83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 59, 1, 32])
  · have native : chunks[265]! = #[3, 60, 129, 32] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x20813c03#32) in m under profile as callerInstruction
      agrees (decoder #[3, 60, 129, 32])
  · have native : chunks[266]! = #[131, 60, 1, 33] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x21013c83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 60, 1, 33])
  · have native : chunks[267]! = #[3, 61, 129, 33] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x21813d03#32) in m under profile as callerInstruction
      agrees (decoder #[3, 61, 129, 33])
  · have native : chunks[268]! = #[131, 61, 1, 34] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x22013d83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 61, 1, 34])
  · have native : chunks[269]! = #[19, 1, 1, 35] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x23010113#32) in m under profile as callerInstruction
      agrees (decoder #[19, 1, 1, 35])
  · have native : chunks[270]! = #[130, 128] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8082#16) in m under profile as callerInstruction
      agrees (decoder #[130, 128])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
