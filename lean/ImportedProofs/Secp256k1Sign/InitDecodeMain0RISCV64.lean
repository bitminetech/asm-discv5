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

private abbrev chunks := (imagesAt 0).bytes .main
private abbrev decoder := (imagesAt 0).decoder .main

theorem userMain0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[109, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x716d#16) in m under profile as callerInstruction
      agrees (decoder #[109, 113])
  · have native : chunks[1]! = #[6, 241] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf106#16) in m under profile as callerInstruction
      agrees (decoder #[6, 241])
  · have native : chunks[2]! = #[34, 245] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf522#16) in m under profile as callerInstruction
      agrees (decoder #[34, 245])
  · have native : chunks[3]! = #[38, 249] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf926#16) in m under profile as callerInstruction
      agrees (decoder #[38, 249])
  · have native : chunks[4]! = #[74, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfd4a#16) in m under profile as callerInstruction
      agrees (decoder #[74, 253])
  · have native : chunks[5]! = #[206, 225] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe1ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 225])
  · have native : chunks[6]! = #[210, 229] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe5d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 229])
  · have native : chunks[7]! = #[214, 233] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe9d6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 233])
  · have native : chunks[8]! = #[218, 237] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xedda#16) in m under profile as callerInstruction
      agrees (decoder #[218, 237])
  · have native : chunks[9]! = #[222, 241] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf1de#16) in m under profile as callerInstruction
      agrees (decoder #[222, 241])
  · have native : chunks[10]! = #[226, 245] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf5e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 245])
  · have native : chunks[11]! = #[230, 249] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf9e6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 249])
  · have native : chunks[12]! = #[234, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfdea#16) in m under profile as callerInstruction
      agrees (decoder #[234, 253])
  · have native : chunks[13]! = #[110, 226] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe26e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 226])
  · have native : chunks[14]! = #[170, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84aa#16) in m under profile as callerInstruction
      agrees (decoder #[170, 132])
  · have native : chunks[15]! = #[46, 137] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x892e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 137])
  · have native : chunks[16]! = #[138, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 133])
  · have native : chunks[17]! = #[38, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8526#16) in m under profile as callerInstruction
      agrees (decoder #[38, 133])
  · have native : chunks[18]! = #[239, 16, 208, 19] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x13d010ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 16, 208, 19])
  · have native : chunks[19]! = #[99, 31, 5, 32] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x20051f63#32) in m under profile as callerInstruction
      agrees (decoder #[99, 31, 5, 32])
  · have native : chunks[20]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[21]! = #[140, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 16])
  · have native : chunks[22]! = #[239, 32, 0, 31] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x1f0020ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 32, 0, 31])
  · have native : chunks[23]! = #[6, 119] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7706#16) in m under profile as callerInstruction
      agrees (decoder #[6, 119])
  · have native : chunks[24]! = #[166, 119] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x77a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 119])
  · have native : chunks[25]! = #[70, 120] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7846#16) in m under profile as callerInstruction
      agrees (decoder #[70, 120])
  · have native : chunks[26]! = #[230, 120] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x78e6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 120])
  · have native : chunks[27]! = #[147, 223, 136, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0388df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 3])
  · have native : chunks[28]! = #[35, 0, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 0, 249, 1])
  · have native : chunks[29]! = #[147, 223, 8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0308df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 3])
  · have native : chunks[30]! = #[163, 0, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f900a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 0, 249, 1])
  · have native : chunks[31]! = #[147, 223, 136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0288df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 2])
  · contradiction

end Discv5.Init.RISCV64.Expand
