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

theorem userMain1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 32 ≤ i) (hi : i < 64) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[32]! = #[35, 1, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90123#32) in m under profile as callerInstruction
      agrees (decoder #[35, 1, 249, 1])
  · have native : chunks[33]! = #[147, 223, 8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0208df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 2])
  · have native : chunks[34]! = #[163, 1, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f901a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 1, 249, 1])
  · have native : chunks[35]! = #[147, 223, 136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0188df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 1])
  · have native : chunks[36]! = #[35, 2, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90223#32) in m under profile as callerInstruction
      agrees (decoder #[35, 2, 249, 1])
  · have native : chunks[37]! = #[147, 223, 8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0108df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 1])
  · have native : chunks[38]! = #[163, 2, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f902a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 2, 249, 1])
  · have native : chunks[39]! = #[147, 223, 136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0088df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 0])
  · have native : chunks[40]! = #[35, 3, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90323#32) in m under profile as callerInstruction
      agrees (decoder #[35, 3, 249, 1])
  · have native : chunks[41]! = #[147, 223, 8, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0008df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 0])
  · have native : chunks[42]! = #[163, 3, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f903a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 3, 249, 1])
  · have native : chunks[43]! = #[147, 95, 136, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 3])
  · have native : chunks[44]! = #[35, 4, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 4, 249, 1])
  · have native : chunks[45]! = #[147, 95, 8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 3])
  · have native : chunks[46]! = #[163, 4, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f904a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 4, 249, 1])
  · have native : chunks[47]! = #[147, 95, 136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 2])
  · have native : chunks[48]! = #[35, 5, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90523#32) in m under profile as callerInstruction
      agrees (decoder #[35, 5, 249, 1])
  · have native : chunks[49]! = #[147, 95, 8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 2])
  · have native : chunks[50]! = #[163, 5, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f905a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 5, 249, 1])
  · have native : chunks[51]! = #[147, 95, 136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 1])
  · have native : chunks[52]! = #[35, 6, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90623#32) in m under profile as callerInstruction
      agrees (decoder #[35, 6, 249, 1])
  · have native : chunks[53]! = #[147, 95, 8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 1])
  · have native : chunks[54]! = #[163, 6, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f906a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 6, 249, 1])
  · have native : chunks[55]! = #[147, 95, 136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 0])
  · have native : chunks[56]! = #[35, 7, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90723#32) in m under profile as callerInstruction
      agrees (decoder #[35, 7, 249, 1])
  · have native : chunks[57]! = #[147, 95, 8, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 0])
  · have native : chunks[58]! = #[163, 7, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f907a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 7, 249, 1])
  · have native : chunks[59]! = #[147, 223, 135, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0387df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 3])
  · have native : chunks[60]! = #[35, 8, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 8, 249, 1])
  · have native : chunks[61]! = #[147, 223, 7, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0307df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 3])
  · have native : chunks[62]! = #[163, 8, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f908a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 8, 249, 1])
  · have native : chunks[63]! = #[147, 223, 135, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0287df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 2])
  · contradiction

end Discv5.Init.RISCV64.Expand
