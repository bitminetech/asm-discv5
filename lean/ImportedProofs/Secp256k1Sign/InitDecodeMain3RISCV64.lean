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

theorem userMain3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 128) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[35, 0, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 0, 249, 3])
  · have native : chunks[97]! = #[147, 223, 8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0308df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 3])
  · have native : chunks[98]! = #[163, 0, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f900a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 0, 249, 3])
  · have native : chunks[99]! = #[147, 223, 136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0288df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 2])
  · have native : chunks[100]! = #[35, 1, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90123#32) in m under profile as callerInstruction
      agrees (decoder #[35, 1, 249, 3])
  · have native : chunks[101]! = #[147, 223, 8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0208df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 2])
  · have native : chunks[102]! = #[163, 1, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f901a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 1, 249, 3])
  · have native : chunks[103]! = #[147, 223, 136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0188df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 1])
  · have native : chunks[104]! = #[35, 2, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90223#32) in m under profile as callerInstruction
      agrees (decoder #[35, 2, 249, 3])
  · have native : chunks[105]! = #[147, 223, 8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0108df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 1])
  · have native : chunks[106]! = #[163, 2, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f902a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 2, 249, 3])
  · have native : chunks[107]! = #[147, 223, 136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0088df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 0])
  · have native : chunks[108]! = #[35, 3, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90323#32) in m under profile as callerInstruction
      agrees (decoder #[35, 3, 249, 3])
  · have native : chunks[109]! = #[147, 223, 8, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0008df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 0])
  · have native : chunks[110]! = #[163, 3, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f903a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 3, 249, 3])
  · have native : chunks[111]! = #[147, 95, 136, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 3])
  · have native : chunks[112]! = #[35, 4, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 4, 249, 3])
  · have native : chunks[113]! = #[147, 95, 8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 3])
  · have native : chunks[114]! = #[163, 4, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f904a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 4, 249, 3])
  · have native : chunks[115]! = #[147, 95, 136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 2])
  · have native : chunks[116]! = #[35, 5, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90523#32) in m under profile as callerInstruction
      agrees (decoder #[35, 5, 249, 3])
  · have native : chunks[117]! = #[147, 95, 8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 2])
  · have native : chunks[118]! = #[163, 5, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f905a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 5, 249, 3])
  · have native : chunks[119]! = #[147, 95, 136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 1])
  · have native : chunks[120]! = #[35, 6, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90623#32) in m under profile as callerInstruction
      agrees (decoder #[35, 6, 249, 3])
  · have native : chunks[121]! = #[147, 95, 8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 1])
  · have native : chunks[122]! = #[163, 6, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f906a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 6, 249, 3])
  · have native : chunks[123]! = #[147, 95, 136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 0])
  · have native : chunks[124]! = #[35, 7, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90723#32) in m under profile as callerInstruction
      agrees (decoder #[35, 7, 249, 3])
  · have native : chunks[125]! = #[147, 95, 8, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 0])
  · have native : chunks[126]! = #[163, 7, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f907a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 7, 249, 3])
  · have native : chunks[127]! = #[147, 223, 135, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0387df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 3])
  · contradiction

end Discv5.Init.RISCV64.Expand
