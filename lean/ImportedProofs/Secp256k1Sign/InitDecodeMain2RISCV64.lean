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

theorem userMain2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[35, 9, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90923#32) in m under profile as callerInstruction
      agrees (decoder #[35, 9, 249, 1])
  · have native : chunks[65]! = #[147, 223, 7, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0207df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 2])
  · have native : chunks[66]! = #[163, 9, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f909a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 9, 249, 1])
  · have native : chunks[67]! = #[147, 223, 135, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0187df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 1])
  · have native : chunks[68]! = #[35, 10, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90a23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 10, 249, 1])
  · have native : chunks[69]! = #[147, 223, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0107df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 1])
  · have native : chunks[70]! = #[163, 10, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90aa3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 10, 249, 1])
  · have native : chunks[71]! = #[147, 223, 135, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0087df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 0])
  · have native : chunks[72]! = #[35, 11, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90b23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 11, 249, 1])
  · have native : chunks[73]! = #[147, 223, 7, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0007df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 0])
  · have native : chunks[74]! = #[163, 11, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90ba3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 11, 249, 1])
  · have native : chunks[75]! = #[147, 95, 135, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 3])
  · have native : chunks[76]! = #[35, 12, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90c23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 12, 249, 1])
  · have native : chunks[77]! = #[147, 95, 7, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 3])
  · have native : chunks[78]! = #[163, 12, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90ca3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 12, 249, 1])
  · have native : chunks[79]! = #[147, 95, 135, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 2])
  · have native : chunks[80]! = #[35, 13, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90d23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 13, 249, 1])
  · have native : chunks[81]! = #[147, 95, 7, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 2])
  · have native : chunks[82]! = #[163, 13, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90da3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 13, 249, 1])
  · have native : chunks[83]! = #[147, 95, 135, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 1])
  · have native : chunks[84]! = #[35, 14, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90e23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 14, 249, 1])
  · have native : chunks[85]! = #[147, 95, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 1])
  · have native : chunks[86]! = #[163, 14, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90ea3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 14, 249, 1])
  · have native : chunks[87]! = #[147, 95, 135, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 0])
  · have native : chunks[88]! = #[35, 15, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90f23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 15, 249, 1])
  · have native : chunks[89]! = #[147, 95, 7, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 0])
  · have native : chunks[90]! = #[163, 15, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90fa3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 15, 249, 1])
  · have native : chunks[91]! = #[10, 103] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x670a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 103])
  · have native : chunks[92]! = #[170, 103] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x67aa#16) in m under profile as callerInstruction
      agrees (decoder #[170, 103])
  · have native : chunks[93]! = #[74, 104] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x684a#16) in m under profile as callerInstruction
      agrees (decoder #[74, 104])
  · have native : chunks[94]! = #[234, 104] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x68ea#16) in m under profile as callerInstruction
      agrees (decoder #[234, 104])
  · have native : chunks[95]! = #[147, 223, 136, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0388df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 3])
  · contradiction

end Discv5.Init.RISCV64.Expand
