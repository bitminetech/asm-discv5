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

theorem userMain4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 128 ≤ i) (hi : i < 160) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[128]! = #[35, 8, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 8, 249, 3])
  · have native : chunks[129]! = #[147, 223, 7, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0307df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 3])
  · have native : chunks[130]! = #[163, 8, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f908a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 8, 249, 3])
  · have native : chunks[131]! = #[147, 223, 135, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0287df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 2])
  · have native : chunks[132]! = #[35, 9, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90923#32) in m under profile as callerInstruction
      agrees (decoder #[35, 9, 249, 3])
  · have native : chunks[133]! = #[147, 223, 7, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0207df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 2])
  · have native : chunks[134]! = #[163, 9, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f909a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 9, 249, 3])
  · have native : chunks[135]! = #[147, 223, 135, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0187df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 1])
  · have native : chunks[136]! = #[35, 10, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90a23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 10, 249, 3])
  · have native : chunks[137]! = #[147, 223, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0107df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 1])
  · have native : chunks[138]! = #[163, 10, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90aa3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 10, 249, 3])
  · have native : chunks[139]! = #[147, 223, 135, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0087df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 0])
  · have native : chunks[140]! = #[35, 11, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90b23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 11, 249, 3])
  · have native : chunks[141]! = #[147, 223, 7, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0007df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 0])
  · have native : chunks[142]! = #[163, 11, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90ba3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 11, 249, 3])
  · have native : chunks[143]! = #[147, 95, 135, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 3])
  · have native : chunks[144]! = #[35, 12, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90c23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 12, 249, 3])
  · have native : chunks[145]! = #[147, 95, 7, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 3])
  · have native : chunks[146]! = #[163, 12, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90ca3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 12, 249, 3])
  · have native : chunks[147]! = #[147, 95, 135, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 2])
  · have native : chunks[148]! = #[35, 13, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90d23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 13, 249, 3])
  · have native : chunks[149]! = #[147, 95, 7, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 2])
  · have native : chunks[150]! = #[163, 13, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90da3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 13, 249, 3])
  · have native : chunks[151]! = #[147, 95, 135, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 1])
  · have native : chunks[152]! = #[35, 14, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90e23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 14, 249, 3])
  · have native : chunks[153]! = #[147, 95, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 1])
  · have native : chunks[154]! = #[163, 14, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90ea3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 14, 249, 3])
  · have native : chunks[155]! = #[147, 95, 135, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 0])
  · have native : chunks[156]! = #[35, 15, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90f23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 15, 249, 3])
  · have native : chunks[157]! = #[147, 95, 7, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 0])
  · have native : chunks[158]! = #[163, 15, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90fa3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 15, 249, 3])
  · have native : chunks[159]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · contradiction

end Discv5.Init.RISCV64.Expand
