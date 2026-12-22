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

private abbrev chunks := (imagesAt 0).bytes .main
private abbrev decoder := (imagesAt 0).decoder .main

theorem keyMain6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 192 ≤ i) (hi : i < 224) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[192]! = #[35, 4, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 4, 249, 1])
  · have native : chunks[193]! = #[147, 95, 136, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 3])
  · have native : chunks[194]! = #[163, 4, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f904a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 4, 249, 1])
  · have native : chunks[195]! = #[147, 95, 8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 3])
  · have native : chunks[196]! = #[35, 5, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90523#32) in m under profile as callerInstruction
      agrees (decoder #[35, 5, 249, 1])
  · have native : chunks[197]! = #[147, 95, 136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 2])
  · have native : chunks[198]! = #[163, 5, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f905a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 5, 249, 1])
  · have native : chunks[199]! = #[147, 95, 8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 2])
  · have native : chunks[200]! = #[35, 6, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90623#32) in m under profile as callerInstruction
      agrees (decoder #[35, 6, 249, 1])
  · have native : chunks[201]! = #[147, 95, 136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 1])
  · have native : chunks[202]! = #[163, 6, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f906a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 6, 249, 1])
  · have native : chunks[203]! = #[147, 95, 8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 1])
  · have native : chunks[204]! = #[35, 7, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90723#32) in m under profile as callerInstruction
      agrees (decoder #[35, 7, 249, 1])
  · have native : chunks[205]! = #[147, 95, 136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00885f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 136, 0])
  · have native : chunks[206]! = #[163, 7, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f907a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 7, 249, 1])
  · have native : chunks[207]! = #[147, 95, 8, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00085f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 8, 0])
  · have native : chunks[208]! = #[35, 8, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 8, 249, 1])
  · have native : chunks[209]! = #[147, 223, 135, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0387df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 3])
  · have native : chunks[210]! = #[163, 8, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f908a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 8, 249, 1])
  · have native : chunks[211]! = #[147, 223, 7, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0307df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 3])
  · have native : chunks[212]! = #[35, 9, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90923#32) in m under profile as callerInstruction
      agrees (decoder #[35, 9, 249, 1])
  · have native : chunks[213]! = #[147, 223, 135, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0287df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 2])
  · have native : chunks[214]! = #[163, 9, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f909a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 9, 249, 1])
  · have native : chunks[215]! = #[147, 223, 7, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0207df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 2])
  · have native : chunks[216]! = #[35, 10, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90a23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 10, 249, 1])
  · have native : chunks[217]! = #[147, 223, 135, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0187df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 1])
  · have native : chunks[218]! = #[163, 10, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90aa3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 10, 249, 1])
  · have native : chunks[219]! = #[147, 223, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0107df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 1])
  · have native : chunks[220]! = #[35, 11, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90b23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 11, 249, 1])
  · have native : chunks[221]! = #[147, 223, 135, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0087df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 135, 0])
  · have native : chunks[222]! = #[163, 11, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90ba3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 11, 249, 1])
  · have native : chunks[223]! = #[147, 223, 7, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0007df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 7, 0])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
