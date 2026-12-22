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

theorem keyMain7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 224 ≤ i) (hi : i < 256) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[224]! = #[35, 12, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90c23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 12, 249, 1])
  · have native : chunks[225]! = #[147, 95, 135, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 3])
  · have native : chunks[226]! = #[163, 12, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90ca3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 12, 249, 1])
  · have native : chunks[227]! = #[147, 95, 7, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 3])
  · have native : chunks[228]! = #[35, 13, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90d23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 13, 249, 1])
  · have native : chunks[229]! = #[147, 95, 135, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 2])
  · have native : chunks[230]! = #[163, 13, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90da3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 13, 249, 1])
  · have native : chunks[231]! = #[147, 95, 7, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 2])
  · have native : chunks[232]! = #[35, 14, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90e23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 14, 249, 1])
  · have native : chunks[233]! = #[147, 95, 135, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 1])
  · have native : chunks[234]! = #[163, 14, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90ea3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 14, 249, 1])
  · have native : chunks[235]! = #[147, 95, 7, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 1])
  · have native : chunks[236]! = #[35, 15, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90f23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 15, 249, 1])
  · have native : chunks[237]! = #[147, 95, 135, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00875f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 135, 0])
  · have native : chunks[238]! = #[163, 15, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90fa3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 15, 249, 1])
  · have native : chunks[239]! = #[147, 95, 7, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00075f93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 95, 7, 0])
  · have native : chunks[240]! = #[35, 0, 249, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f90023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 0, 249, 3])
  · have native : chunks[241]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · have native : chunks[242]! = #[146, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7092#16) in m under profile as callerInstruction
      agrees (decoder #[146, 112])
  · have native : chunks[243]! = #[50, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7432#16) in m under profile as callerInstruction
      agrees (decoder #[50, 116])
  · have native : chunks[244]! = #[210, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x74d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 116])
  · have native : chunks[245]! = #[114, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7972#16) in m under profile as callerInstruction
      agrees (decoder #[114, 121])
  · have native : chunks[246]! = #[150, 105] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6996#16) in m under profile as callerInstruction
      agrees (decoder #[150, 105])
  · have native : chunks[247]! = #[54, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a36#16) in m under profile as callerInstruction
      agrees (decoder #[54, 106])
  · have native : chunks[248]! = #[214, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6ad6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 106])
  · have native : chunks[249]! = #[118, 107] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6b76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 107])
  · have native : chunks[250]! = #[150, 123] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7b96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 123])
  · have native : chunks[251]! = #[54, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7c36#16) in m under profile as callerInstruction
      agrees (decoder #[54, 124])
  · have native : chunks[252]! = #[214, 124] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7cd6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 124])
  · have native : chunks[253]! = #[118, 125] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7d76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 125])
  · have native : chunks[254]! = #[154, 109] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6d9a#16) in m under profile as callerInstruction
      agrees (decoder #[154, 109])
  · have native : chunks[255]! = #[89, 97] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6159#16) in m under profile as callerInstruction
      agrees (decoder #[89, 97])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
