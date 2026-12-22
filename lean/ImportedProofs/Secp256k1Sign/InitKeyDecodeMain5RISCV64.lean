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

theorem keyMain5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 160 ≤ i) (hi : i < 192) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[160]! = #[131, 50, 3, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04033283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 3, 4])
  · have native : chunks[161]! = #[150, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc96#16) in m under profile as callerInstruction
      agrees (decoder #[150, 252])
  · have native : chunks[162]! = #[16, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0110#16) in m under profile as callerInstruction
      agrees (decoder #[16, 1])
  · have native : chunks[163]! = #[138, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x858a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 133])
  · have native : chunks[164]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[165]! = #[239, 16, 240, 87] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x57f010ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 16, 240, 87])
  · have native : chunks[166]! = #[8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 1])
  · have native : chunks[167]! = #[140, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x118c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 17])
  · have native : chunks[168]! = #[239, 32, 96, 54] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x366020ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 32, 96, 54])
  · have native : chunks[169]! = #[146, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6292#16) in m under profile as callerInstruction
      agrees (decoder #[146, 98])
  · have native : chunks[170]! = #[147, 242, 18, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0012f293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 242, 18, 0])
  · have native : chunks[171]! = #[19, 131, 34, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00228313#32) in m under profile as callerInstruction
      agrees (decoder #[19, 131, 34, 0])
  · have native : chunks[172]! = #[35, 0, 105, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00690023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 0, 105, 0])
  · have native : chunks[173]! = #[14, 119] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x770e#16) in m under profile as callerInstruction
      agrees (decoder #[14, 119])
  · have native : chunks[174]! = #[174, 119] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x77ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 119])
  · have native : chunks[175]! = #[78, 120] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x784e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 120])
  · have native : chunks[176]! = #[238, 120] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x78ee#16) in m under profile as callerInstruction
      agrees (decoder #[238, 120])
  · have native : chunks[177]! = #[147, 223, 136, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0388df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 3])
  · have native : chunks[178]! = #[163, 0, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f900a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 0, 249, 1])
  · have native : chunks[179]! = #[147, 223, 8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0308df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 3])
  · have native : chunks[180]! = #[35, 1, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90123#32) in m under profile as callerInstruction
      agrees (decoder #[35, 1, 249, 1])
  · have native : chunks[181]! = #[147, 223, 136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0288df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 2])
  · have native : chunks[182]! = #[163, 1, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f901a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 1, 249, 1])
  · have native : chunks[183]! = #[147, 223, 8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0208df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 2])
  · have native : chunks[184]! = #[35, 2, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90223#32) in m under profile as callerInstruction
      agrees (decoder #[35, 2, 249, 1])
  · have native : chunks[185]! = #[147, 223, 136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0188df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 1])
  · have native : chunks[186]! = #[163, 2, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f902a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 2, 249, 1])
  · have native : chunks[187]! = #[147, 223, 8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0108df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 1])
  · have native : chunks[188]! = #[35, 3, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f90323#32) in m under profile as callerInstruction
      agrees (decoder #[35, 3, 249, 1])
  · have native : chunks[189]! = #[147, 223, 136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0088df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 136, 0])
  · have native : chunks[190]! = #[163, 3, 249, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f903a3#32) in m under profile as callerInstruction
      agrees (decoder #[163, 3, 249, 1])
  · have native : chunks[191]! = #[147, 223, 8, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0008df93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 223, 8, 0])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
