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

theorem keyAdd6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 192 ≤ i) (hi : i < 224) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[192]! = #[8, 19] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1308#16) in m under profile as callerInstruction
      agrees (decoder #[8, 19])
  · have native : chunks[193]! = #[12, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x030c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 3])
  · have native : chunks[194]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[195]! = #[20, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 2])
  · have native : chunks[196]! = #[239, 0, 32, 63] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x3f2000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 63])
  · have native : chunks[197]! = #[8, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0208#16) in m under profile as callerInstruction
      agrees (decoder #[8, 2])
  · have native : chunks[198]! = #[12, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x120c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 18])
  · have native : chunks[199]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[200]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[201]! = #[239, 0, 112, 22] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x167000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 112, 22])
  · have native : chunks[202]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[203]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[204]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[205]! = #[148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 2])
  · have native : chunks[206]! = #[239, 0, 160, 61] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x3da000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 61])
  · have native : chunks[207]! = #[8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0308#16) in m under profile as callerInstruction
      agrees (decoder #[8, 3])
  · have native : chunks[208]! = #[140, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x128c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 18])
  · have native : chunks[209]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[210]! = #[20, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 18])
  · have native : chunks[211]! = #[239, 0, 224, 60] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x3ce000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 60])
  · have native : chunks[212]! = #[8, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
      agrees (decoder #[8, 18])
  · have native : chunks[213]! = #[140, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x028c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 2])
  · have native : chunks[214]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[215]! = #[148, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 17])
  · have native : chunks[216]! = #[239, 0, 48, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x053000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 48, 5])
  · have native : chunks[217]! = #[8, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 17])
  · have native : chunks[218]! = #[12, 19] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x130c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 19])
  · have native : chunks[219]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[220]! = #[20, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 18])
  · have native : chunks[221]! = #[239, 0, 96, 59] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x3b6000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 59])
  · have native : chunks[222]! = #[136, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1288#16) in m under profile as callerInstruction
      agrees (decoder #[136, 18])
  · have native : chunks[223]! = #[12, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x010c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 1])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
