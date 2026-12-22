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

private abbrev chunks := (imagesAt 0).bytes (.lift .wrapper)
private abbrev decoder := (imagesAt 0).decoder (.lift .wrapper)

theorem userLift6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 192 ≤ i) (hi : i < 224) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[192]! = #[239, 0, 128, 125] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x7d8000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 128, 125])
  · have native : chunks[193]! = #[134, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6286#16) in m under profile as callerInstruction
      agrees (decoder #[134, 98])
  · have native : chunks[194]! = #[35, 176, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 2])
  · have native : chunks[195]! = #[166, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 98])
  · have native : chunks[196]! = #[35, 180, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 2])
  · have native : chunks[197]! = #[198, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62c6#16) in m under profile as callerInstruction
      agrees (decoder #[198, 98])
  · have native : chunks[198]! = #[35, 184, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 2])
  · have native : chunks[199]! = #[230, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62e6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 98])
  · have native : chunks[200]! = #[35, 188, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 2])
  · have native : chunks[201]! = #[134, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7286#16) in m under profile as callerInstruction
      agrees (decoder #[134, 114])
  · have native : chunks[202]! = #[179, 194, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132c2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 194, 50, 1])
  · have native : chunks[203]! = #[147, 242, 18, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0012f293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 242, 18, 0])
  · have native : chunks[204]! = #[99, 141, 2, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00028d63#32) in m under profile as callerInstruction
      agrees (decoder #[99, 141, 2, 0])
  · have native : chunks[205]! = #[2, 241] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf102#16) in m under profile as callerInstruction
      agrees (decoder #[2, 241])
  · have native : chunks[206]! = #[2, 245] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf502#16) in m under profile as callerInstruction
      agrees (decoder #[2, 245])
  · have native : chunks[207]! = #[2, 249] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf902#16) in m under profile as callerInstruction
      agrees (decoder #[2, 249])
  · have native : chunks[208]! = #[2, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfd02#16) in m under profile as callerInstruction
      agrees (decoder #[2, 253])
  · have native : chunks[209]! = #[8, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 17])
  · have native : chunks[210]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[211]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[212]! = #[147, 134, 4, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02048693#32) in m under profile as callerInstruction
      agrees (decoder #[147, 134, 4, 2])
  · have native : chunks[213]! = #[239, 0, 208, 81] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x51d000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 208, 81])
  · have native : chunks[214]! = #[131, 178, 141, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x028db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 141, 2])
  · have native : chunks[215]! = #[35, 176, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 4])
  · have native : chunks[216]! = #[131, 178, 13, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x030db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 13, 3])
  · have native : chunks[217]! = #[35, 180, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 4])
  · have native : chunks[218]! = #[131, 178, 141, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x038db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 141, 3])
  · have native : chunks[219]! = #[35, 184, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 4])
  · have native : chunks[220]! = #[131, 178, 13, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x040db283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 13, 4])
  · have native : chunks[221]! = #[35, 188, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 4])
  · have native : chunks[222]! = #[1, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4501#16) in m under profile as callerInstruction
      agrees (decoder #[1, 69])
  · have native : chunks[223]! = #[142, 96] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x608e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 96])
  · contradiction

end Discv5.Init.RISCV64.Expand
