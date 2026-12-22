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

theorem keyAdd7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 224 ≤ i) (hi : i < 256) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[224]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[225]! = #[138, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x868a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 134])
  · have native : chunks[226]! = #[239, 0, 160, 58] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x3aa000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 58])
  · have native : chunks[227]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[228]! = #[12, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x120c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 18])
  · have native : chunks[229]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[230]! = #[20, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 2])
  · have native : chunks[231]! = #[239, 0, 240, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02f000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 240, 2])
  · have native : chunks[232]! = #[142, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x628e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 98])
  · have native : chunks[233]! = #[35, 176, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 0])
  · have native : chunks[234]! = #[174, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 98])
  · have native : chunks[235]! = #[35, 180, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 0])
  · have native : chunks[236]! = #[206, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 98])
  · have native : chunks[237]! = #[35, 184, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 0])
  · have native : chunks[238]! = #[238, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62ee#16) in m under profile as callerInstruction
      agrees (decoder #[238, 98])
  · have native : chunks[239]! = #[35, 188, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 0])
  · have native : chunks[240]! = #[142, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x728e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 114])
  · have native : chunks[241]! = #[35, 176, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 2])
  · have native : chunks[242]! = #[174, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 114])
  · have native : chunks[243]! = #[35, 180, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 2])
  · have native : chunks[244]! = #[206, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 114])
  · have native : chunks[245]! = #[35, 184, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 2])
  · have native : chunks[246]! = #[238, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72ee#16) in m under profile as callerInstruction
      agrees (decoder #[238, 114])
  · have native : chunks[247]! = #[35, 188, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 2])
  · have native : chunks[248]! = #[146, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6292#16) in m under profile as callerInstruction
      agrees (decoder #[146, 98])
  · have native : chunks[249]! = #[35, 176, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 4])
  · have native : chunks[250]! = #[178, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62b2#16) in m under profile as callerInstruction
      agrees (decoder #[178, 98])
  · have native : chunks[251]! = #[35, 180, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 4])
  · have native : chunks[252]! = #[210, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 98])
  · have native : chunks[253]! = #[35, 184, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 4])
  · have native : chunks[254]! = #[242, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62f2#16) in m under profile as callerInstruction
      agrees (decoder #[242, 98])
  · have native : chunks[255]! = #[35, 188, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 4])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
