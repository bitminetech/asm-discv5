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

private abbrev chunks := (imagesAt 0).bytes (.multiply (.double .parent))
private abbrev decoder := (imagesAt 0).decoder (.multiply (.double .parent))

theorem keyDouble4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 128 ≤ i) (hi : i < 160) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[128]! = #[8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 1])
  · have native : chunks[129]! = #[12, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x010c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 1])
  · have native : chunks[130]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[131]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[132]! = #[239, 0, 96, 102] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x666000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 102])
  · have native : chunks[133]! = #[142, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x628e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 98])
  · have native : chunks[134]! = #[35, 176, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 0])
  · have native : chunks[135]! = #[174, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 98])
  · have native : chunks[136]! = #[35, 180, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 0])
  · have native : chunks[137]! = #[206, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 98])
  · have native : chunks[138]! = #[35, 184, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 0])
  · have native : chunks[139]! = #[238, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62ee#16) in m under profile as callerInstruction
      agrees (decoder #[238, 98])
  · have native : chunks[140]! = #[35, 188, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 0])
  · have native : chunks[141]! = #[142, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x728e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 114])
  · have native : chunks[142]! = #[35, 176, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 2])
  · have native : chunks[143]! = #[174, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 114])
  · have native : chunks[144]! = #[35, 180, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 2])
  · have native : chunks[145]! = #[206, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 114])
  · have native : chunks[146]! = #[35, 184, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 2])
  · have native : chunks[147]! = #[238, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x72ee#16) in m under profile as callerInstruction
      agrees (decoder #[238, 114])
  · have native : chunks[148]! = #[35, 188, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 2])
  · have native : chunks[149]! = #[146, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6292#16) in m under profile as callerInstruction
      agrees (decoder #[146, 98])
  · have native : chunks[150]! = #[35, 176, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 4])
  · have native : chunks[151]! = #[178, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62b2#16) in m under profile as callerInstruction
      agrees (decoder #[178, 98])
  · have native : chunks[152]! = #[35, 180, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 4])
  · have native : chunks[153]! = #[210, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 98])
  · have native : chunks[154]! = #[35, 184, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 4])
  · have native : chunks[155]! = #[242, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62f2#16) in m under profile as callerInstruction
      agrees (decoder #[242, 98])
  · have native : chunks[156]! = #[35, 188, 84, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0454bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 4])
  · have native : chunks[157]! = #[146, 112] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7092#16) in m under profile as callerInstruction
      agrees (decoder #[146, 112])
  · have native : chunks[158]! = #[50, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7432#16) in m under profile as callerInstruction
      agrees (decoder #[50, 116])
  · have native : chunks[159]! = #[210, 116] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x74d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 116])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
