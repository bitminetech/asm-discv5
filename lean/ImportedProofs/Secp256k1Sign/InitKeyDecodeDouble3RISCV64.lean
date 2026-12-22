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

theorem keyDouble3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 128) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[97]! = #[239, 0, 160, 107] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x6ba000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 107])
  · have native : chunks[98]! = #[136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 1])
  · have native : chunks[99]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[100]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[101]! = #[20, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 17])
  · have native : chunks[102]! = #[239, 0, 224, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x6ae000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 106])
  · have native : chunks[103]! = #[136, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 16])
  · have native : chunks[104]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[105]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[106]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[107]! = #[239, 0, 32, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x792000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 121])
  · have native : chunks[108]! = #[136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 1])
  · have native : chunks[109]! = #[140, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x118c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 17])
  · have native : chunks[110]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[111]! = #[20, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 17])
  · have native : chunks[112]! = #[239, 0, 96, 32] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x206000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 32])
  · have native : chunks[113]! = #[8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 1])
  · have native : chunks[114]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[115]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[116]! = #[148, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 17])
  · have native : chunks[117]! = #[239, 0, 160, 104] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x68a000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 104])
  · have native : chunks[118]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[119]! = #[12, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 16])
  · have native : chunks[120]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[121]! = #[148, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 16])
  · have native : chunks[122]! = #[239, 0, 224, 30] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x1ee000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 30])
  · have native : chunks[123]! = #[136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 1])
  · have native : chunks[124]! = #[140, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 16])
  · have native : chunks[125]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[126]! = #[20, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 1])
  · have native : chunks[127]! = #[239, 0, 32, 30] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x1e2000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 30])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
