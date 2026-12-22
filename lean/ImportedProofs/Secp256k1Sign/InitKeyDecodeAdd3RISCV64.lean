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

theorem keyAdd3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 128) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[96]! = #[239, 0, 32, 78] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x4e2000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 78])
  · have native : chunks[97]! = #[136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 1])
  · have native : chunks[98]! = #[140, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x118c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 17])
  · have native : chunks[99]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[100]! = #[148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 2])
  · have native : chunks[101]! = #[239, 0, 112, 22] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x167000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 112, 22])
  · have native : chunks[102]! = #[8, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0308#16) in m under profile as callerInstruction
      agrees (decoder #[8, 3])
  · have native : chunks[103]! = #[140, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x028c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 2])
  · have native : chunks[104]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[105]! = #[20, 19] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1314#16) in m under profile as callerInstruction
      agrees (decoder #[20, 19])
  · have native : chunks[106]! = #[239, 0, 176, 36] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x24b000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 176, 36])
  · have native : chunks[107]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[108]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[109]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[110]! = #[148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 2])
  · have native : chunks[111]! = #[239, 0, 240, 20] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x14f000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 240, 20])
  · have native : chunks[112]! = #[8, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0108#16) in m under profile as callerInstruction
      agrees (decoder #[8, 1])
  · have native : chunks[113]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[114]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[115]! = #[148, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 18])
  · have native : chunks[116]! = #[239, 0, 48, 20] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x143000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 48, 20])
  · have native : chunks[117]! = #[136, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0288#16) in m under profile as callerInstruction
      agrees (decoder #[136, 2])
  · have native : chunks[118]! = #[140, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x128c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 18])
  · have native : chunks[119]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[120]! = #[20, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 18])
  · have native : chunks[121]! = #[239, 0, 96, 74] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x4a6000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 74])
  · have native : chunks[122]! = #[136, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 17])
  · have native : chunks[123]! = #[12, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x020c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 2])
  · have native : chunks[124]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[125]! = #[148, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 18])
  · have native : chunks[126]! = #[239, 0, 176, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x12b000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 176, 18])
  · have native : chunks[127]! = #[8, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
      agrees (decoder #[8, 18])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
