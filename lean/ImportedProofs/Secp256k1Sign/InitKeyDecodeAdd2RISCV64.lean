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

theorem keyAdd2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[22, 249] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf916#16) in m under profile as callerInstruction
      agrees (decoder #[22, 249])
  · have native : chunks[65]! = #[131, 178, 133, 5] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0585b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 133, 5])
  · have native : chunks[66]! = #[22, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfd16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 253])
  · have native : chunks[67]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[68]! = #[140, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x108c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 16])
  · have native : chunks[69]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[70]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[71]! = #[239, 0, 224, 81] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x51e000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 81])
  · have native : chunks[72]! = #[8, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1008#16) in m under profile as callerInstruction
      agrees (decoder #[8, 16])
  · have native : chunks[73]! = #[12, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x010c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 1])
  · have native : chunks[74]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[75]! = #[148, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 17])
  · have native : chunks[76]! = #[239, 0, 32, 81] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x512000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 81])
  · have native : chunks[77]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[78]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[79]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[80]! = #[20, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 2])
  · have native : chunks[81]! = #[239, 0, 96, 80] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x506000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 80])
  · have native : chunks[82]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[83]! = #[12, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 16])
  · have native : chunks[84]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[85]! = #[20, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 18])
  · have native : chunks[86]! = #[239, 0, 176, 24] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x18b000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 176, 24])
  · have native : chunks[87]! = #[136, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 16])
  · have native : chunks[88]! = #[12, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x010c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 1])
  · have native : chunks[89]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[90]! = #[148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0294#16) in m under profile as callerInstruction
      agrees (decoder #[148, 2])
  · have native : chunks[91]! = #[239, 0, 240, 23] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x17f000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 240, 23])
  · have native : chunks[92]! = #[8, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1208#16) in m under profile as callerInstruction
      agrees (decoder #[8, 18])
  · have native : chunks[93]! = #[140, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x028c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 2])
  · have native : chunks[94]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[95]! = #[20, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0314#16) in m under profile as callerInstruction
      agrees (decoder #[20, 3])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
