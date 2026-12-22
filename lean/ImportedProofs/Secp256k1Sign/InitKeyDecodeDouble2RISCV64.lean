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

theorem keyDouble2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[65]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[66]! = #[148, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 1])
  · have native : chunks[67]! = #[239, 0, 32, 39] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x272000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 39])
  · have native : chunks[68]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[69]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[70]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[71]! = #[20, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 2])
  · have native : chunks[72]! = #[239, 0, 96, 38] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x266000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 38])
  · have native : chunks[73]! = #[106, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x856a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 133])
  · have native : chunks[74]! = #[12, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x020c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 2])
  · have native : chunks[75]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[76]! = #[148, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 0])
  · have native : chunks[77]! = #[239, 0, 160, 37] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x25a000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 37])
  · have native : chunks[78]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[79]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[80]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[81]! = #[20, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0114#16) in m under profile as callerInstruction
      agrees (decoder #[20, 1])
  · have native : chunks[82]! = #[239, 0, 224, 36] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x24e000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 36])
  · have native : chunks[83]! = #[136, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 16])
  · have native : chunks[84]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[85]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[86]! = #[148, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x1194#16) in m under profile as callerInstruction
      agrees (decoder #[148, 17])
  · have native : chunks[87]! = #[239, 0, 32, 109] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x6d2000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 32, 109])
  · have native : chunks[88]! = #[136, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0188#16) in m under profile as callerInstruction
      agrees (decoder #[136, 1])
  · have native : chunks[89]! = #[12, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x110c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 17])
  · have native : chunks[90]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · have native : chunks[91]! = #[20, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0214#16) in m under profile as callerInstruction
      agrees (decoder #[20, 2])
  · have native : chunks[92]! = #[239, 0, 96, 35] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x236000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 35])
  · have native : chunks[93]! = #[136, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0088#16) in m under profile as callerInstruction
      agrees (decoder #[136, 0])
  · have native : chunks[94]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[95]! = #[110, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x866e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 134])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
