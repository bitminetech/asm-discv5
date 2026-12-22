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

private abbrev chunks := (imagesAt 0).bytes (.multiply .main)
private abbrev decoder := (imagesAt 0).decoder (.multiply .main)

theorem keyMul2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 64 ≤ i) (hi : i < 96) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[64]! = #[10, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x860a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 134])
  · have native : chunks[65]! = #[239, 0, 96, 11] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0b6000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 96, 11])
  · have native : chunks[66]! = #[147, 210, 105, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0069d293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 210, 105, 0])
  · have native : chunks[67]! = #[142, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x028e#16) in m under profile as callerInstruction
      agrees (decoder #[142, 2])
  · have native : chunks[68]! = #[202, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 146])
  · have native : chunks[69]! = #[131, 178, 2, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0002b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 2, 0])
  · have native : chunks[70]! = #[179, 210, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132d2b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 210, 50, 1])
  · have native : chunks[71]! = #[147, 242, 18, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0012f293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 242, 18, 0])
  · have native : chunks[72]! = #[253, 18] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x12fd#16) in m under profile as callerInstruction
      agrees (decoder #[253, 18])
  · have native : chunks[73]! = #[1, 67] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4301#16) in m under profile as callerInstruction
      agrees (decoder #[1, 67])
  · have native : chunks[74]! = #[179, 3, 97, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x006103b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 3, 97, 0])
  · have native : chunks[75]! = #[3, 190, 3, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0003be03#32) in m under profile as callerInstruction
      agrees (decoder #[3, 190, 3, 0])
  · have native : chunks[76]! = #[131, 190, 3, 6] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0603be83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 190, 3, 6])
  · have native : chunks[77]! = #[179, 206, 206, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01ceceb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 206, 206, 1])
  · have native : chunks[78]! = #[179, 254, 94, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x005efeb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 254, 94, 0])
  · have native : chunks[79]! = #[51, 78, 222, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01de4e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 78, 222, 1])
  · have native : chunks[80]! = #[35, 176, 195, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01c3b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 195, 1])
  · have native : chunks[81]! = #[33, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0321#16) in m under profile as callerInstruction
      agrees (decoder #[33, 3])
  · have native : chunks[82]! = #[19, 15, 0, 6] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x06000f13#32) in m under profile as callerInstruction
      agrees (decoder #[19, 15, 0, 6])
  · have native : chunks[83]! = #[227, 111, 227, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xfde36fe3#32) in m under profile as callerInstruction
      agrees (decoder #[227, 111, 227, 253])
  · have native : chunks[84]! = #[253, 25] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x19fd#16) in m under profile as callerInstruction
      agrees (decoder #[253, 25])
  · have native : chunks[85]! = #[227, 215, 9, 250] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xfa09d7e3#32) in m under profile as callerInstruction
      agrees (decoder #[227, 215, 9, 250])
  · have native : chunks[86]! = #[130, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6282#16) in m under profile as callerInstruction
      agrees (decoder #[130, 98])
  · have native : chunks[87]! = #[35, 176, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 0])
  · have native : chunks[88]! = #[162, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 98])
  · have native : chunks[89]! = #[35, 180, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 180, 84, 0])
  · have native : chunks[90]! = #[194, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62c2#16) in m under profile as callerInstruction
      agrees (decoder #[194, 98])
  · have native : chunks[91]! = #[35, 184, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054b823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 184, 84, 0])
  · have native : chunks[92]! = #[226, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x62e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 98])
  · have native : chunks[93]! = #[35, 188, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054bc23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 188, 84, 0])
  · have native : chunks[94]! = #[130, 114] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7282#16) in m under profile as callerInstruction
      agrees (decoder #[130, 114])
  · have native : chunks[95]! = #[35, 176, 84, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0254b023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 176, 84, 2])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
