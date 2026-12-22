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

theorem userLift0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[105, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7169#16) in m under profile as callerInstruction
      agrees (decoder #[105, 113])
  · have native : chunks[1]! = #[134, 225] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe186#16) in m under profile as callerInstruction
      agrees (decoder #[134, 225])
  · have native : chunks[2]! = #[162, 229] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe5a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 229])
  · have native : chunks[3]! = #[166, 233] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe9a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 233])
  · have native : chunks[4]! = #[202, 237] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xedca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 237])
  · have native : chunks[5]! = #[206, 241] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf1ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 241])
  · have native : chunks[6]! = #[210, 245] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf5d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 245])
  · have native : chunks[7]! = #[214, 249] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf9d6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 249])
  · have native : chunks[8]! = #[218, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfdda#16) in m under profile as callerInstruction
      agrees (decoder #[218, 253])
  · have native : chunks[9]! = #[94, 226] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe25e#16) in m under profile as callerInstruction
      agrees (decoder #[94, 226])
  · have native : chunks[10]! = #[98, 230] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe662#16) in m under profile as callerInstruction
      agrees (decoder #[98, 230])
  · have native : chunks[11]! = #[102, 234] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xea66#16) in m under profile as callerInstruction
      agrees (decoder #[102, 234])
  · have native : chunks[12]! = #[106, 238] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xee6a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 238])
  · have native : chunks[13]! = #[110, 242] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf26e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 242])
  · have native : chunks[14]! = #[174, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 132])
  · have native : chunks[15]! = #[42, 137] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x892a#16) in m under profile as callerInstruction
      agrees (decoder #[42, 137])
  · have native : chunks[16]! = #[151, 29, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001d97#32) in m under profile as callerInstruction
      agrees (decoder #[151, 29, 0, 0])
  · have native : chunks[17]! = #[147, 141, 141, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x048d8d93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 141, 141, 4])
  · have native : chunks[18]! = #[21, 69] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4515#16) in m under profile as callerInstruction
      agrees (decoder #[21, 69])
  · have native : chunks[19]! = #[131, 73, 9, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00094983#32) in m under profile as callerInstruction
      agrees (decoder #[131, 73, 9, 0])
  · have native : chunks[20]! = #[147, 130, 233, 255] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xffe98293#32) in m under profile as callerInstruction
      agrees (decoder #[147, 130, 233, 255])
  · have native : chunks[21]! = #[5, 67] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4305#16) in m under profile as callerInstruction
      agrees (decoder #[5, 67])
  · have native : chunks[22]! = #[99, 107, 83, 38] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x26536b63#32) in m under profile as callerInstruction
      agrees (decoder #[99, 107, 83, 38])
  · have native : chunks[23]! = #[131, 72, 25, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00194883#32) in m under profile as callerInstruction
      agrees (decoder #[131, 72, 25, 0])
  · have native : chunks[24]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[25]! = #[131, 79, 41, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00294f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 41, 0])
  · have native : chunks[26]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[27]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[28]! = #[131, 79, 57, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00394f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 57, 0])
  · have native : chunks[29]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[30]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[31]! = #[131, 79, 73, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00494f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 79, 73, 0])
  · contradiction

end Discv5.Init.RISCV64.Expand
