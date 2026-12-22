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

private abbrev chunks := (imagesAt 0).bytes .main
private abbrev decoder := (imagesAt 0).decoder .main

theorem keyMain0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[101, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7165#16) in m under profile as callerInstruction
      agrees (decoder #[101, 113])
  · have native : chunks[1]! = #[6, 242] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf206#16) in m under profile as callerInstruction
      agrees (decoder #[6, 242])
  · have native : chunks[2]! = #[34, 246] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf622#16) in m under profile as callerInstruction
      agrees (decoder #[34, 246])
  · have native : chunks[3]! = #[38, 250] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfa26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 250])
  · have native : chunks[4]! = #[74, 254] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfe4a#16) in m under profile as callerInstruction
      agrees (decoder #[74, 254])
  · have native : chunks[5]! = #[206, 226] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe2ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 226])
  · have native : chunks[6]! = #[210, 230] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe6d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 230])
  · have native : chunks[7]! = #[214, 234] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xead6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 234])
  · have native : chunks[8]! = #[218, 238] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xeeda#16) in m under profile as callerInstruction
      agrees (decoder #[218, 238])
  · have native : chunks[9]! = #[222, 242] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf2de#16) in m under profile as callerInstruction
      agrees (decoder #[222, 242])
  · have native : chunks[10]! = #[226, 246] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf6e2#16) in m under profile as callerInstruction
      agrees (decoder #[226, 246])
  · have native : chunks[11]! = #[230, 250] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfae6#16) in m under profile as callerInstruction
      agrees (decoder #[230, 250])
  · have native : chunks[12]! = #[234, 254] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfeea#16) in m under profile as callerInstruction
      agrees (decoder #[234, 254])
  · have native : chunks[13]! = #[110, 227] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe36e#16) in m under profile as callerInstruction
      agrees (decoder #[110, 227])
  · have native : chunks[14]! = #[170, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84aa#16) in m under profile as callerInstruction
      agrees (decoder #[170, 132])
  · have native : chunks[15]! = #[46, 137] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x892e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 137])
  · have native : chunks[16]! = #[131, 200, 4, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0004c883#32) in m under profile as callerInstruction
      agrees (decoder #[131, 200, 4, 0])
  · have native : chunks[17]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[18]! = #[131, 207, 20, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0014cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 20, 0])
  · have native : chunks[19]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[20]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[21]! = #[131, 207, 36, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0024cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 36, 0])
  · have native : chunks[22]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[23]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[24]! = #[131, 207, 52, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0034cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 52, 0])
  · have native : chunks[25]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[26]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[27]! = #[131, 207, 68, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0044cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 68, 0])
  · have native : chunks[28]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · have native : chunks[29]! = #[162, 8] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x08a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 8])
  · have native : chunks[30]! = #[131, 207, 84, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0054cf83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 207, 84, 0])
  · have native : chunks[31]! = #[179, 232, 248, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01f8e8b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 232, 248, 1])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
