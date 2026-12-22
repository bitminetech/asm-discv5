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

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .sub))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .sub))

theorem userSubtract0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[131, 50, 5, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 0])
  · have native : chunks[1]! = #[131, 190, 5, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0005be83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 190, 5, 0])
  · have native : chunks[2]! = #[51, 191, 210, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d2bf33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 191, 210, 1])
  · have native : chunks[3]! = #[179, 130, 210, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41d282b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 130, 210, 65])
  · have native : chunks[4]! = #[3, 51, 133, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00853303#32) in m under profile as callerInstruction
      agrees (decoder #[3, 51, 133, 0])
  · have native : chunks[5]! = #[131, 190, 133, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0085be83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 190, 133, 0])
  · have native : chunks[6]! = #[179, 63, 211, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d33fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 63, 211, 1])
  · have native : chunks[7]! = #[51, 3, 211, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41d30333#32) in m under profile as callerInstruction
      agrees (decoder #[51, 3, 211, 65])
  · have native : chunks[8]! = #[51, 55, 227, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01e33733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 55, 227, 1])
  · have native : chunks[9]! = #[51, 3, 227, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41e30333#32) in m under profile as callerInstruction
      agrees (decoder #[51, 3, 227, 65])
  · have native : chunks[10]! = #[51, 239, 239, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00efef33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 239, 239, 0])
  · have native : chunks[11]! = #[131, 51, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01053383#32) in m under profile as callerInstruction
      agrees (decoder #[131, 51, 5, 1])
  · have native : chunks[12]! = #[131, 190, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0105be83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 190, 5, 1])
  · have native : chunks[13]! = #[179, 191, 211, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d3bfb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 191, 211, 1])
  · have native : chunks[14]! = #[179, 131, 211, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41d383b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 131, 211, 65])
  · have native : chunks[15]! = #[51, 183, 227, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01e3b733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 183, 227, 1])
  · have native : chunks[16]! = #[179, 131, 227, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41e383b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 131, 227, 65])
  · have native : chunks[17]! = #[51, 239, 239, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00efef33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 239, 239, 0])
  · have native : chunks[18]! = #[3, 62, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01853e03#32) in m under profile as callerInstruction
      agrees (decoder #[3, 62, 133, 1])
  · have native : chunks[19]! = #[131, 190, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0185be83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 190, 133, 1])
  · have native : chunks[20]! = #[179, 63, 222, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01de3fb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 63, 222, 1])
  · have native : chunks[21]! = #[51, 14, 222, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41de0e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 14, 222, 65])
  · have native : chunks[22]! = #[51, 55, 238, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01ee3733#32) in m under profile as callerInstruction
      agrees (decoder #[51, 55, 238, 1])
  · have native : chunks[23]! = #[51, 14, 238, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41ee0e33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 14, 238, 65])
  · have native : chunks[24]! = #[51, 239, 239, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00efef33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 239, 239, 0])
  · have native : chunks[25]! = #[51, 15, 224, 65] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x41e00f33#32) in m under profile as callerInstruction
      agrees (decoder #[51, 15, 224, 65])
  · have native : chunks[26]! = #[131, 62, 6, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00063e83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 62, 6, 0])
  · have native : chunks[27]! = #[179, 254, 238, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01eefeb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 254, 238, 1])
  · have native : chunks[28]! = #[246, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92f6#16) in m under profile as callerInstruction
      agrees (decoder #[246, 146])
  · have native : chunks[29]! = #[179, 191, 210, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01d2bfb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 191, 210, 1])
  · have native : chunks[30]! = #[131, 62, 134, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00863e83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 62, 134, 0])
  · have native : chunks[31]! = #[179, 254, 238, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01eefeb3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 254, 238, 1])
  · contradiction

end Discv5.Init.RISCV64.Expand
