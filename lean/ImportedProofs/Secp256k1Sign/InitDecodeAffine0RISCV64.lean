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

private abbrev chunks := (imagesAt 0).bytes (.affine .wrapper)
private abbrev decoder := (imagesAt 0).decoder (.affine .wrapper)

theorem userAffine0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[53, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7135#16) in m under profile as callerInstruction
      agrees (decoder #[53, 113])
  · have native : chunks[1]! = #[134, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf086#16) in m under profile as callerInstruction
      agrees (decoder #[134, 240])
  · have native : chunks[2]! = #[162, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf4a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 244])
  · have native : chunks[3]! = #[166, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf8a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 248])
  · have native : chunks[4]! = #[202, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfcca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 252])
  · have native : chunks[5]! = #[78, 225] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe14e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 225])
  · have native : chunks[6]! = #[82, 229] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe552#16) in m under profile as callerInstruction
      agrees (decoder #[82, 229])
  · have native : chunks[7]! = #[86, 233] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe956#16) in m under profile as callerInstruction
      agrees (decoder #[86, 233])
  · have native : chunks[8]! = #[174, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84ae#16) in m under profile as callerInstruction
      agrees (decoder #[174, 132])
  · have native : chunks[9]! = #[42, 137] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x892a#16) in m under profile as callerInstruction
      agrees (decoder #[42, 137])
  · have native : chunks[10]! = #[151, 10, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00000a97#32) in m under profile as callerInstruction
      agrees (decoder #[151, 10, 0, 0])
  · have native : chunks[11]! = #[147, 138, 74, 121] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x794a8a93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 138, 74, 121])
  · have native : chunks[12]! = #[133, 66] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4285#16) in m under profile as callerInstruction
      agrees (decoder #[133, 66])
  · have native : chunks[13]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[14]! = #[2, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf402#16) in m under profile as callerInstruction
      agrees (decoder #[2, 244])
  · have native : chunks[15]! = #[2, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf802#16) in m under profile as callerInstruction
      agrees (decoder #[2, 248])
  · have native : chunks[16]! = #[2, 252] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfc02#16) in m under profile as callerInstruction
      agrees (decoder #[2, 252])
  · have native : chunks[17]! = #[19, 5, 9, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04090513#32) in m under profile as callerInstruction
      agrees (decoder #[19, 5, 9, 4])
  · have native : chunks[18]! = #[151, 21, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001597#32) in m under profile as callerInstruction
      agrees (decoder #[151, 21, 0, 0])
  · have native : chunks[19]! = #[147, 133, 229, 140] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x8ce58593#32) in m under profile as callerInstruction
      agrees (decoder #[147, 133, 229, 140])
  · have native : chunks[20]! = #[86, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8656#16) in m under profile as callerInstruction
      agrees (decoder #[86, 134])
  · have native : chunks[21]! = #[138, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x868a#16) in m under profile as callerInstruction
      agrees (decoder #[138, 134])
  · have native : chunks[22]! = #[239, 0, 160, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x04a000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 160, 4])
  · have native : chunks[23]! = #[10, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x850a#16) in m under profile as callerInstruction
      agrees (decoder #[10, 133])
  · have native : chunks[24]! = #[12, 16] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x100c#16) in m under profile as callerInstruction
      agrees (decoder #[12, 16])
  · have native : chunks[25]! = #[86, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8656#16) in m under profile as callerInstruction
      agrees (decoder #[86, 134])
  · have native : chunks[26]! = #[148, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x0094#16) in m under profile as callerInstruction
      agrees (decoder #[148, 0])
  · have native : chunks[27]! = #[239, 0, 224, 17] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x11e000ef#32) in m under profile as callerInstruction
      agrees (decoder #[239, 0, 224, 17])
  · have native : chunks[28]! = #[74, 133] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x854a#16) in m under profile as callerInstruction
      agrees (decoder #[74, 133])
  · have native : chunks[29]! = #[140, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x008c#16) in m under profile as callerInstruction
      agrees (decoder #[140, 0])
  · have native : chunks[30]! = #[86, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8656#16) in m under profile as callerInstruction
      agrees (decoder #[86, 134])
  · have native : chunks[31]! = #[166, 134] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x86a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 134])
  · contradiction

end Discv5.Init.RISCV64.Expand
