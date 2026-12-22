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

theorem keyAdd0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[19, 1, 1, 221] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xdd010113#32) in m under profile as callerInstruction
      agrees (decoder #[19, 1, 1, 221])
  · have native : chunks[1]! = #[134, 227] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe386#16) in m under profile as callerInstruction
      agrees (decoder #[134, 227])
  · have native : chunks[2]! = #[162, 231] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe7a2#16) in m under profile as callerInstruction
      agrees (decoder #[162, 231])
  · have native : chunks[3]! = #[166, 235] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xeba6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 235])
  · have native : chunks[4]! = #[202, 239] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xefca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 239])
  · have native : chunks[5]! = #[206, 243] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf3ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 243])
  · have native : chunks[6]! = #[210, 247] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf7d2#16) in m under profile as callerInstruction
      agrees (decoder #[210, 247])
  · have native : chunks[7]! = #[214, 251] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfbd6#16) in m under profile as callerInstruction
      agrees (decoder #[214, 251])
  · have native : chunks[8]! = #[218, 255] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xffda#16) in m under profile as callerInstruction
      agrees (decoder #[218, 255])
  · have native : chunks[9]! = #[35, 48, 113, 33] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x21713023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 48, 113, 33])
  · have native : chunks[10]! = #[35, 52, 129, 33] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x21813423#32) in m under profile as callerInstruction
      agrees (decoder #[35, 52, 129, 33])
  · have native : chunks[11]! = #[35, 56, 145, 33] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x21913823#32) in m under profile as callerInstruction
      agrees (decoder #[35, 56, 145, 33])
  · have native : chunks[12]! = #[35, 60, 161, 33] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x21a13c23#32) in m under profile as callerInstruction
      agrees (decoder #[35, 60, 161, 33])
  · have native : chunks[13]! = #[35, 48, 177, 35] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x23b13023#32) in m under profile as callerInstruction
      agrees (decoder #[35, 48, 177, 35])
  · have native : chunks[14]! = #[178, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84b2#16) in m under profile as callerInstruction
      agrees (decoder #[178, 132])
  · have native : chunks[15]! = #[151, 29, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001d97#32) in m under profile as callerInstruction
      agrees (decoder #[151, 29, 0, 0])
  · have native : chunks[16]! = #[147, 141, 237, 192] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xc0ed8d93#32) in m under profile as callerInstruction
      agrees (decoder #[147, 141, 237, 192])
  · have native : chunks[17]! = #[23, 29, 0, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00001d17#32) in m under profile as callerInstruction
      agrees (decoder #[23, 29, 0, 0])
  · have native : chunks[18]! = #[19, 13, 109, 209] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0xd16d0d13#32) in m under profile as callerInstruction
      agrees (decoder #[19, 13, 109, 209])
  · have native : chunks[19]! = #[131, 50, 5, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 0])
  · have native : chunks[20]! = #[22, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 224])
  · have native : chunks[21]! = #[131, 50, 133, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 0])
  · have native : chunks[22]! = #[22, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 228])
  · have native : chunks[23]! = #[131, 50, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 1])
  · have native : chunks[24]! = #[22, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 232])
  · have native : chunks[25]! = #[131, 50, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 1])
  · have native : chunks[26]! = #[22, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 236])
  · have native : chunks[27]! = #[131, 50, 5, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 2])
  · have native : chunks[28]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[29]! = #[131, 50, 133, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 2])
  · have native : chunks[30]! = #[22, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 244])
  · have native : chunks[31]! = #[131, 50, 5, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 3])
  · contradiction

end Discv5.Init.RISCV64.KeyCall
