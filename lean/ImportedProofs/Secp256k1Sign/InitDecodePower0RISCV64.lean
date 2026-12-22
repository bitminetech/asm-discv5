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

private abbrev chunks := (imagesAt 0).bytes (.lift .power)
private abbrev decoder := (imagesAt 0).decoder (.lift .power)

theorem userPower0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 32) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[0]! = #[85, 113] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x7155#16) in m under profile as callerInstruction
      agrees (decoder #[85, 113])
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
  · have native : chunks[8]! = #[90, 237] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xed5a#16) in m under profile as callerInstruction
      agrees (decoder #[90, 237])
  · have native : chunks[9]! = #[94, 241] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf15e#16) in m under profile as callerInstruction
      agrees (decoder #[94, 241])
  · have native : chunks[10]! = #[98, 245] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf562#16) in m under profile as callerInstruction
      agrees (decoder #[98, 245])
  · have native : chunks[11]! = #[102, 249] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf966#16) in m under profile as callerInstruction
      agrees (decoder #[102, 249])
  · have native : chunks[12]! = #[106, 253] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xfd6a#16) in m under profile as callerInstruction
      agrees (decoder #[106, 253])
  · have native : chunks[13]! = #[238, 225] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe1ee#16) in m under profile as callerInstruction
      agrees (decoder #[238, 225])
  · have native : chunks[14]! = #[182, 132] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x84b6#16) in m under profile as callerInstruction
      agrees (decoder #[182, 132])
  · have native : chunks[15]! = #[46, 137] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x892e#16) in m under profile as callerInstruction
      agrees (decoder #[46, 137])
  · have native : chunks[16]! = #[178, 137] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x89b2#16) in m under profile as callerInstruction
      agrees (decoder #[178, 137])
  · have native : chunks[17]! = #[131, 50, 5, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 0])
  · have native : chunks[18]! = #[22, 224] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 224])
  · have native : chunks[19]! = #[131, 50, 133, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x00853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 0])
  · have native : chunks[20]! = #[22, 228] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 228])
  · have native : chunks[21]! = #[131, 50, 5, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01053283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 5, 1])
  · have native : chunks[22]! = #[22, 232] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xe816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 232])
  · have native : chunks[23]! = #[131, 50, 133, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01853283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 50, 133, 1])
  · have native : chunks[24]! = #[22, 236] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xec16#16) in m under profile as callerInstruction
      agrees (decoder #[22, 236])
  · have native : chunks[25]! = #[131, 178, 137, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0289b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 137, 2])
  · have native : chunks[26]! = #[22, 240] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf016#16) in m under profile as callerInstruction
      agrees (decoder #[22, 240])
  · have native : chunks[27]! = #[131, 178, 9, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0309b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 9, 3])
  · have native : chunks[28]! = #[22, 244] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf416#16) in m under profile as callerInstruction
      agrees (decoder #[22, 244])
  · have native : chunks[29]! = #[131, 178, 137, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0389b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 137, 3])
  · have native : chunks[30]! = #[22, 248] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0xf816#16) in m under profile as callerInstruction
      agrees (decoder #[22, 248])
  · have native : chunks[31]! = #[131, 178, 9, 4] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0409b283#32) in m under profile as callerInstruction
      agrees (decoder #[131, 178, 9, 4])
  · contradiction

end Discv5.Init.RISCV64.Expand
