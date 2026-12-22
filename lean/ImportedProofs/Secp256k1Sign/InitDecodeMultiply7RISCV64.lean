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

private abbrev chunks := (imagesAt 0).bytes (.lift (.field .mul))
private abbrev decoder := (imagesAt 0).decoder (.lift (.field .mul))

theorem userMultiply7 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 224 ≤ i) (hi : i < 256) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[224]! = #[132, 98] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6284#16) in m under profile as callerInstruction
      agrees (decoder #[132, 98])
  · have native : chunks[225]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[226]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[227]! = #[166, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 146])
  · have native : chunks[228]! = #[179, 180, 146, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0092b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 146, 0])
  · have native : chunks[229]! = #[206, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 146])
  · have native : chunks[230]! = #[179, 185, 50, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0132b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 50, 1])
  · have native : chunks[231]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[232]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[233]! = #[132, 102] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6684#16) in m under profile as callerInstruction
      agrees (decoder #[132, 102])
  · have native : chunks[234]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[235]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[236]! = #[38, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9326#16) in m under profile as callerInstruction
      agrees (decoder #[38, 147])
  · have native : chunks[237]! = #[179, 52, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009334b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 147, 0])
  · have native : chunks[238]! = #[78, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x934e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 147])
  · have native : chunks[239]! = #[179, 57, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013339b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 51, 1])
  · have native : chunks[240]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[241]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[242]! = #[132, 106] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6a84#16) in m under profile as callerInstruction
      agrees (decoder #[132, 106])
  · have native : chunks[243]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[244]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[245]! = #[166, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 147])
  · have native : chunks[246]! = #[179, 180, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0093b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 147, 0])
  · have native : chunks[247]! = #[206, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 147])
  · have native : chunks[248]! = #[179, 185, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0133b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 51, 1])
  · have native : chunks[249]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[250]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[251]! = #[132, 110] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
      agrees (decoder #[132, 110])
  · have native : chunks[252]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[253]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[254]! = #[38, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 158])
  · have native : chunks[255]! = #[179, 52, 158, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009e34b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 158, 0])
  · contradiction

end Discv5.Init.RISCV64.Expand
