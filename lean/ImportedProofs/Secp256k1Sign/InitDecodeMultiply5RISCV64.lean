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

theorem userMultiply5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (lo : 160 ≤ i) (hi : i < 192) :
    ChunkImageDecodeAt callerInstruction decoder chunks m i := by
  have member : i ∈ [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191] := by
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  simp only [List.mem_cons, List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨⟩
  · have native : chunks[160]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[161]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[162]! = #[166, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 147])
  · have native : chunks[163]! = #[179, 180, 147, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0093b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 147, 0])
  · have native : chunks[164]! = #[206, 147] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x93ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 147])
  · have native : chunks[165]! = #[179, 185, 51, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0133b9b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 185, 51, 1])
  · have native : chunks[166]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[167]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[168]! = #[132, 110] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x6e84#16) in m under profile as callerInstruction
      agrees (decoder #[132, 110])
  · have native : chunks[169]! = #[51, 57, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x02943933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 148, 2])
  · have native : chunks[170]! = #[179, 4, 148, 2] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x029404b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 148, 2])
  · have native : chunks[171]! = #[38, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 158])
  · have native : chunks[172]! = #[179, 52, 158, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x009e34b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 52, 158, 0])
  · have native : chunks[173]! = #[78, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9e4e#16) in m under profile as callerInstruction
      agrees (decoder #[78, 158])
  · have native : chunks[174]! = #[179, 57, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013e39b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 57, 62, 1])
  · have native : chunks[175]! = #[166, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 153])
  · have native : chunks[176]! = #[202, 153] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x99ca#16) in m under profile as callerInstruction
      agrees (decoder #[202, 153])
  · have native : chunks[177]! = #[206, 158] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9ece#16) in m under profile as callerInstruction
      agrees (decoder #[206, 158])
  · have native : chunks[178]! = #[179, 180, 62, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x013eb4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 62, 1])
  · have native : chunks[179]! = #[38, 159] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x9f26#16) in m under profile as callerInstruction
      agrees (decoder #[38, 159])
  · have native : chunks[180]! = #[154, 130] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x829a#16) in m under profile as callerInstruction
      agrees (decoder #[154, 130])
  · have native : chunks[181]! = #[30, 131] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x831e#16) in m under profile as callerInstruction
      agrees (decoder #[30, 131])
  · have native : chunks[182]! = #[242, 131] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x83f2#16) in m under profile as callerInstruction
      agrees (decoder #[242, 131])
  · have native : chunks[183]! = #[118, 142] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8e76#16) in m under profile as callerInstruction
      agrees (decoder #[118, 142])
  · have native : chunks[184]! = #[250, 142] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x8efa#16) in m under profile as callerInstruction
      agrees (decoder #[250, 142])
  · have native : chunks[185]! = #[131, 63, 6, 1] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x01063f83#32) in m under profile as callerInstruction
      agrees (decoder #[131, 63, 6, 1])
  · have native : chunks[186]! = #[129, 73] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x4981#16) in m under profile as callerInstruction
      agrees (decoder #[129, 73])
  · have native : chunks[187]! = #[179, 4, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f704b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 4, 247, 3])
  · have native : chunks[188]! = #[51, 57, 247, 3] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x03f73933#32) in m under profile as callerInstruction
      agrees (decoder #[51, 57, 247, 3])
  · have native : chunks[189]! = #[166, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92a6#16) in m under profile as callerInstruction
      agrees (decoder #[166, 146])
  · have native : chunks[190]! = #[179, 180, 146, 0] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode32 (0x0092b4b3#32) in m under profile as callerInstruction
      agrees (decoder #[179, 180, 146, 0])
  · have native : chunks[191]! = #[206, 146] := by decide +kernel
    unfold ChunkImageDecodeAt
    dsimp only
    rw [native]
    reseed_sail_decode16 (0x92ce#16) in m under profile as callerInstruction
      agrees (decoder #[206, 146])
  · contradiction

end Discv5.Init.RISCV64.Expand
